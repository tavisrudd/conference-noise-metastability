//! Illustrative simulation of ten noisy Kuramoto oscillators with the order-ten
//! conference coupling (Paley(9)), for the paper conference-noise-metastability.
//!
//! dtheta_i = sum_k C_ik sin(theta_k - theta_i) dt + sqrt(2 eps) dW_i,
//! integrated with the Leimkuhler-Matthews scheme
//!   x_{n+1} = x_n + h F(x_n) + sqrt(2 eps h) (xi_n + xi_{n+1}) / 2.
//! All ten phases carry independent noise; nothing is pinned. Valley cores are
//! defined through the switching-invariant overlaps m_a = |s_a . z| / 10 > thr.
//! Output: one JSON object per run on stdout. No theorem of the paper uses
//! anything here.

use clap::Parser;
use rand::{Rng, SeedableRng};
use rand_distr::StandardNormal;
use rand_xoshiro::Xoshiro256PlusPlus;
use rayon::prelude::*;

const N: usize = 10;

#[derive(Parser, Debug)]
struct Args {
    /// noise strength epsilon
    #[arg(long)]
    eps: f64,
    /// time step
    #[arg(long, default_value_t = 0.005)]
    h: f64,
    /// number of independent replicas
    #[arg(long, default_value_t = 12)]
    replicas: usize,
    /// run length per replica in rescaled time u = eps^{3/2} t
    #[arg(long, default_value_t = 100.0)]
    u_len: f64,
    /// burn-in per replica in rescaled time
    #[arg(long, default_value_t = 5.0)]
    u_burn: f64,
    /// sampling interval in rescaled time
    #[arg(long, default_value_t = 0.02)]
    u_sample: f64,
    /// core threshold on the overlap
    #[arg(long, default_value_t = 0.95)]
    thr: f64,
    /// base seed
    #[arg(long, default_value_t = 20261209)]
    seed: u64,
    /// optional: write a trace of replica 0 (u, nearest valley index 1..6, its overlap) as TSV
    #[arg(long)]
    trace_out: Option<std::path::PathBuf>,
}

/// Conference matrix C = B B^T / 2 - 3 I with B the six binary eigenvectors
/// s = (r_1, r_2, r_3, -c_1, -c_2, -c_3); index 0 is the apex, 1 + 3 i + j the cell (i, j).
fn build() -> ([[f64; N]; N], [[f64; N]; 6]) {
    let mut s = [[0.0f64; N]; 6];
    for row in 0..3 {
        // r_row: -1 on row `row`, +1 elsewhere (including the apex)
        s[row][0] = 1.0;
        for i in 0..3 {
            for j in 0..3 {
                s[row][1 + 3 * i + j] = if i == row { -1.0 } else { 1.0 };
            }
        }
    }
    for col in 0..3 {
        // -c_col: c_col is -1 on column `col`, +1 elsewhere
        s[3 + col][0] = -1.0;
        for i in 0..3 {
            for j in 0..3 {
                s[3 + col][1 + 3 * i + j] = if j == col { 1.0 } else { -1.0 };
            }
        }
    }
    let mut c = [[0.0f64; N]; N];
    for a in 0..N {
        for b in 0..N {
            let mut v = 0.0;
            for al in 0..6 {
                v += s[al][a] * s[al][b];
            }
            c[a][b] = v / 2.0 - if a == b { 3.0 } else { 0.0 };
        }
    }
    // checks: zero diagonal, +-1 off-diagonal, C^2 = 9 I, C s = 3 s
    for a in 0..N {
        assert!(c[a][a].abs() < 1e-12);
        for b in 0..N {
            if a != b {
                assert!((c[a][b].abs() - 1.0).abs() < 1e-12);
            }
            let mut v = 0.0;
            for k in 0..N {
                v += c[a][k] * c[k][b];
            }
            assert!((v - if a == b { 9.0 } else { 0.0 }).abs() < 1e-12);
        }
    }
    for al in 0..6 {
        for a in 0..N {
            let v: f64 = (0..N).map(|k| c[a][k] * s[al][k]).sum();
            assert!((v - 3.0 * s[al][a]).abs() < 1e-12);
        }
    }
    (c, s)
}

#[inline(always)]
fn force(c: &[[f64; N]; N], th: &[f64; N], f: &mut [f64; N]) {
    let mut co = [0.0f64; N];
    let mut si = [0.0f64; N];
    for k in 0..N {
        let (s_, c_) = th[k].sin_cos();
        si[k] = s_;
        co[k] = c_;
    }
    for i in 0..N {
        // (C z)_i
        let mut re = 0.0;
        let mut im = 0.0;
        for k in 0..N {
            re += c[i][k] * co[k];
            im += c[i][k] * si[k];
        }
        // Im(conj(z_i) (C z)_i) = cos_i * im - sin_i * re = sum_k C_ik sin(theta_k - theta_i)
        f[i] = co[i] * im - si[i] * re;
    }
}

/// Nearest valley (1..6) by overlap and the overlap itself.
fn nearest(s: &[[f64; N]; 6], th: &[f64; N]) -> (u8, f64) {
    let mut best = (0u8, -1.0f64);
    for al in 0..6 {
        let (mut re, mut im) = (0.0, 0.0);
        for k in 0..N {
            re += s[al][k] * th[k].cos();
            im += s[al][k] * th[k].sin();
        }
        let m = (re * re + im * im).sqrt() / (N as f64);
        if m > best.1 {
            best = ((al + 1) as u8, m);
        }
    }
    best
}

#[inline(always)]
fn label(s: &[[f64; N]; 6], th: &[f64; N], thr: f64) -> u8 {
    let mut co = [0.0f64; N];
    let mut si = [0.0f64; N];
    for k in 0..N {
        let (s_, c_) = th[k].sin_cos();
        si[k] = s_;
        co[k] = c_;
    }
    for al in 0..6 {
        let mut re = 0.0;
        let mut im = 0.0;
        for k in 0..N {
            re += s[al][k] * co[k];
            im += s[al][k] * si[k];
        }
        if (re * re + im * im).sqrt() / (N as f64) > thr {
            return (al + 1) as u8;
        }
    }
    0
}

struct Replica {
    labels: Vec<u8>,
    trace: Vec<(u8, f64)>,
    // core-to-core residence times in rescaled time (entry into a core until entry into a different core)
    residences: Vec<f64>,
}

fn run_replica(args: &Args, c: &[[f64; N]; N], s: &[[f64; N]; 6], idx: usize) -> Replica {
    let mut rng = Xoshiro256PlusPlus::seed_from_u64(args.seed.wrapping_add(1_000_003 * idx as u64));
    let eps = args.eps;
    let h = args.h;
    let scale = eps.powf(1.5); // u = scale * t
    let amp = (2.0 * eps * h).sqrt() * 0.5;
    // start at a binary state chosen by replica index, with random common phase
    let start = idx % 6;
    let phi: f64 = rng.gen::<f64>() * std::f64::consts::TAU;
    let mut th = [0.0f64; N];
    for k in 0..N {
        th[k] = phi + if s[start][k] > 0.0 { 0.0 } else { std::f64::consts::PI };
    }
    let mut xi = [0.0f64; N];
    for k in 0..N {
        xi[k] = rng.sample(StandardNormal);
    }
    let mut f = [0.0f64; N];
    let steps_per_sample = ((args.u_sample / scale) / h).round().max(1.0) as u64;
    let burn_samples = (args.u_burn / args.u_sample).round() as u64;
    let n_samples = (args.u_len / args.u_sample).round() as usize;
    let mut labels = Vec::with_capacity(n_samples);
    let want_trace = idx == 0 && args.trace_out.is_some();
    let mut trace = Vec::new();
    let mut residences = Vec::new();
    let mut last_core: u8 = 0;
    let mut entry_u: f64 = f64::NAN;
    let dt_u = steps_per_sample as f64 * h * scale;
    for sample in 0..(burn_samples as usize + n_samples) {
        for _ in 0..steps_per_sample {
            force(c, &th, &mut f);
            for k in 0..N {
                let xn: f64 = rng.sample(StandardNormal);
                th[k] += h * f[k] + amp * (xi[k] + xn);
                xi[k] = xn;
            }
        }
        // keep phases bounded
        for k in 0..N {
            if th[k].abs() > 1e6 {
                th[k] = th[k].rem_euclid(std::f64::consts::TAU);
            }
        }
        let l = label(s, &th, args.thr);
        if sample >= burn_samples as usize {
            labels.push(l);
            if want_trace {
                trace.push(nearest(s, &th));
            }
            let u_now = (sample - burn_samples as usize) as f64 * dt_u;
            if l != 0 && l != last_core {
                if last_core != 0 && entry_u.is_finite() {
                    residences.push(u_now - entry_u);
                }
                last_core = l;
                entry_u = u_now;
            }
        } else if l != 0 {
            last_core = l;
            entry_u = f64::NAN; // entries during burn-in are not timed
        }
    }
    Replica { labels, trace, residences }
}

/// standard error of the mean of per-replica values (sample standard deviation / sqrt(n))
fn se_across(v: &[f64]) -> f64 {
    let n = v.len() as f64;
    if n < 2.0 {
        return 0.0;
    }
    let m = v.iter().sum::<f64>() / n;
    let var = v.iter().map(|x| (x - m) * (x - m)).sum::<f64>() / (n - 1.0);
    (var / n).sqrt()
}

fn main() {
    let args = Args::parse();
    let (c, s) = build();
    let reps: Vec<Replica> = (0..args.replicas)
        .into_par_iter()
        .map(|i| run_replica(&args, &c, &s, i))
        .collect();
    if let Some(path) = &args.trace_out {
        use std::io::Write;
        let mut w = std::io::BufWriter::new(std::fs::File::create(path).expect("trace file"));
        for (i, (a, m)) in reps[0].trace.iter().enumerate() {
            writeln!(w, "{:.4}\t{}\t{:.5}", i as f64 * args.u_sample, a, m).unwrap();
        }
    }
    // outside fraction
    let total: usize = reps.iter().map(|r| r.labels.len()).sum();
    let outside: usize = reps.iter().map(|r| r.labels.iter().filter(|&&l| l == 0).count()).sum();
    // two-time agreement on a lag grid (rescaled time), all time pairs in the denominator
    let lags_u: Vec<f64> = (0..=60).map(|i| 0.1 * i as f64).collect();
    let mut agree = Vec::new();
    for &lu in &lags_u {
        let lag = (lu / args.u_sample).round() as usize;
        let mut num = 0usize;
        let mut den = 0usize;
        let mut num_cond = 0usize;
        let mut den_cond = 0usize;
        for r in &reps {
            let l = &r.labels;
            if l.len() <= lag {
                continue;
            }
            for t in 0..(l.len() - lag) {
                let a = l[t];
                let b = l[t + lag];
                den += 1;
                if a != 0 && a == b {
                    num += 1;
                }
                if a != 0 && b != 0 {
                    den_cond += 1;
                    if a == b {
                        num_cond += 1;
                    }
                }
            }
        }
        // per-replica conditioned agreement, for a standard error across replicas
        let per: Vec<f64> = reps
            .iter()
            .filter(|r| r.labels.len() > lag)
            .map(|r| {
                let l = &r.labels;
                let (mut n, mut d) = (0usize, 0usize);
                for t in 0..(l.len() - lag) {
                    let (a, b) = (l[t], l[t + lag]);
                    if a != 0 && b != 0 {
                        d += 1;
                        if a == b {
                            n += 1;
                        }
                    }
                }
                n as f64 / d.max(1) as f64
            })
            .collect();
        agree.push((
            lu,
            num as f64 / den.max(1) as f64,
            num_cond as f64 / den_cond.max(1) as f64,
            se_across(&per),
        ));
    }
    let outside_per: Vec<f64> = reps
        .iter()
        .map(|r| r.labels.iter().filter(|&&l| l == 0).count() as f64 / r.labels.len().max(1) as f64)
        .collect();
    let res: Vec<f64> = reps.iter().flat_map(|r| r.residences.iter().copied()).collect();
    let nres = res.len() as f64;
    let mean = res.iter().sum::<f64>() / nres.max(1.0);
    let var = res.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / (nres - 1.0).max(1.0);
    let se = (var / nres.max(1.0)).sqrt();
    // print JSON
    print!(
        "{{\"eps\":{},\"h\":{},\"replicas\":{},\"u_len\":{},\"u_burn\":{},\"u_sample\":{},\"thr\":{},\"seed\":{},",
        args.eps, args.h, args.replicas, args.u_len, args.u_burn, args.u_sample, args.thr, args.seed
    );
    print!(
        "\"outside_fraction\":{:.6},\"hops\":{},\"mean_residence_u\":{:.6},\"mean_residence_u_se\":{:.6},",
        outside as f64 / total as f64,
        res.len(),
        mean,
        se
    );
    print!("\"outside_fraction_se\":{:.6},", se_across(&outside_per));
    print!("\"agreement\":[");
    for (i, (lu, a, ac, acse)) in agree.iter().enumerate() {
        if i > 0 {
            print!(",");
        }
        print!("[{:.2},{:.6},{:.6},{:.6}]", lu, a, ac, acse);
    }
    println!("]}}");
}
