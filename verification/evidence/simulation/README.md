# Illustrative switching simulation

This bundle produces `figures/switching.pdf`. No theorem of the paper depends on it.

**Model.** Ten phases with independent noise,
dθ_i = Σ_k C_ik sin(θ_k − θ_i) dt + √(2ε) dW_i, with C the order-ten conference matrix
assembled from the six binary eigenvectors (the build asserts zero diagonal, ±1 entries,
C² = 9I and Cs = 3s). Nothing is pinned; the common phase drifts freely. Integration uses the
Leimkuhler–Matthews scheme with step h = 0.005.

**Observables.** Valley cores are the sets where an overlap m_α = |s_α·z|/10 exceeds 0.95,
with z_k = e^{iθ_k}; the overlaps are invariant under common rotation. Time is reported in
the rescaled unit u = ε^{3/2} t. For each ε, twelve replicas (seed 20261210, replica r uses
seed + 1000003 r, started at binary state r mod 6) run for u = 600 after a burn-in of u = 5,
sampled every Δu = 0.02. Each `data/eps-*.json` records the fraction of samples outside all
cores, the core-to-core residence times (entry into a core until entry into a different core:
mean and standard error), and the two-time agreement on the lag grid u = 0, 0.1, …, 6 as
triples (u, P(same core), P(same core | both samples in a core)). The trace file lists, for
replica 0 at ε = 0.0025 and u ≤ 30, the nearest valley and its overlap.

**Comparison values.** The Markov-chain limit of Theorem `thm:markov` has generator
(g/K)·(Laplacian of the doubled K₆), so the conditioned agreement tends to
1/6 + (5/6)e^{−12gu/K}. With the non-certified quadrature values K/(10g) ≈ 2.211 and
12g/K ≈ 0.543 this gives a mean residence of about 2.21 and a 7/12-crossing at
K ln 2/(12g) ≈ 1.28. Residence times lie outside the theorems, which make no holding-time
claim; they are shown as an illustration of the ε^{−3/2} scale. The stationary fraction of
time outside the cores is c ε^{1/2}(1 + o(1)), where c = (5v/K)∫ w(τ) dτ over the arc segment
τ₀ < τ < π/2 − τ₀ outside the cores (τ₀ = 0.3243, v = √(48/5), w the transverse Gaussian
volume of the paper); `figure.py` computes c ≈ 2.37 from K ≈ 122.88 and writes it to
`summary.json`.

**What this does not show.** Finite ε and finite runs only; the core threshold, step size and
run length are fixed choices; standard errors treat residences as independent. Residence times
depend on the sampling interval Δu: an excursion that enters a core near its edge and returns to
the previous valley lasts of order ε^{1/2} in u and is counted as two hops only when resolved. Shorter runs
(u = 200) at h = 0.0025 and h = 0.005 for ε = 0.01 and 0.0025 (`data/step-check/`, seed
20261209) agree within the standard errors.

**Replay.** From this directory: `./run.sh all` (rebuilds, reruns every ε and the trace,
redraws; deterministic given the seeds and independent of the thread count), `./run.sh trace`
or `./run.sh figure` (redraw from the tracked data and rewrite `summary.json`). Requires Rust
(cargo) and uv. `sha256sum -c SHA256SUMS` checks the tracked files.
