# Evidence and trust map

This supplement contains three deterministic exact evidence bundles, one
numerical diagnostic script and one illustrative simulation; no proof uses the
last two. Each exact bundle has a generator
(`--check` mode), a canonical sorted JSON certificate, and an independently
written standard-library replay.

## Ten-mode metastability

Files: `evidence/ten_mode_metastability.py`, `evidence/ten_mode_metastability.json`,
and `evidence/ten_mode_metastability_replay.py`.

The generator uses exact SymPy arithmetic in the environment pinned by
`pyproject.toml` and `uv.lock`. It certifies $C^2 = 9I_{10}$, the six binary
$+3$ eigenstates $V$, all 15 pair-cut partitions ($4+6$) and singular spectra
$\{8/9\text{ (mult }3), 0\}$, the $K_5$ incidence switching matrix $M$ and fast
projector $P$, the exact quartic identity $\mathcal Q(u) = \frac{3}{4}\|P(Mu)^{\circ 2}\|^2$,
the transverse Hessian $100I$ on the null ray, and the exact arc length,
resistance $R = 16\sqrt{30}/(5\pi^4)$, and conductance $g = \sqrt{30}\pi^4/96$.

The standard-library replay independently verifies all matrix, cut-spectrum
(via minimal polynomial $A(A-\frac{8}{9}I)=0$ and trace $8/3$), projector,
quartic (via a $5^4=625$-point unisolvent rational grid), and transverse
second-derivative identities using only `fractions.Fraction`. It does not
certify the analytic Laplace, capacity, or hitting-time proofs.

## Six-mode dodecahedron

Files: `evidence/six_mode_dodecahedron.py`, `evidence/six_mode_dodecahedron.json`,
and `evidence/six_mode_dodecahedron_replay.py`.

The generator certifies $C_6^2 = 5I_6$, symmetry groups $|G|=|H|=60$, the 32
binary equilibria and Hessian polynomials, the 20 minima and 30 index-one
saddles with exact Hessian factorizations and energy resultant $t^4-26t^2-343$,
the 30 boundary double points (rank-9 Jacobians and nonzero quadratic
obstructions, total degree $252$), the $G(10,2)$ dodecahedral descending graph
and its Laplacian characteristic polynomial, and the exact Eyring–Kramers
barrier and prefactor $\kappa$.

The standard-library replay independently checks $C_6^2=5I_6$, $|G|=|H|=60$,
binary energies, $G(10,2)$ isomorphism, the dodecahedral Laplacian polynomial
via Faddeev–LeVerrier over $\mathbb Q$, and numeric values of $\Delta, D, \kappa$.
It does not certify Michel's semiclassical Witten-Laplacian theorem.

## Order 26: Paley(25) binary ground states

Files: `evidence/paley25_binary_states.py`, `evidence/paley25_binary_states.json`,
and `evidence/paley25_binary_states_replay.py` (standard library only).

Certifies the order-26 remark after the general quartic-junction theorem, for the
Paley conference matrix of order 26 built over $\mathbb F_5[t]/(t^2-2)$. The
generator searches all $2^{25}$ sign vectors with apex entry $+1$ by an exact
meet-in-the-middle join on $(5I-C)s$ and finds exactly $130$ binary $+5$
eigenvectors, each with ten negative entries and energy $-65$. It also records
one witness of a higher-dimensional ground stratum: binary states $a,b,c$ with
$a\circ b\circ c$ again a $+5$ eigenvector and four nonempty sign blocks $B$
(sizes $8,6,6,6$) such that each $a\circ\mathbf 1_B$ is a $+5$ eigenvector, so
$z=\sum_B e^{i\theta_B}a\circ\mathbf 1_B$ is a three-parameter flat torus of
ground states modulo common rotation.

The replay recounts the states by a different method, a backtracking search
for equitable two-partitions of the Paley graph (every point of $N$ has six
neighbours in $N$, every other point four), and rechecks every eigenvector,
energy, and witness identity. It does not certify which states noise selects
at order 26.

## Numerical diagnostics (not used by any proof)

File: `evidence/numerical_diagnostics.py`.

Runs scrambled Sobol QMC with singularity subtraction for $K$ (4 fixed seeds)
and 1000-start L-BFGS-B optimization on $n=10$. Marked `used_by_proofs: false`;
no theorem in the manuscript depends on its output.

## Switching simulation (illustrative only)

Directory: `evidence/simulation/` (see its `README.md`).

A Leimkuhler–Matthews integration of the ten-oscillator diffusion at six values of
$\varepsilon$ from $10^{-2}$ to $3.125\times10^{-4}$, seeded and deterministic, with the
script that draws `figures/switching.pdf` and writes `summary.json`. Marked
`used_by_proofs: false`; it illustrates the $\varepsilon^{-3/2}$ scale and the Markov-chain
limit of Theorem `thm:markov` and certifies nothing. Replay: `./run.sh all` from that
directory; `sha256sum -c SHA256SUMS` checks the tracked files.
