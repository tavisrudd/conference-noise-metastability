# Evidence and trust map

This supplement contains two deterministic exact evidence bundles and one
non-load-bearing numerical diagnostic script. Each exact bundle has a SymPy
generator (`--check` mode), a canonical sorted JSON certificate, and an
independently written standard-library rational replay.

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

## Numerical diagnostics (non-load-bearing)

File: `evidence/numerical_diagnostics.py`.

Runs scrambled Sobol QMC with singularity subtraction for $K$ (4 fixed seeds)
and 1000-start L-BFGS-B optimization on $n=10$. Marked `load_bearing: false`;
no theorem in the manuscript depends on its output.
