# Noise Chooses Six States: Barrierless Switching of Ten Kuramoto Oscillators

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24986561-blue.svg)](https://doi.org/10.5281/zenodo.24986561) · Originally published 2026-12-08 ([10.5281/zenodo.24986562](https://doi.org/10.5281/zenodo.24986562))

Tavis Rudd · December 2026

[Manuscript (PDF)](main.pdf) · [Illustrated edition (PDF)](main_illustrated.pdf) · [Visual companion (PDF)](visual_proof/noise_visual_proof.pdf) · [TeX source](main.tex) · [Verification guide](verification/README.md)

**We prove that arbitrarily weak noise selects six binary states among ten identical Kuramoto phase oscillators with attractive and repulsive couplings arranged as a conference matrix (a symmetric $\pm 1$ coupling matrix $C$ with zero diagonal and $C^2 = 9I$), even though the minimum-energy configurations form a connected network of thirty zero-energy arcs joining those six states.**

The mechanism is entropic: at each binary state (where every oscillator is in phase or in antiphase with the others), three transverse restoring forces vanish, leaving a wide, quartically flat basin whose volume outweighs the narrow arcs, so the stationary distribution concentrates there. On the timescale $\varepsilon^{-3/2}$ in the noise strength $\varepsilon$, the stationary process converges in finite-dimensional distributions to a six-state Markov chain that hops along the arcs. The arcs act as resistors of exact conductance $\sqrt{30}\,\pi^4 / 96$, in units where couplings are not divided by the number of oscillators, and the reduction persists under any fixed smooth perturbation $\varepsilon V$ of the energy, with explicit rates. Switching is thus polynomially slow, with no barrier to cross. Six oscillators with the corresponding couplings behave classically: twenty isolated minima joined by thirty saddles in a dodecahedral pattern, with Arrhenius switching exponentially slow in $1/\varepsilon$. Along each arc, the restoring rates and the resistance are both set by the eigenvalues of a cut of the coupling matrix. A general local theorem gives the same selection at any locally nondegenerate quartic junction with more than two soft dimensions.

## Method

For a real symmetric conference matrix $C$ of order $n$ ($C^2 = (n-1)I$), the frustrated phase energy $E(\theta) = -\frac{1}{2}z^* C z$ ($z_j = e^{i\theta_j}$) satisfies the spectral-defect identity $E + n\ell/2 = \ell\|P_- z\|^2$ with $\ell = \sqrt{n-1}$. On the phase quotient $\mathbb{T}^n/S^1$, we study the reversible diffusion $L_{\varepsilon,V} = \varepsilon\Delta - \nabla(U + \varepsilon V)\cdot\nabla$.

1. **Ground-state graph and optical–dynamical bridge (§§2–3).** At $n = 10$, the ground-state locus $\{E = -15\}$ is the doubled complete graph $K_6$: fifteen quadrature circles (thirty geodesic arcs) meeting at six binary $+3$ eigenstates. Along any binary-to-binary quadrature circle, classical two-projection algebra identifies the transverse Hessian eigenvalues as $\lambda_j^\pm(\tau) = \ell(1 \pm \sqrt{1 - h_j\sin^2(2\tau)})$, where $h_j$ are the nonzero cut transmission eigenvalues of the off-diagonal block $R$. At $n = 10$, $k = 3$ and $h_j = 8/9$, so the transverse Gaussian volume $w(\tau) \propto \sin^{-3}(2\tau)$ diverges non-integrably at the six junctions.
2. **Quartic junction normal form and entropic selection (§4).** Eliminating the five fast modes at each binary vertex via $K_5$ incidence coordinates yields the exact nonnegative homogeneous quartic $\mathcal{Q}(u) = (13(\sum u_a^2)^2 - 20\sum u_a^4)/8$, vanishing precisely on the five incident ground-state lines. A uniform quartic comparison (Lemma 4.1) controls the singular tails and yields $Z_{\varepsilon,V} \sim K\varepsilon^{7/2}\sum_{i=1}^6 e^{-V(s_i)}$, weak convergence of $\mu_{\varepsilon,V}$ to the six binary vertices, and $U/\varepsilon \Rightarrow \mathrm{Gamma}(7/2, 1)$.
3. **Two-sided capacity limit and polynomial first-passage law (§§5–7).** For fixed small vertex balls $A_i^\delta$, tubular Gaussian integration (upper bound) and transverse rescaling with weak $H^1$ lower semicontinuity across all thirty disjoint tubes (lower bound) prove $\varepsilon^{-5}\mathcal{C}_{\varepsilon,V}^\delta(a) \to \sum_{e=ij} g_{e,\delta,V}(a_i - a_j)^2$, with sequential $\delta \downarrow 0$ unbiased full-arc conductance $g = \sqrt{30}\,\pi^4/96$ and the optical-cut resistance formula of §5. Green's identity gives $\lim_{\varepsilon\downarrow 0} \varepsilon^{3/2}\mathbb{E}_{\nu_{A,B}}\tau_B = K e^{-V(s_i)}/\sum_{e\ni i} g_{e,\delta,V}$ for the capacitary boundary start $\nu_{A,B}$, and min–max gives the one-sided spectral upper bound $\limsup_{\varepsilon\downarrow 0} \lambda_j/\varepsilon^{3/2} \le 12g/K$ ($V = 0$). Theorem 7.1 abstracts the mechanism to compact flat $N$-tori with whole-line-germ quartic junctions and $d > 2$ soft modes (timescale $\varepsilon^{-(d+2)/4}$; $d = 2$ marginal).
4. **Local Poincaré inequality and Markov-chain convergence (§8).** Although the unbounded limit measure $e^{-q(X)}\,\mathrm{d}X$ on $\mathbb{R}^d$ has zero spectral gap, truncating to a sheared junction cylinder $\widetilde{A}_i^\delta$ yields a uniform local Poincaré inequality with spectral gap $\ge c\,\varepsilon/\delta^2$ via Bakry–Émery in the fast modes, Holley–Stroock on the core, and Muckenhoupt's 1D Hardy inequality along polar horns ($d > 2$). This beats the transition rate $\varepsilon^{(d+2)/4}$ precisely for $d > 2$ and proves $L^2(\mu_{\varepsilon,V})$ resolvent convergence and finite-dimensional Markov-chain convergence to $Q$ without excluding higher-energy traps.
5. **Order-six Arrhenius counterpart (§9 and Appendix A).** At $n = 6$, projective compactification in $\mathbb{P}^5_z \times \mathbb{P}^5_w$ proves Bézout degree saturation $252 = 60 + 32 + 40 + 120$: exactly $132$ physical Morse critical points, $20$ minima, $30$ index-one saddles forming the dodecahedral graph $G(10,2)$ (via an exact 2D invariant sum-of-squares torus), and exponential spectral gap $\lambda_1 \sim (3 - \sqrt{5})\kappa e^{-\Delta E/\varepsilon}$ via Michel's Theorem 7.1.

## Verification

| Claim | Status | How to check |
|---|---|---|
| Order-10 matrix $C^2 = 9I$, six binary eigenstates, 15 pair-cut spectra ($h_j = 8/9$), $K_5$ quartic $\mathcal{Q}$, transverse Hessian $100I$, arc length, resistance $R$, conductance $g = \sqrt{30}\,\pi^4/96$ | exact symbolic certificate + independent stdlib rational replay | `make verify-sources` |
| Order-6 $C_6^2 = 5I$, $|G| = |H| = 60$, 32 binary equilibria, 20 minima & 30 saddles with exact Hessian factorizations, 30 rank-9 boundary double points (degree 252), $G(10,2)$ isomorphism, dodecahedral Laplacian charpoly, barrier $\Delta E$ & prefactor $\kappa$ | exact SymPy certificate; independent stdlib rational replay covers the rational/combinatorial subset ($C_6^2$, $|G|$, binary energies, $G(10,2)$, Faddeev–LeVerrier Laplacian, numeric $\Delta E, D, \kappa$) | `make verify-sources` |
| SHA-256 manifest, hygiene check, and both stdlib-only replays | standard-library gate (no external dependencies) | `python3 verification/verify.py --check` |
| Ground-state graph (§2), optical–dynamical bridge (§3), uniform quartic comparison & Gibbs limit (§4), two-sided capacity limit (§5), capacitary hitting time & one-sided spectral upper bound (§6), general quartic-junction theorem (§7), local Poincaré inequality & Markov-chain convergence (§8), projective degree-252 properness & 2D sum-of-squares torus (Appendix A) | proved in the manuscript | reading |
| Illustrative QMC estimate of $K \approx 122.87$–$122.89$ and 1000-start local search at $n = 10$ | non-load-bearing numerical diagnostics only | `make verify-diagnostics` |
| Byte-reproducible manuscript & visual companion PDFs | pinned Nix TeX toolchain (`SOURCE_DATE_EPOCH=1767225600`) | `make manuscript visual` |
| Lean 4 companion (`lean/`, Lean `v4.36.0`): integer matrix identities for the order-10 matrix and its six binary eigenstates ($C_{ii}=0$, $C=C^\top$, $C^2=9I$, $CV=3V$, $V^\top V=12I_6-2J_6$, $VV^\top=6I_{10}+2C$); for unit-modulus $z$, the energy identity $E(z)+15=3\lVert P_-z\rVert^2$, so $E\ge-15$ with equality exactly when $Cz=3z$; every point $s_a\cos\tau+i\,s_b\sin\tau$ of the fifteen circles is a ground state; for all thirty ordered pairs of binary eigenstates, the switched cut identities $|S|=4$, $W_0W_1+W_1W_0=0$, $W_0^2+W_1^2=9I$, $W_1^3=8W_1$, $\mathrm{tr}_S G=24$, $\mathrm{tr}\,G=48$, and $W(\cos2\tau)^2=9I-\sin^2(2\tau)\,G$; at each binary vertex the ten coordinates are the edges of $K_5$ ($M^\top M=3I_5+J_5$), and the junction quartic $\mathcal Q(u)=(13p_2^2-20p_4)/8$ on $\sum u=0$ is a sum of squares, vanishes exactly on the five lines through permutations of $(4,-1,-1,-1,-1)$, and has normal Hessian $100I$ there | kernel-checked; axioms `propext`, `Quot.sound` (matrix identities) and additionally `Classical.choice` (energy and circle statements, via Mathlib's real and complex numbers). Partial: `thm:graph`, `thm:bridge`, and `lem:comparison` at fragment level; the completeness of the fifteen circles, their intersections, the doubled-$K_6$ topology, the Hessian identification, the derivation of $h_j=8/9$, the two-sided quartic comparison bounds, and the effective-energy expansion are proved only in the manuscript | `lean/README.md` |

## Acknowledgments

This investigation was prompted by Steven Strogatz's reflections on the steady state of human mathematics ([December 7, 2026](https://x.com/stevenstrogatz/status/2130004376160743450)). Rather than treating a paper as a fixed, timestamped artifact, we treat it as an open-ended exploration: looking back at our earlier work on [balanced cuts of conference matrices](https://doi.org/10.5281/zenodo.21766747), we asked how that structure might evolve into a dynamical result Steven would appreciate. The mathematical question answered here was not among the questions posed at the outset.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with
proof exploration, literature research, exact computation, verification,
and manuscript drafting and revision. The author checked the resulting
arguments, computations, code, and cited sources, reviewed and edited all
AI-assisted material, and assumes responsibility for all content.

## Citation

Tavis Rudd, *Noise Chooses Six States: Barrierless Switching of Ten Kuramoto Oscillators*, December 2026, DOI [10.5281/zenodo.24986561](https://doi.org/10.5281/zenodo.24986561). The repository is `tavisrudd/conference-noise-metastability` on GitHub.

## License

Creative Commons Attribution 4.0 International. [License text](LICENSE)
