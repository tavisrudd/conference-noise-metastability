# Noise Chooses Six States: Barrierless Switching of Ten Kuramoto Oscillators

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24986561-blue.svg)](https://doi.org/10.5281/zenodo.24986561) · Originally published 2026-12-08 ([10.5281/zenodo.24986562](https://doi.org/10.5281/zenodo.24986562))

Tavis Rudd · December 2026

[Manuscript (PDF)](https://tavisrudd.github.io/conference-noise-metastability/main.pdf) · [Illustrated edition (PDF)](https://tavisrudd.github.io/conference-noise-metastability/main_illustrated.pdf) · [Visual companion (PDF)](https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf) · [TeX source](main.tex) · [Verification guide](verification/README.md)

**Place nine identical Kuramoto oscillators on a 3×3 grid and a tenth beside it. The tenth attracts all nine; two grid oscillators attract if they share a row or a column and repel otherwise. No configuration satisfies every pair, and the minimum energy is attained along a connected network: thirty arcs of minimum energy joining six binary states, in which every oscillator is in phase or in antiphase with the others. No energy barrier separates them.**

We prove that weak noise of diffusivity ε nevertheless selects the six binary states and makes the system switch among them on the polynomial timescale $\varepsilon^{-3/2}$. On that timescale the occupied state, observed at any finite set of times, converges to a random walk on the six states with explicit jump rates, both for the stationary process and for the process started from the stationary law near one state. The six states win by volume, not by energy: at each of them three restoring rates vanish, so that, together with the direction along an arc, the energy rises only quartically in four directions, vanishing along the arcs through the state; the region around the state therefore outweighs the narrow arcs, which act as resistors. The coupling matrix is a conference matrix ($C^{2} = 9I$). More generally, we prove the same selection and switching for graphs of straight arcs on a flat torus meeting at nondegenerate quartic junctions with a common number d > 2 of soft directions, on the timescale $\varepsilon^{-(d+2)/4}$. Six oscillators coupled in the same way have isolated minima and relax at Arrhenius rates, exponentially slow in 1/ε.

## Visual companion

Why does weak noise select six states when the ground energy is constant along every connecting arc? Five plates follow the ground-state graph, quartic junctions, Gibbs mass, arc resistance, and the six-state switching limit. [Read the visual guide (PDF)](https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf).

[![Cover. The doubled complete graph on six binary ground states highlights the two arcs between one pair.](visual_proof/pages/page-1.png)](https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf)

<p>
<a id="proof-thumbnails" name="proof-thumbnails"></a><a name="user-content-proof-thumbnails"></a>
<a href="https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf#page=2"><img src="visual_proof/pages/page-2.png" width="150" alt="Go to proof plate 1"></a>
<a href="https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf#page=3"><img src="visual_proof/pages/page-3.png" width="150" alt="Go to proof plate 2"></a>
<a href="https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf#page=4"><img src="visual_proof/pages/page-4.png" width="150" alt="Go to proof plate 3"></a>
<a href="https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf#page=5"><img src="visual_proof/pages/page-5.png" width="150" alt="Go to proof plate 4"></a>
<a href="https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf#page=6"><img src="visual_proof/pages/page-6.png" width="150" alt="Go to proof plate 5"></a>
</p>

<details>
<summary><strong>Show or hide all 5 plates</strong></summary>

<a id="proof-plate-1" name="proof-plate-1"></a><a name="user-content-proof-plate-1"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 1. Ten oscillators on a 3×3 grid with an apex give six binary states joined by fifteen circles.](visual_proof/pages/page-2.png)](https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf#page=2)

<a id="proof-plate-2" name="proof-plate-2"></a><a name="user-content-proof-plate-2"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 2. At a binary state, five quadratic directions remain and four soft directions form a quartic junction.](visual_proof/pages/page-3.png)](https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf#page=3)

<a id="proof-plate-3" name="proof-plate-3"></a><a name="user-content-proof-plate-3"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 3. Three transverse widths shrink along each horn, giving finite junction volume and concentration at the six states.](visual_proof/pages/page-4.png)](https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf#page=4)

<a id="proof-plate-4" name="proof-plate-4"></a><a name="user-content-proof-plate-4"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 4. Gaussian tube weight sets the reciprocal resistance density, which peaks at mid-arc.](visual_proof/pages/page-5.png)](https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf#page=5)

<a id="proof-plate-5" name="proof-plate-5"></a><a name="user-content-proof-plate-5"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 5. Fast valley relaxation and small horn resistance give a six-state random walk at finitely many rescaled times from valley equilibrium.](visual_proof/pages/page-6.png)](https://tavisrudd.github.io/conference-noise-metastability/visual_proof/noise_visual_proof.pdf#page=6)

</details>

## The idea in brief

**The ground states form a graph.** Because $C^{2} = 9I$, the energy is at least −15, with equality exactly when the phasors $e^{i\theta_j}$ lie in the +3 eigenspace. A short rectangle argument shows that every such state lies on one of fifteen circles, each joining two of the six binary states, so the ground states form a doubled complete graph $K_{6}$ (Theorem 2.1, formalized in Lean).

**Volume, not energy.** Along an arc eight restoring forces act, and at noise ε a piece of arc carries weight of order $\varepsilon^{4}$. At a binary state three of them vanish (Theorem 3.1) and the energy in four soft directions is an explicit quartic that vanishes only on the arcs. Its horns narrow fast enough in four dimensions to have finite volume, so each binary state carries weight $m_\star\varepsilon^{7/2}$, and the six states take all the probability (Theorem 4.2).

**The arcs are resistors.** A function that changes from one state to the next can do so cheaply only along the arcs, and Cauchy–Schwarz evaluates the cheapest profile: at fixed valley radius δ each arc conducts like a resistor of conductance $\varepsilon^{5} g_{\delta}$, and $g_{\delta} \to g = \sqrt{30}\,\pi^{4}/96$ as δ → 0 (Theorem 5.1). The waiting time is weight over conductance, of order $\varepsilon^{7/2}/\varepsilon^{5} = \varepsilon^{-3/2}$ (Theorem 6.1).

**From waiting times to a random walk.** Together with these capacities, two estimates turn this into a Markov chain (Theorem 7.2). Inside a valley the oscillators relax at rate at least of order $\varepsilon/\delta^{2}$, faster than the switching rate $\varepsilon^{3/2}$; this local Poincaré inequality (Theorem 7.1) needs more than two soft directions, as the finite mass does. And the horns are short resistors, so valley averages match the profile along the arcs. The mechanism theorem (Theorem 8.1) proves all of this for any graph of quartic junctions with d > 2; six oscillators are the contrast, with isolated minima and Arrhenius relaxation (Proposition 9.1).

**Scope.** The convergence is of finite-dimensional distributions, from the stationary law or from that law restricted to one valley; no convergence of whole paths, no start from a single point and no rate in ε is claimed. Higher-energy local minima of the order-ten energy have not been excluded.

## Verification

| Claim | Status | How to check |
|---|---|---|
| Order-10 matrix $C^2 = 9I$, six binary eigenstates, 15 pair-cut spectra ($h_j = 8/9$), $K_5$ quartic $\mathcal{Q}$, transverse Hessian $100I$, arc length, resistance $R$, conductance $g = \sqrt{30}\,\pi^4/96$ | exact symbolic certificate + independent stdlib rational replay | `make verify-sources` |
| Order-6 $C_6^2 = 5I$, symmetry group and sign-reversing coset of order 60 each, 32 binary equilibria, 20 minima & 30 saddles with exact Hessian factorizations, 30 rank-9 boundary double points (degree 252), $G(10,2)$ isomorphism, dodecahedral Laplacian charpoly, barrier $\Delta E$ & prefactor $\varkappa$ | exact SymPy computation; the boundary Jacobian ranks and obstructions, the orbit points and the Hessian characteristic polynomials are trusted single executions; the independent stdlib rational replay covers the rational/combinatorial subset ($C_6^2$, the group order, binary energies, $G(10,2)$, Faddeev–LeVerrier Laplacian, numeric $\Delta E, D, \varkappa$) | `make verify-sources` |
| Order-26 remark: the Paley(25) conference matrix has exactly 130 binary $+5$ eigenstates (complete search over all $2^{25}$ sign vectors), each of energy $-65$, and a three-dimensional flat torus of ground states | exact standard-library certificate; independent replay recounts the states as equitable two-partitions of the Paley graph | `make verify-sources` |
| SHA-256 manifest, hygiene check, and both stdlib-only replays | standard-library gate (no external dependencies) | `python3 verification/verify.py --check` |
| Ground-state graph, restoring rates along an arc, uniform quartic comparison & Gibbs limit, two-sided capacity limit, capacitary hitting time & one-sided spectral upper bound, general quartic-junction theorem and its elementary $d = 3$ instance, local Poincaré inequality, Markov-chain convergence (order ten and general $d$, stationary and valley-conditioned start), projective degree-252 properness & 2D sum-of-squares torus | proved in the manuscript | reading |
| Illustrative QMC estimate of $m_\star \approx 122.87$–$122.89$ and 1000-start local search at $n = 10$ | numerical diagnostics only; no proof uses them | `make verify-diagnostics` |
| Switching simulation of ten oscillators (Leimkuhler–Matthews, six noise levels, twelve seeded replicas each) and the figure comparing overlap-set occupation and valley agreement with the theorems | illustrative only; no proof uses it | `verification/evidence/simulation/` (`./run.sh figure` redraws from tracked data; `sha256sum -c SHA256SUMS`) |
| Byte-reproducible manuscript & visual companion PDFs | pinned Nix TeX toolchain (`SOURCE_DATE_EPOCH=1767225600`) | `make manuscript visual` |
| Lean 4 companion (`lean/`, Lean `v4.36.0`). `thm:graph` (complete): energy bound $E\ge-15$ with equality exactly on the $+3$ eigenspace; every ground state is a common phase times a point of one of the fifteen quadrature circles and conversely; circles meet only at shared binary states; modulo phase the ground-state locus is the disjoint union of six binary states and thirty open arcs (straight lines in the phase torus), two joining each pair, with energy $-15$. `thm:bridge` (fragment): for all thirty ordered pairs, the switched cut identities including $W(\cos2\tau)^2=9I-\sin^2(2\tau)\,G$. `lem:comparison` (fragment): the $K_5$ incidence identity $M^\top M=3I_5+J_5$ and the junction quartic $\mathcal Q(u)=(13p_2^2-20p_4)/8$ as a sum of squares vanishing exactly on the five ground-state lines, with normal Hessian $100I$. `thm:six-census` (fragment): $C_6^2=5I_6$, the 32 binary energies, the boundary block facts, the twenty three-phase minima forming $G(10,2)$ under an explicit phase-distance adjacency, and the two-torus sum-of-squares identity. `thm:time` (fragment): the limit arithmetic of the first-passage law with its analytic inputs as typed premises. `thm:markov` (fragment): the six-state limit chain $Q$ and, at $V=0$, its semigroup and stationary autocorrelation $1/6+(5/6)e^{-12gt/m_\star}$ | kernel-checked; axioms from none to `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `native_decide`, or custom axioms. Coverage: complete for `thm:graph`; fragments for `thm:bridge`, `lem:comparison`, `thm:time`, `thm:markov` and `thm:six-census`; absent for every other numbered statement, including `thm:mass`, `thm:cap`, `thm:general`, `thm:poincare`, `lem:ten-check` and the appendix lemmas. Proved in the manuscript only: the homeomorphism of the ground-state locus with the doubled $K_6$ and its first Betti number $25$ (stated after the theorem), the Hessian identification and $h_j=8/9$, the two-sided quartic comparison bounds and effective-energy expansion, the order-six Bézout degree, Morse data, saddle energies and saddle connections, the diffusion objects and premises of the first-passage law, and the resolvent and finite-dimensional-distribution limits | `lean/README.md` |

## Acknowledgments

This investigation was prompted by Steven Strogatz's reflections on the steady state of human mathematics ([December 7, 2026](https://x.com/stevenstrogatz/status/2130004376160743450)). Rather than treating a paper as a fixed, timestamped artifact, we treat it as an open-ended exploration: looking back at our earlier work on [balanced cuts of conference matrices](https://github.com/tavisrudd/conference-cut-spectra), we asked how that structure might evolve into a dynamical result Steven would appreciate.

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
