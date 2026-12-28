# Complete Resolution of PC-12940: Obstructions to Adapting the Four-Dimensional Light-Ray Scale-to-Conformal Proof to 2+1 Dimensions

**Problem:** Physics Commons [PC-12940](https://openrsi.foundation/openrsi-physics/#commons/p/PC-12940) (*Three-dimensional version of the light-ray proof that scale invariance implies local conformal invariance*)

---

## Executive Summary & Main Verdict

**Main Result (Negative Answer to Adaptation Question).** The four-dimensional light-ray / null-plane exchange proof that scale invariance implies local conformal invariance (OpenAI preprint, 26 Sep 2026; reviewed with Astra's Jordan-block extension in Nakayama, `arXiv:2611.39283v2`) **cannot be adapted** to $2+1$ spacetime dimensions ($d = 3$, one transverse null-plane coordinate $y \in \mathbb{R}$).

We establish this at **two progressively stronger levels**, and formalize all core theorems in **Lean 4** (`lean/PC12940/`, zero `sorry`, verified against only Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`):

1. **Exact 2+1D Adaptation of Sections 2–4 & Breakdown of the 4D Logarithmic Flux-Tail Pairing (Theorems 1–3):**
   - Sections 2 and 3 (purely timelike spectrum, 5-channel vacuum decomposition $\{l, j_z, j_1, s_z, s_{z1}\}$, radial comparison operators $h_{-1/2}, h_{+1/2}, h_{3/2}$, bounded null-cut Ward identity with improved $O(\delta^{3/2})$ normal-face error, and commuting positive measure $\mu$ with $\mu(1)=\mathbf{1}$, $\mu(z)=0$, $\kappa=\mu(z^2)\le h$) carry over to $d=3$ (up to the parity-odd two-point subtlety in Theorem 5).
   - The exact 2+1D Hankel transfer identity $(\mathcal{H}_{3/2}\mathcal{C}F)(v) = \frac{1}{v}\int_0^v F(r)\,dr - F(v)$ yields an exact exterior tail $\mathcal{U}(c\,\mathcal{C}F)(\lambda) = (\int_0^R F(v)\,dv)\lambda^{-1} d_c$ ($\lambda > R$) with $d_{j_z} = -d_l$ and $d_{s_z} = -\frac{1}{2} d_l$ (Theorem 1).
   - The full $[T_{nn}, T_{\bar n\bar n}]$ two-horizon dispersion equations across all 5 channels undergo an exact position-space order-halving reduction to 0th-order `(l)`, 1st-order `(V1), (V2)`, and 2nd-order `(T1), (T2)` equations (Theorem 2).
   - In $d=4$, the single-scale radial plateau pairing $\int_1^L \lambda^2 \cdot (\lambda^{-2})^2 \cdot \lambda\,d\lambda = \log L$ is logarithmically bulk-dominated and isolates $\|d_l\|^2 = 0$. In $d=3$, $\int_1^L \lambda^2 \cdot (\lambda^{-1})^2\,d\lambda = L - 1$ is **linearly upper-edge dominated**, so the 4D plateau step fails. A refined two-scale pairing extracts the exact unconditional Mellin zero $\langle \widehat{M}_{j_z}(3i/2) \mid d_l \rangle = 0$ (and $\langle d_l \mid \widehat{M}_{s_z}(3i/2)\rangle = -\frac{\pi}{4}\langle d_l \mid M_1^+ \mid d_l \rangle$), which by vector-valued Schwarz–Pick gives only the sharp non-vanishing upper bound $\|d_l\| \le \frac{1}{2}\|j_z\|$ (Theorem 3).

2. **Sharp Unconditional No-Go Theorem for ALL of Section 4 in 2+1D (Theorem 4 — Main Result):**
   - We construct an **explicit, closed-form, unitary, parity-even, dilation-covariant, projection-valued-measure, exact-isometry ($\ker\kappa = 0$) 2+1D Section 4 model** on $\mathcal{H} = L^2(\mathbb{R}_+, d\lambda; \mathcal{K})$ with $\mathcal{K} = L^2((-\frac{\pi}{2},\frac{\pi}{2}), \frac{2}{\pi}\cos^2\theta\,d\theta)\otimes\mathbb{C}^6$, commuting spectral measure $\mu_1(dw) = \frac{2}{\pi}\frac{dw}{(1+w^2)^2}\mathbf{1}$, $h = \kappa = \lambda^2$, and a single inner Blaschke factor $B(\omega) = \frac{\omega - i/2}{\omega + i/2}$.
   - This model satisfies **every single structural input and output of Sections 2–4 simultaneously**: strict positive definiteness of the $6\times 6$ fiberwise Gram matrix $H(\theta) \succ 0$ for all $\theta \in \mathbb{R}$, exact parity invariance, exact constant-norm two-point isometry and orthogonality $\langle \widehat{M}_a(\omega) \mid \widehat{M}_b(\omega)\rangle_{\mathcal{K}} = c_a \delta_{ab}$ for all $\omega \in \mathbb{R}$ ($c_{j_z}=c_{j_1}$, $c_{s_z}=c_{s_{z1}}$), exact spectral comparisons $\mathbf{1}_{(s,\infty)}(\kappa)\mathbf{1}_{[0,s]}(h_\nu)=0$ on all local channels ($c_V, c_T, j_1, s_{z1}, l, j_z, s_z$), and **all five** two-horizon dispersion equations `(l)`, `(V1)`, `(V2)`, `(T1)`, `(T2)` (hence also the full unreduced 2nd-order `D:two-horizon` and 4th-order spin-2 equations) identically on $(\mathbb{R}\setminus\{0\})^2 \times (0,\infty)$ — **yet has $d_l = -2e_0 \neq 0$ ($\|d_l\|^2 = 4 > 0$)**!
   - **Logical Consequence:** No refinement of the Section 4 two-horizon $[T_{nn}, T_{\bar n\bar n}]$ dispersion system in 2+1D can prove $d_l = 0$ (the 2+1D analogue of Proposition `D:critical-comparison`). Any proof of $d_l = 0$ in 2+1D strictly requires genuinely new physical input beyond the Section 2–4 framework.

3. **Complete Audit of Downstream 2+1D Breakdowns in Sections 2, 5, 6, 7, 8 (Theorems 5–8):**
   Even if $d_l = 0$ were supplied independently, four additional steps of the 4D manuscript break down in $d = 3$:
   - **Theorem 5 (Sections 2 & 5, `C:canonical-Pi`):** Without assuming parity, unitary local Poincaré- and scale-invariant conserved currents ($\Delta=2$) and traceless conserved stress tensors ($\Delta=3$) in 2+1D admit causal, Wightman-positive parity-odd separated two-point functions $W^{\rm odd}_{\mu\nu}(p) = i\tilde{c}_J \epsilon_{\mu\nu\rho} p^\rho \theta(p^0)\theta(p^2)$ ($|\tilde{c}_J| \le c_J$) and $W^{\rm odd}_{\mu\nu,\rho\sigma}(p)$ ($|\tilde{c}_T| \le c_T/2$) that violate finite special conformal invariance and break symmetry of the canonical generator $K_n$ via the boundary term $-i\tilde{c}_J u(0)v'(0) \neq 0$.
   - **Theorem 6 (Section 5, `C:low-energy`):** The universal low-energy bound degrades from $\Lambda^1$ ($d=4$) to $\Lambda^{1/2}$ ($d=3$), making $R\cdot(N/R)^{1/2} = \sqrt{NR} \to \infty$ for quadratic conformal Killing fields; moreover, the $\Lambda^1$ bound itself is **false** in 2+1D unitary CFTs containing scalar primaries with $\frac{1}{2} \le \Delta < 1$ (including the 3D free scalar $\Delta=\frac{1}{2}$ and the 3D Ising spin $\sigma$, $\Delta_\sigma \approx 0.518$).
   - **Theorem 7 (Section 6, `E:accessible-scalar`):** The 2+1D massless little group $\mathbb{R}$ (generated by the parabolic null rotation $W = J - K_2 \in \mathfrak{so}(1,2)$, with $[K_1, W] = W$) still supports continuous-spin ($\rho \neq 0$) representations, while Huygens' principle fails in odd dimension $d = 3$, breaking $X_- \subset X_+'$ in the modular-group exclusion argument.
   - **Theorem 8 (Section 7, `P:interpolation` & `P:short-covariance`):** For $q = 4$ in $d = 3$, the 16 rational interpolation functions $f_I(b) = \prod_{j\in I}\frac{4 b\cdot e_j}{1 + 2 b\cdot(x_j - o)}$ satisfy an **exact universal $4\times 4$ determinant syzygy** $\sum_{I} c_I f_I(b) \equiv 0$ on **all of $\mathbb{R}^3$** (with $c_\emptyset = 0$ and $c_{\{1,2,3,4\}} \neq 0$ for non-coplanar $x_j$), unconditionally falsifying Lemma `P:interpolation` at $q=4$ (rank $\le 15/16$ on $\mathbb{R}^3$, and $\le 14/16$ in the homogeneous null-cone limit).
   - **What DOES survive downstream:** Section 5 angular-cap estimates (`C:cap-norms`, `C:plane-amplitude`), moving-null-plane zero-capacity, `C:K-domains`, `C:Q-zero`, `C:cone-modularity`, `C:time-mobius`; Section 7 radial harmonic calculus (`P:radial-low-energy`, even simpler in $d=3$ since unitarity rules out $q=1, h=1$ without a Maxwell test); and Section 8 ambient reconstruction (`08-reconstruction.tex`, where the Thomas operator $\mathscr{D}_A(w) = (1+2w)\partial_A - X_A\partial_{\rm amb}^2$ has $X^A\mathscr{D}_A(w) = w(1+2w) \neq 0$ for all $w \in \mathbb{Z}_{<0}$ and Poisson's solid-disk formula replaces Kirchhoff's formula).

**Scope Clarification.** Our results refute the adaptability of the 4D light-ray proof architecture (specifically Section 4 and four downstream steps) to 2+1D. They do **not** disprove the underlying physical conjecture that unitary local Poincaré- and scale-invariant 2+1D QFTs with a local virial current are conformally invariant; rather, they establish rigorously that any proof in 2+1D must go strictly beyond the Section 2–4 two-horizon dispersion framework and bypass the four downstream $d=3$ obstructions.

---

## 1. Exact 2+1D Kinematics, Vacuum Decomposition, and Radial Comparisons (Sections 2–3)

In $d = 2+1$ Minkowski space $\mathbb{R}^{1,2}$ with signature $(+,-,-)$, introduce future null vectors $n, \bar n$ with $n\cdot\bar n = 1$ and a single unit transverse vector $e_1$ ($e_1^2 = -1$, $e_1\cdot n = e_1\cdot\bar n = 0$):
$$x = v n + u\bar n + y e_1, \qquad p = a n + b\bar n + k e_1, \qquad p^2 = 2ab - k^2 = M^2 > 0, \qquad d^3 p = \frac{db}{b}\,dk\,M\,dM.$$
For a local symmetric conserved stress tensor $T_{\mu\nu}$ ($\Delta_T = 3$) with trace $\Theta = T^\mu{}_\mu = \partial^\mu V_\mu$ ($\Delta_\Theta = 3$, $\Delta_V = 2$, and target scalar improvement $\Delta_L = 1 > \frac{d-2}{2} = \frac{1}{2}$):
- **Purely timelike spectrum:** The light-cone amplitude degrees are $\Delta_V - \frac{1}{2} = \frac{3}{2} > 1$ and $\Delta_T - \frac{1}{2} = \frac{5}{2} > 2$, excluding light-cone support exactly as in $d=4$.
- **Five-channel vacuum decomposition:** Define $l := -\Theta/M^2$, $J_\mu := V_\mu - i p_\mu l$, $t_{\mu\nu} := T_{\mu\nu} - \frac{1}{2}(-\eta_{\mu\nu} M^2 + p_\mu p_\nu) l$. In the adapted rest frame $\{e_z, e_1\}$ (with $e_z^2 = e_1^2 = -1$, $p\cdot e_A = 0$), tracelessness $s_{11} = -s_{zz}$ eliminates the transverse-traceless tensor $s_{ij}^{\rm TF}$ completely, leaving **five** constant-polarization vacuum channels:
  $$l, \quad j_z, \quad j_1, \quad s_z, \quad s_{z1},$$
  with local null projections
  $$c_V = l + j_z, \qquad c_T = \tfrac{1}{2} l + s_z, \qquad V(q_1) = i b M j_1, \qquad T(n, q_1) = b^2 M s_{z1}.$$
- **Radial comparison operators:** Conjugating $L^2(\mathbb{R}_+, M\,dM)$ by $M^{1/2}$ to $L^2(\mathbb{R}_+, dM)$, the 2+1D radial comparison operators $h_\nu = -\partial_M^2 + (\nu^2 - \frac{1}{4})/M^2$ take the exact orders:
  - $\nu = -\frac{1}{2}$ ($c_V, c_T$): Neumann $-\partial_M^2$, diagonalized by the unitary cosine transform $(\mathcal{C}F)(M) = \sqrt{\frac{2}{\pi}}\int_0^\infty \cos(Mv) F(v)\,dv$;
  - $\nu = +\frac{1}{2}$ ($j_1, s_{z1}$): Dirichlet $-\partial_M^2$, diagonalized by the unitary sine transform $(\mathcal{S}F)(M) = \sqrt{\frac{2}{\pi}}\int_0^\infty \sin(Mv) F(v)\,dv$;
  - $\nu = +\frac{3}{2}$ ($l, j_z, s_z$): $-\partial_M^2 + 2/M^2$, diagonalized by the unitary spherical Bessel transform $(\mathcal{H}_{3/2}G)(M) = \sqrt{\frac{2}{\pi}}\int_0^\infty \left(\frac{\sin(Mv)}{Mv} - \cos(Mv)\right) G(v)\,dv$.
- **Section 3 (Null-cut Ward identity and commuting measure $\mu$):** The bounded-profile Ward identity `03-null-current.tex` adapts cleanly to 2+1D (the normal-face error integral actually improves from $O(\delta)$ to $O(\delta^{3/2})$ in one transverse dimension). It yields a positive commuting operator-valued measure $\mu(dz)$ on $\mathbb{R}$ commuting with $h, Y, b$ and obeying
  $$\mu(\mathbb{R}) = \mathbf{1}, \qquad \int_{\mathbb{R}} z\,\mu(dz) = 0, \qquad \kappa := \int_{\mathbb{R}} z^2\,\mu(dz) \le h,$$
  together with the spectral comparison $\mathbf{1}_{(s,\infty)}(\kappa)\mathbf{1}_{[0,s]}(h_\nu) = 0$ on every channel above. On the positive spectral subspace $\mathcal{H}_{b>0,\kappa>0} \cong L^2(\mathbb{R}_+, d\lambda; \mathcal{K})$ ($\lambda = \sqrt{\kappa}$), dilation covariance identifies $\mu(dz)$ fiberwise with $\mu_1(dz/\lambda)$, where $\mu_1$ is a fixed commuting positive measure on $\mathbb{R}$ with $m_0 = \mathbf{1}$, $m_1 = 0$, $m_2 = \mathbf{1}$.

---

## 2. Exact 2+1D Hankel Leakage, Order-Halving Reduction, and Breakdown of the 4D Plateau Step (Theorems 1–3)

### Theorem 1 (Exact 2+1D Hankel Leakage and Mellin Representation)
1. *(Kernel & Transfer Identity; formalized in `HankelTransfer.lean`)* For all $M, v \neq 0$,
   $$\frac{\sin(Mv)}{Mv} - \cos(Mv) = \frac{1}{v}\int_0^v \cos(Mr)\,dr - \cos(Mv),$$
   so on $L^2(\mathbb{R}_+, dv)$ the unitary transfer $\mathcal{H}_{3/2}\mathcal{C}$ and its adjoint $\mathcal{C}\mathcal{H}_{3/2}$ are given explicitly by
   $$(\mathcal{H}_{3/2}\mathcal{C} F)(v) = \frac{1}{v}\int_0^v F(r)\,dr - F(v), \qquad (\mathcal{C}\mathcal{H}_{3/2} G)(r) = \int_r^\infty \frac{G(v)}{v}\,dv - G(r).$$
2. *(Exact $2+1$D Tail Lemma)* For $c \in \{l, j_z, s_z\}$, there exist fixed multiplicity vectors $d_c \in \mathcal{K}$ such that for every $F \in C_c^\infty(0, R)$,
   $$\mathcal{U}(c\,\mathcal{C} F)(\lambda) = \left(\int_0^R F(v)\,dv\right)\lambda^{-1} d_c \quad \text{a.e. } \lambda > R, \qquad d_{j_z} = -d_l, \quad d_{s_z} = -\tfrac{1}{2} d_l.$$
3. *(Exact Mellin Representation)* Under the unitary Mellin map $(JF)(x) = e^{x/2} F(e^x)$, $\widehat{JF}(\omega) = \int_{-\infty}^\infty e^{-i\omega x}(JF)(x)\,dx$, causality $\mathbf{1}_{(s,\infty)}(\kappa)\mathbf{1}_{[0,s]}(h_\nu) = 0$ is equivalent to bounded analyticity in the upper half-plane $\mathbb{C}_+ = \{\mathrm{Im}\,\omega > 0\}$:
   $$\widehat{K}_c(\omega) = \frac{\frac{1}{2} - i\omega}{\frac{1}{2} + i\omega}\,\widehat{M}_c(\omega) \quad (c \in \{l, j_z, s_z\}), \qquad \widehat{M}_c, \widehat{K}_{j_1}, \widehat{K}_{s_{z1}} \in H^\infty(\mathbb{C}_+; \mathcal{K}), \qquad \widehat{M}_c(i/2) = d_c.$$

*Proof.* Integrate $\cos(Mr)$ from $0$ to $v$ to get the kernel identity. If $\mathrm{supp}\,G \subset [0, R]$, then $\mathrm{supp}\,(\mathcal{C}\mathcal{H}_{3/2} G) \subset [0, R]$ and $\int_0^R (\mathcal{C}\mathcal{H}_{3/2} G)(r)\,dr = 0$; conversely, if $\mathrm{supp}\,F \subset [0, R]$ and $\int_0^R F(r)\,dr = 0$, then $\mathrm{supp}\,(\mathcal{H}_{3/2}\mathcal{C} F) \subset [0, R]$, so the $\nu = \frac{3}{2}$ comparison forces $\mathcal{U}(c\,\mathcal{C} F)(\lambda) = 0$ for $\lambda > R$. Thus the exterior tail factors through the single linear functional $F \mapsto \int_0^R F(v)\,dv$; dilation covariance on $L^2(\mathbb{R}_+, d\lambda; \mathcal{K})$ fixes the $\lambda^{-1}$ decay. Linearity and the $\nu = -\frac{1}{2}$ comparisons on $c_V = l + j_z$ and $c_T = \frac{1}{2}l + s_z$ give $d_l + d_{j_z} = 0$ and $\frac{1}{2} d_l + d_{s_z} = 0$. In logarithmic coordinates $u = \log(\lambda/v)$, the kernel of $\mathcal{H}_{3/2}\mathcal{C}$ is $e^{-u/2}\mathbf{1}_{u>0} - \delta(u)$, whose Fourier transform is $\frac{1}{\frac{1}{2}+i\omega} - 1 = \frac{\frac{1}{2}-i\omega}{\frac{1}{2}+i\omega}$. $\square$

### Theorem 2 (Exact 2+1D Two-Horizon Dispersion System & Order-Halving Reduction)
Let $\mathsf{R} \in SO^+(1, 2)$ be the proper orthochronous rotation $(t, x, y) \mapsto (t, -x, -y)$ exchanging $n \leftrightarrow \bar n$ and sending $e_1 \mapsto -e_1$ (no parity symmetry is assumed). In the 2+1D $[T_{nn}, T_{\bar n\bar n}]$ two-horizon dispersion setup:
1. The unregularized $\bar n$-horizon creating wave is
   $$\chi^n(r, M) = \frac{M^2 + r^2}{2}\, l + \left(r^2 - 7M^2 + \frac{8M^4}{M^2 + r^2}\right) s_z + \left(-4Mr + \frac{8M^3 r}{M^2 + r^2}\right) s_{z1}.$$
   Testing against $g_2 \in C_c^\infty(\mathbb{R}\setminus\{0\})$ annihilates all polynomial terms in $r$ and yields the exact position-space creating kernel
   $$\chi_{\rm pos}(z_2, M) = 4 M^3 e^{-M|z_2|}\big(s_z - i\,\mathrm{sgn}(z_2)\, s_{z1}\big),$$
   whose cosine and sine transforms are $F_z(v; z_2) = \sqrt{\frac{2}{\pi}}\cdot 24\frac{z_2^4 - 6z_2^2 v^2 + v^4}{(z_2^2 + v^2)^4}$ and $F_1(v; z_2) = \sqrt{\frac{2}{\pi}}\cdot 96\frac{|z_2|v(z_2^2 - v^2)}{(z_2^2 + v^2)^4}$.
2. Writing $A_c(q, r; M_o) = [\mu_n(q)\chi^n_{\rm reg}(r)]_{c^{(n)}}(M_o)$ and $B_c(q, r; M_o) = \epsilon_c A_c(-r, -q; M_o)$ ($\epsilon_c = +1$ for $l, j_z, s_z$; $\epsilon_c = -1$ for $j_1, s_{z1}$) with $w = q + r$ and $D_o = M_o^2 + w^2$, the full two-horizon dispersion equations (modulo separated polynomials $P_q + P_r$) are:
   - **Spin 0:** $A_l - B_l = 0$;
   - **Spin 1:** $D_o A_{j_z} - (w^2 - M_o^2) B_{j_z} + 2 M_o w B_{j_1} = 0$ and $D_o A_{j_1} + (w^2 - M_o^2) B_{j_1} + 2 M_o w B_{j_z} = 0$;
   - **Spin 2:** $D_o^2 A_{s_z} - (w^4 - 6 M_o^2 w^2 + M_o^4) B_{s_z} + 4 M_o w(w^2 - M_o^2) B_{s_{z1}} = 0$ and $D_o^2 A_{s_{z1}} + (w^4 - 6 M_o^2 w^2 + M_o^4) B_{s_{z1}} + 4 M_o w(w^2 - M_o^2) B_{s_z} = 0$.
3. *(Exact Order-Halving Reduction)* In diagonal position coordinates $z_1 = s + t/2$, $z_2 = s - t/2$ (so $D = i(\partial_{z_1} + \partial_{z_2}) = i\partial_s$, and $(z_1, z_2) \mapsto (-z_2, -z_1)$ sends $s \mapsto -s$ fixing $t$), temperedness cancels the redundant $(\partial_s - M_o)$ and $(\partial_s - M_o)^2$ factors unconditionally on $(\mathbb{R}\setminus\{0\})^2$, reducing the system to:
   - **`(l)` (0th order):** $\mathcal{A}_l(s + \frac{t}{2}, s - \frac{t}{2}; M_o)$ is **even** in $s$;
   - **`(V1), (V2)` (1st order):** $(\partial_s + M_o)(\mathcal{A}_{j_z} + i\mathcal{A}_{j_1})$ is **odd** in $s$, equivalently
     $$M_o(A_{j_z} + B_{j_z}) + w(A_{j_1} + B_{j_1}) = 0, \qquad M_o(A_{j_1} - B_{j_1}) - w(A_{j_z} - B_{j_z}) = 0;$$
   - **`(T1), (T2)` (2nd order):** $(\partial_s + M_o)^2(\mathcal{A}_{s_z} + i\mathcal{A}_{s_{z1}})$ is **even** in $s$, equivalently
     $$(M_o^2 - w^2)(A_{s_z} - B_{s_z}) + 2 M_o w (A_{s_{z1}} - B_{s_{z1}}) = 0, \qquad (M_o^2 - w^2)(A_{s_{z1}} + B_{s_{z1}}) - 2 M_o w (A_{s_z} + B_{s_z}) = 0.$$
   Conversely (`reduced_V_implies_unreduced`, `reduced_T_implies_unreduced` in `CounterexampleModel.lean`), `(V1), (V2)` and `(T1), (T2)` algebraically imply all full unreduced 2nd-order and 4th-order two-horizon dispersion equations.

### Theorem 3 (Failure of the 4D Logarithmic Pairing and Exact 2+1D Sharp Bound)
1. *(3D vs 4D Plateau Contrast; `plateau_integral_4d`, `plateau_integral_3d` in `HankelTransfer.lean`)* In $d = 4$, the radial tail $\lambda^{-2} d_c$ in $L^2(\mathbb{R}_+, \lambda\,d\lambda; \mathcal{K})$ paired with $\kappa = \lambda^2$ gives the bulk-dominated logarithmic integral
   $$\int_1^L \lambda^2 \cdot (\lambda^{-2})^2 \cdot \lambda\,d\lambda = \log L.$$
   In $d = 3$, the radial tail $\lambda^{-1} d_c$ in $L^2(\mathbb{R}_+, d\lambda; \mathcal{K})$ paired with $\kappa = \lambda^2$ gives the **linearly upper-edge dominated** integral
   $$\int_1^L \lambda^2 \cdot (\lambda^{-1})^2\,d\lambda = L - 1,$$
   where the upper-edge error at $\lambda \sim L$ has the same $O(L)$ scaling as the tail integral, destroying the 4D isolation of $\|d_l\|^2 = 0$ in `04-dispersion.tex` Proposition `D:critical-comparison`.
2. *(Exact Two-Scale Mellin Identities and Sharp Bound)* Testing `(V1)` at $(p_1, p_2) = (2, 2)$, $(s_1, s_2) = (0, 0)$ (where $M(2, 0) = \mathbf{1}$ and $M(1, 1) = 0$) and `(V2)` at $(2, 1; 2, 0)$ / `(l)` at $(1, 0; 2, 0)$ yields the exact unconditional identities
   $$\langle \widehat{M}_{j_z}(3i/2) \mid d_l \rangle = 0, \qquad \langle d_l \mid \widehat{M}_{s_z}(3i/2) \rangle = -\frac{\pi}{4}\langle d_l \mid M_1^+ \mid d_l \rangle.$$
   Since $\widehat{M}_{j_z} \in H^\infty(\mathbb{C}_+; \mathcal{K})$ satisfies $\|\widehat{M}_{j_z}(\omega)\| \le \|j_z\|$ and $\widehat{M}_{j_z}(i/2) = -d_l$, the scalar function $g(\omega) := \langle \widehat{M}_{j_z}(\omega), -d_l / \|d_l\| \rangle \in H^\infty(\mathbb{C}_+)$ vanishes at $\omega = 3i/2$ and obeys $|g(\omega)| \le \|j_z\|$. Factoring out the Blaschke zero $\frac{\omega - 3i/2}{\omega + 3i/2}$ (`schwarz_pick_half_bound` in `HankelTransfer.lean`) gives
   $$\|d_l\| = |g(i/2)| \le \left|\frac{\frac{i}{2} - \frac{3i}{2}}{\frac{i}{2} + \frac{3i}{2}}\right|\|j_z\| = \frac{1}{2}\|j_z\|,$$
   which is strictly weaker than $d_l = 0$.

---

## 3. Main Theorem: Complete 5-Channel Unitary Counterexample to Section 4 in 2+1D (Theorem 4)

The failure of the 4D plateau pairing is **not** a mere technical defect of the test function $g_L$: **the entire Section 4 two-horizon dispersion system across all five vacuum channels cannot force $d_l = 0$ in 2+1D.**

### Theorem 4 (Complete 5-Channel Unitary Section 4 Counterexample with $d_l \neq 0$)
*(Formalized in full in `lean/PC12940/CelestialMeasure.lean` and `lean/PC12940/CounterexampleModel.lean`, and independently verified in both exact rational Mellin space and direct 1D position-space integration in `verify_all.py`.)*

Fix parameters $(\alpha, c_l, c_J) = (100, 100, 200)$ (so $c_T = \alpha + \frac{3}{2} = \frac{203}{2}$). Let
$$\mathcal{H} = L^2(\mathbb{R}_+, d\lambda; \mathcal{K}), \qquad \mathcal{K} = L^2\!\left((-\tfrac{\pi}{2}, \tfrac{\pi}{2}),\, \rho_0(\theta)\,d\theta\right) \otimes \mathbb{C}^6, \qquad \rho_0(\theta) = \frac{2}{\pi}\cos^2\theta,$$
with multiplication operator $h = \kappa = \lambda^2$ and projection-valued commuting spectral measure $\mu(g)$ acting pointwise as multiplication by $g(\lambda \tan\theta)$, i.e. $\mu_1(dw) = \frac{2}{\pi}\frac{dw}{(1+w^2)^2}\mathbf{1}$.

Define the $6\times 6$ Hermitian trigonometric Gram matrix $H(\theta)$ for basis vectors $\{e_0, v_{s_z}(\theta), v_{s_{z1}}(\theta), v_l(\theta), v_{j_z}(\theta), v_{j_1}(\theta)\}$ (with $c_2 = \cos 2\theta$, $c_4 = \cos 4\theta$, $s_4 = \sin 4\theta$):
$$H(\theta) = \begin{pmatrix}
1 & 3 c_4 & 3i s_4 & 0 & -2 + 4 c_2 + 3 c_4 & 3i s_4 \\
3 c_4 & \frac{199}{2} + 2 c_2 - 6 c_4 & -3i s_4 & 2 & -1 - 2 c_2 - 9 c_4 & -3i s_4 \\
-3i s_4 & 3i s_4 & \frac{201}{2} + 2 c_2 & 0 & 6i s_4 & -1 + 2 c_2 \\
0 & 2 & 0 & 96 & 4 & 0 \\
-2 + 4 c_2 + 3 c_4 & -1 - 2 c_2 - 9 c_4 & -6i s_4 & 4 & 196 & 0 \\
-3i s_4 & 3i s_4 & -1 + 2 c_2 & 0 & 0 & 200
\end{pmatrix}.$$
Let $B(\omega) = \frac{\omega - i/2}{\omega + i/2}$ be the inner Blaschke factor in $H^\infty(\mathbb{C}_+)$, and define the five channel Mellin vectors in $H^\infty(\mathbb{C}_+; \mathcal{K})$:
$$\widehat{M}_l(\omega; \theta) = -2 e_0 + B(\omega)\, v_l(\theta), \qquad \widehat{M}_{j_z}(\omega; \theta) = 2 e_0 + B(\omega)\, v_{j_z}(\theta), \qquad \widehat{K}_{j_1}(\omega; \theta) = v_{j_1}(\theta),$$
$$\widehat{M}_{s_z}(\omega; \theta) = e_0 + B(\omega)\, v_{s_z}(\theta), \qquad \widehat{K}_{s_{z1}}(\omega; \theta) = v_{s_{z1}}(\theta).$$

Then **all** of the following hold simultaneously:
1. **Normalized positive projection-valued commuting measure (`CelestialMeasure.lean`):** $\rho_0(\theta) \ge 0$, $\int \mu_1 = 1$, $\int w\,\mu_1 = 0$, $\int w^2\,\mu_1 = 1$, commuting with $h = \kappa = \lambda^2$ and covariant under dilations $\lambda \mapsto e^s \lambda$.
2. **Strict Hilbert-space positivity (`Hmat_posDef`):** For every $\theta \in \mathbb{R}$, $H(\theta)$ is Hermitian and **strictly positive definite** ($x^* H(\theta) x > 0$ for all $x \neq 0$). Indeed, completing the square in $x_0$ yields
   $$x^* H(\theta) x = \Big|x_0 + \sum_{k=1}^5 H_{0k}(\theta) x_k\Big|^2 + y^* S(\theta) y,$$
   where the $5\times 5$ Schur complement $S_{jk}(\theta) = H_{jk}(\theta) - \overline{H_{0j}(\theta)} H_{0k}(\theta)$ is strictly diagonally dominant by elementary triangle inequalities ($|\cos|\le 1, |\sin|\le 1$):
   $$x^* H(\theta) x \ge |z_0|^2 + 17|x_1|^2 + 32|x_2|^2 + 90|x_3|^2 + 12|x_4|^2 + 140|x_5|^2 > 0.$$
   Hence the unique positive definite square root $U(\theta) = H(\theta)^{1/2}$ provides smooth explicit vectors $u_0(\theta), \dots, u_5(\theta) \in \mathbb{C}^6$ satisfying $\langle u_j(\theta), u_k(\theta)\rangle_{\mathbb{C}^6} = H_{jk}(\theta)$.
3. **Exact spatial parity invariance (`Hmat_parity`):** $H(-\theta)_{ij} = \sigma_i \sigma_j H(\theta)_{ij}$ with $\sigma = (+1, +1, -1, +1, +1, -1)$ (even on $\{e_0, v_{s_z}, v_l, v_{j_z}\}$, odd on $\{v_{s_{z1}}, v_{j_1}\}$).
4. **Exact two-point isometry and orthogonality on $\mathbb{R}$ (`exact_isometry_and_orthogonality_on_R`):** Since $|B(\omega)| = 1$ on $\mathbb{R}$ and $\int \rho_0 = 1$, $\int \cos(2\theta)\rho_0 = \frac{1}{2}$, $\int \cos(4\theta)\rho_0 = \int \sin(4\theta)\rho_0 = 0$, for **every** $\omega \in \mathbb{R}$ and all 25 channel pairs $(a, b)$,
   $$\langle \widehat{M}_a(\omega) \mid \widehat{M}_b(\omega) \rangle_{\mathcal{K}} = c_a\,\delta_{ab}, \qquad c_l = 100,\quad c_{j_z} = c_{j_1} = 200,\quad c_{s_z} = c_{s_{z1}} = \tfrac{203}{2}.$$
   In particular $\mathcal{U}$ is an exact isometry with $\ker\kappa = \{0\}$.
5. **Exact spectral comparisons & causality of local combinations (`local_cV_causal`, `local_cT_causal`):** Since $\frac{\frac{1}{2}-i\omega}{\frac{1}{2}+i\omega} B(\omega) = -1$, in position space $\mathcal{U}(c_V\,\mathcal{C} F)(\lambda) = -F(\lambda)(v_l + v_{j_z})$ and $\mathcal{U}(c_T\,\mathcal{C} F)(\lambda) = -F(\lambda)(\frac{1}{2}v_l + v_{s_z})$, so $\mathbf{1}_{(s,\infty)}(\kappa)\mathbf{1}_{[0,s]}(h_{-1/2}) = 0$ holds identically on $c_V, c_T$; $\mathbf{1}_{(s,\infty)}(\kappa)\mathbf{1}_{[0,s]}(h_{+1/2}) = 0$ on $j_1, s_{z1}$; and $\mathbf{1}_{(s,\infty)}(\kappa)\mathbf{1}_{[0,s]}(h_{3/2}) = 0$ on $l, j_z, s_z$ (hence $\|\kappa^t \psi\| \le \|h_\nu^t \psi\|$ for all $t > 0$).
6. **All five two-horizon dispersion equations satisfied identically (`dispersion_l`, `dispersion_V1`, `dispersion_V2`, `dispersion_T1`, `dispersion_T2`):** Using the exact Beta-function moments of $\rho_0(w)$ ($I_0(q) = \frac{1-q}{\cos(\pi q/2)}$, $I_{c2}(q) = \frac{1-q}{2} I_0(q)$, $I_{c4}(q) = \frac{1}{3}q(q-2) I_0(q)$, $I_{s4}(q) = -\frac{1}{3}\frac{q(q-2)(1-q)}{\sin(\pi q/2)}$), all 20 Mellin dispersion identities (equations `(l)`, `(V1)`, `(V2)`, `(T1)`, `(T2)` across all 4 parity sectors $(s_1, s_2) \in \{0, 1\}^2$) factor out a single common transcendental prefactor $\Gamma(t)\,\mathrm{trig}(\frac{\pi t}{2})/(\mathrm{trig}(\frac{\pi p_1}{2})\mathrm{trig}(\frac{\pi p_2}{2}))$ ($t = p_1 + p_2 - 2$) and reduce to exact rational identities over $\mathbb{Q}(p_1, p_2)$ that vanish identically! Consequently, the full unreduced spin-0, spin-1 (`D:two-horizon`), and spin-2 two-horizon dispersion equations hold identically on $(\mathbb{R}\setminus\{0\})^2 \times (0, \infty)$.
7. **Non-vanishing flux tail (`tail_dl_norm_sq`):** $d_l = \widehat{M}_l(i/2) = -2 e_0 \neq 0$, with $\|d_l\|_{\mathcal{K}}^2 = 4 > 0$, $d_{j_z} = -d_l$, $d_{s_z} = -\frac{1}{2} d_l$, so the order-$-\frac{1}{2}$ scalar spectral comparison $\mathbf{1}_{(s,\infty)}(\kappa)\mathbf{1}_{[0,s]}(h_{-1/2})|_l = 0$ **fails**.

---

## 4. Four Independent Downstream 2+1D Obstructions in Sections 2, 5, 6, and 7 (Theorems 5–8)

Even if an independent non-Section-4 proof of $d_l = 0$ were available in 2+1D, four further steps in the 4D manuscript break down in $d = 3$ (all formally certified in `lean/PC12940/DownstreamObstructions.lean`):

### Theorem 5 (Sections 2 & 5, `C:canonical-Pi` — Parity-Odd 2+1D Two-Point Obstruction)
Without assuming spatial parity ($y \mapsto -y$), unitary, local, Poincaré- and scale-invariant conserved currents $J_\mu$ ($\Delta = 2$) and traceless conserved stress tensors $t_{\mu\nu}$ ($\Delta = 3$) in 2+1D admit parity-odd separated-point Wightman two-point functions:
$$W^{\rm odd}_{\mu\nu}(p) = i\tilde{c}_J \epsilon_{\mu\nu\rho} p^\rho \theta(p^0)\theta(p^2) \quad (|\tilde{c}_J| \le c_J),$$
$$W^{\rm odd}_{\mu\nu,\rho\sigma}(p) = i\tilde{c}_T \theta(p^0)\theta(p^2)\big(\epsilon_{\mu\rho\alpha} p^\alpha \Pi_{\nu\sigma}(p) + \text{sym}\big) \quad (|\tilde{c}_T| \le c_T/2).$$
1. **Conservation, positivity, and causality:** $p^\mu W^{\rm odd}_{\mu\nu}(p) = 0$ (`W_odd_conserved`); at rest $p = (M, 0, 0)$ ($M > 0$) the spatial $2\times 2$ block $\begin{pmatrix} c_J M & i\tilde{c}_J M \\ -i\tilde{c}_J M & c_J M \end{pmatrix}$ is positive semidefinite iff $|\tilde{c}_J| \le c_J$ (`W_rest_spatial_posSemidef`); and the commutator $W^{\rm odd}_{\mu\nu}(p) - W^{\rm odd}_{\nu\mu}(-p) = i\tilde{c}_J \epsilon_{\mu\nu\rho} p^\rho \mathrm{sgn}(p^0)\theta(p^2)$ is a mass-superposition of Pauli–Jordan functions $\Delta_m(x)$, hence vanishes identically for all spacelike $x^2 < 0$.
2. **Non-conformality (`F_even_sct_covariant`, `F_odd_sct_violated`):** In Euclidean $\mathbb{R}^3$, under the finite special conformal transformation $y(x) = (x + |x|^2 a)/\Omega(x)$ at witness $x = (1,0,0), a = (0,1,0)$ ($\Omega = 2$, $y = (\frac{1}{2}, \frac{1}{2}, 0)$, $R \in SO(3)$ a $90^\circ$ rotation), the parity-even kernel $F_{\rm even}(x)_{ij} = (\delta_{ij} - 2x_i x_j/r^2)/r^4$ satisfies $F_{\rm even}(y) = \Omega^2 R F_{\rm even}(x)$ identically, whereas the parity-odd kernel $F_{\rm odd}(x)_{ij} = \epsilon_{ijk} x_k / r^5$ strictly violates covariance at entry $(2, 0)$: $F_{\rm odd}(y)_{20} = 2\sqrt{2} \neq 0 = (\Omega^2 R F_{\rm odd}(x))_{20}$.
3. **Failure of `C:canonical-Pi` (`canonical_K_boundary_obstruction`):** In the $(j_z, j_1)$ basis, $\langle j_z \mid j_1 \rangle = i\tilde{c}_J \neq 0$ couples the Neumann ($h_{-1/2}$) and Dirichlet ($h_{+1/2}$) realizations of canonical $K_n$, violating symmetry by the exact boundary term $-i\tilde{c}_J u(0) v'(0)$ (explicitly $1 \neq 0$ for $u(M) = (1-M^2)^2$, $v(M) = M(1-M)^2$ on $[0, 1]$). Thus Section 5 `C:canonical-Pi` requires $\tilde{c}_J = \tilde{c}_T = 0$ (e.g., via an explicit parity hypothesis or separate proof).

### Theorem 6 (Section 5, `C:low-energy` — Breakdown of Universal Low-Energy Bound)
In Lemma `C:low-energy` (`05-charges-cones.tex`, lines 529–587), bounding the low-energy norm of a compact polynomial vector $Z$ integrates $1/|\mathbf{p}|$ over the $(d-1)$-dimensional spatial ball $|\mathbf{p}| < \Lambda$:
$$\int_{|\mathbf{p}| < \Lambda} \frac{d^{d-1}\mathbf{p}}{|\mathbf{p}|} \propto \int_0^\Lambda r^{d-3}\,dr = \begin{cases} \frac{1}{2}\Lambda^2 & (d = 4), \\ \Lambda & (d = 3). \end{cases}$$
Taking square roots yields only $\|1_{P^0 < \Lambda} E_I Z\| \le C_Z \Lambda^{1/2} \langle Z, P^0 E_I Z\rangle^{1/2}$ in $d = 3$ (`low_energy_radial_3d`), so for a quadratic conformal Killing field scaling as $R$ with $\Lambda = N/R$, $R\cdot(N/R)^{1/2} = \sqrt{NR} \to \infty$ as $R \to \infty$ (`low_energy_3d_diverges`). Moreover, the $\Lambda^1$ bound itself is **false** in unitary local 2+1D CFTs containing scalar primaries with $\frac{1}{2} \le \Delta < 1$ (such as the free massless scalar $\Delta = \frac{1}{2}$ and the 3D Ising spin $\sigma$, $\Delta_\sigma \approx 0.518$), whose low-energy norm on $I_R = [c/R, C/R]$ scales as $R^{-\Delta}$, giving $R\cdot R^{-\Delta} = R^{1-\Delta} \to \infty$ (`scalar_sublinear_rpow_grows`).

### Theorem 7 (Section 6, `E:accessible-scalar` — Continuous-Spin Little Group & Failure of Huygens' Principle)
In $d = 4$, lines 401–423 of `06-extraction.tex` exclude the massless continuous-spin ($\rho = \sqrt{-W_\mu W^\mu} > 0$) sector of the auxiliary scalar $S_e$ using Huygens' principle ($X_- \subset X_+'$) so that the future-cone space $X_+$ is standard and its modular group rescales $\rho$. In $d = 3$:
1. The stabilizer of the null momentum $p = (1, 1, 0)$ in $\mathfrak{so}(1, 2)$ is still nontrivial, generated by the parabolic null rotation $W = J - K_2 \neq 0$ (`W_in_so12`, `W_ne_zero`, `W_stabilizes_null_momentum`), and the longitudinal boost $K_1$ rescales $W$ via $[K_1, W] = W$ (`K1_comm_W`), so 1D continuous-spin massless representations ($\rho \in \mathbb{R}\setminus\{0\}$) persist.
2. However, Huygens' principle fails in odd spacetime dimension $d = 3$: the massless Pauli–Jordan propagator $\Delta_0(x) = -\frac{i}{2\pi}\frac{\mathrm{sgn}(x^0)\theta(x^2)}{\sqrt{x^2}}$ is supported throughout the interior of the timelike cone $x^2 > 0$, so $X_- \not\subset X_+'$ and the modular-rescaling proof of `E:accessible-scalar` fails verbatim.

### Theorem 8 (Section 7, `P:interpolation` & `P:short-covariance` — Universal $q = 4$ Determinant Syzygy)
Lemma `P:interpolation` (`07-short-products.tex`, lines 124–163) asserts that for $q \le 4$ and generic independent polarizations $e_1, \dots, e_q$, finite evaluations at small future null $b$ linearly separate the $2^q$ rational functions
$$f_I(b) := \prod_{j \in I} g_j(b), \qquad g_j(b) := \frac{4 b\cdot e_j}{1 + 2 b\cdot(x_j - o)} \qquad (I \subset \{1, \dots, q\}).$$
In $d = 3$ at $q = 4$, this lemma is **unconditionally false — not only in the $\varepsilon \downarrow 0$ homogeneous null-cone limit (where $\dim\mathcal{H}_2(\text{null cone}) = 5 < 6 = \binom{4}{2}$, rank $\le 14/16$), but on all of $\mathbb{R}^3$ for every choice of $e_j$ and $y_j = x_j - o$** (`null_interpolation_q4_3d_syzygy`, `syzCoeff_empty`, `syzCoeff_univ_ne_zero_simplex`):

Define $u_j = (0, 4 e_{j,0}, -4 e_{j,1}, -4 e_{j,2}) \in \mathbb{R}^4$ and $v_j = (1, 2 y_{j,0}, -2 y_{j,1}, -2 y_{j,2}) \in \mathbb{R}^4$ ($j = 1, \dots, 4$). For every $b \in \mathbb{R}^3$ with $1 + 2 b\cdot y_j \neq 0$, the nonzero vector $\tilde b = (1, b_0, b_1, b_2) \in \mathbb{R}^4$ satisfies $(u_j - g_j(b) v_j)\cdot\tilde b = 0$ for all $j = 1, \dots, 4$, hence
$$0 \equiv \det\big(u_j - g_j(b) v_j\big)_{j=1}^4 = \sum_{I \subset \{1,2,3,4\}} c_I \prod_{j \in I} g_j(b),$$
where $c_I = (-1)^{|I|} \det(w_1^{(I)}, \dots, w_4^{(I)})$ ($w_j^{(I)} = v_j$ for $j \in I$, $u_j$ for $j \notin I$). Because the first column of $(u_1, u_2, u_3, u_4)$ is zero, $c_\emptyset = 0$; meanwhile $c_{\{1,2,3,4\}} = 8\det\begin{pmatrix} 1 & y_1 \\ \vdots & \vdots \\ 1 & y_4 \end{pmatrix} \neq 0$ whenever $x_1, x_2, x_3, x_4$ are not coplanar (explicitly $c_{\{1,2,3,4\}} = 8$ on the standard simplex). Consequently, the 16 functions $f_I(b)$ have rank at most $15/16$ on $\mathbb{R}^3$ (and at most $14/16$ in the homogeneous null-cone limit), and four polarizations cannot be completed to a basis of $\mathbb{R}^3$ in `P:short-covariance`.

---

## 5. Summary Table: Section-by-Section Status of the 4D Proof in 2+1D

| 4D Paper Section / Result | Status in 2+1D ($d = 3$) | Reason / Exact Theorem |
|---|---|---|
| Sec. 2: Timelike spectrum, vacuum decomposition, $h_{-1/2}, h_{+1/2}, h_{3/2}$ | **Survives** (with parity caveat) | $\Delta_V - \frac{1}{2} = \frac{3}{2} > 1$, $\Delta_T - \frac{1}{2} = \frac{5}{2} > 2$; 5 channels $\{l, j_z, j_1, s_z, s_{z1}\}$ |
| Sec. 2 & Sec. 5 `C:canonical-Pi`: Conserved 2-pt uniqueness & $K_n$ symmetry | **Fails without parity** | **Theorem 5:** causal positive non-conformal $W^{\rm odd}_{\mu\nu}, W^{\rm odd}_{\mu\nu,\rho\sigma}$ break $K_n$ symmetry |
| Sec. 3: Bounded null-cut Ward identity & commuting measure $\mu$ | **Survives** | Normal-face error improves $O(\delta) \to O(\delta^{3/2})$; $\kappa = \mu(z^2) \le h$ |
| Sec. 4 `D:exact-tail`, `D:two-horizon`: Exact tail & 2-horizon dispersion | **Survives** | **Theorems 1–2:** exact $\lambda^{-1} d_c$ tail, order-halving `(l), (V1), (V2), (T1), (T2)` |
| Sec. 4 `D:critical-comparison`: Proof of $d_l = 0$ | **FAILS UNCONDITIONALLY** | **Theorems 3–4:** linear $L-1$ pairing; **exact 5-channel unitary counterexample with $d_l \neq 0$** |
| Sec. 5 `C:cap-norms`, `C:plane-amplitude`, zero-capacity, `C:Q-zero`, `C:time-mobius` | **Survives** | Cap norms scale-invariant; $S^1$ cap gain $S^{-1/4+\varepsilon/2}$; moving null-plane capacity $1/H \to 0$ |
| Sec. 5 `C:low-energy`: Universal low-energy bound $\Lambda^1$ | **Fails verbatim** | **Theorem 6:** degrades to $\Lambda^{1/2}$ ($R\sqrt{N/R} \to \infty$); false for $\frac{1}{2} \le \Delta < 1$ (free scalar, 3D Ising $\sigma$) |
| Sec. 6 `E:accessible-scalar`: Massless continuous-spin exclusion | **Fails verbatim** | **Theorem 7:** continuous-spin little group $\mathbb{R}$ persists while Huygens' principle fails in $d = 3$ |
| Sec. 7 `P:interpolation`, `P:short-covariance` ($q = 4$) | **Fails unconditionally** | **Theorem 8:** exact universal $4\times 4$ determinant syzygy on all of $\mathbb{R}^3$ (rank $\le 15/16$) |
| Sec. 7 `P:radial-low-energy` & Sec. 8 Ambient reconstruction | **Survives** | $SO(3)$ unitarity excludes $q=1, h=1$; Thomas operator $X^A\mathscr{D}_A(w)=w(1+2w)\neq 0$; Poisson formula |

---

## 6. Verification & Reproducibility

1. **Lean 4 Formalization (`lean/`):**
   - Toolchain: `leanprover/lean4:v4.24.0` + Mathlib `v4.24.0`.
   - Build & axiom audit:
     ```bash
     cd lean && lake build PC12940
     ```
   - Zero `sorry`; `#print axioms PC12940.pc12940_main_theorem` reports only `propext`, `Classical.choice`, `Quot.sound`.
2. **Independent Python Verification (`verify_all.py`, zero external dependencies):**
   ```bash
   python3 verify_all.py
   ```
   Independently verifies: (i) 2+1D Hankel transfer; (ii) 3D celestial measure moments; (iii) strict positivity, parity invariance, exact isometry/orthogonality on $\mathbb{R}$, exact $\mathbb{Q}(p_1, p_2)$ vanishing of all 20 Mellin dispersion identities, and independent direct 1D position-space integration of `(l)`, `(V1)+(V2)`, `(T1)+(T2)` for the 5-channel counterexample; and (iv) finite SCT violation of $F_{\rm odd}$ and exact $\mathbb{Q}$ verification of the $q=4$ determinant syzygy.

---

## 7. Sources Consulted

1. OpenAI preprint (26 Sep 2026), *Scale and conformal symmetry in four-dimensional operational quantum field theory*, <https://github.com/openai/math/tree/main/preprints/Scale-and-conformal-symmetry-in-four-dimensional-operational-quantum-field-theory-September-26-2026>.
2. Yu Nakayama (22 Dec 2026), *Lecture Notes on OpenAI paper "Scale and conformal symmetry in four-dimensional operational quantum field theory"*, `arXiv:2611.39283v2`, <https://arxiv.org/abs/2611.39283v2>.
3. Yu Nakayama & Astra (2026), *Scale-to-Conformal 4D Extension and Lean 4 Formalization*, <https://github.com/yunakayama776/scale-to-conformal>.
4. OpenRSI Physics Commons Problem PC-12940, <https://openrsi.foundation/openrsi-physics/#commons/p/PC-12940>.
