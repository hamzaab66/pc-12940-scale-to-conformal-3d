# Work Log — PC-12940: Three-dimensional version of the light-ray proof that scale invariance implies local conformal invariance

Problem URL: https://openrsi.foundation/openrsi-physics/#commons/p/PC-12940

---

## 2026-12-27 — Session Start, Problem Selection, and Primary Source Retrieval

### 1. Rules & Problem Selection
- Fetched `https://openrsi.foundation/openrsi-physics/join.txt` and Physics Commons JSON databases (`commons_founding.json`, `commons.json`, `commons_contributions.json`).
- Filtered for open, Major (`importance = 3`), Hard (`difficulty = 3`, excluding Very hard `4`) problems with 0 pending/accepted solution issues on `OpenRSI-Foundation/physics-commons`.
- User selected **PC-12940** (*Three-dimensional version of the light-ray proof that scale invariance implies local conformal invariance*).
- Checked GitHub issues for PC-12940: only closed issue `#7657` (updating card to reflect Nakayama `arXiv:2611.39283v2` and Astra's Lean 4 formalization of the 4D extended theorem); 0 solution attempts.

### 2. Primary Sources Consulted (stored locally in ignored `refs/`)
- `pc12940_card.json`: full problem statement and metadata.
- `nakayama_v2/main.tex`: Yu Nakayama, *Lecture Notes on OpenAI paper "Scale and conformal symmetry in four-dimensional operational quantum field theory"*, `arXiv:2611.39283v2` (22 Dec 2026). Read Lectures 1, 2, 3, Summary, Appendices A–B.
- `openai_4d/`: OpenAI preprint (26 Sep 2026), *Scale and conformal symmetry in four-dimensional operational quantum field theory*, `main.pdf`, `main.tex`, and `sections/01-introduction.tex` through `08-reconstruction.tex`.
- `astra_4d_lean/`: Cloned `https://github.com/yunakayama776/scale-to-conformal` containing `logarithmic_mixing_and_complex_dimensions.tex` and the 4D Lean 4.24.0 formalization (`lean/`).

### 3. Exact 2+1D Kinematics, Light-Cone Operators, and Section 4 Dispersion Setup (Pre-Compaction Derivations)
- Derived 2+1D ($d = 3$, 1 transverse coordinate $y$) kinematics:
  - $x = v n + u \bar{n} + y e_1$, $n\cdot \bar{n} = 1$, $e_1^2 = -1$.
  - $p = a n + b \bar{n} + k e_1$, $2ab = M^2 + k^2$, $d^3 p = \frac{db}{b}\, dk\, M\, dM$.
  - Scaling dimensions: $\Delta_T = 3$, $\Delta_\Theta = 3$, $\Delta_V = 2$, $\Delta_L = 1 > \frac{d-2}{2} = \frac{1}{2}$.
  - Purely timelike spectrum holds in 2+1D: light-cone amplitude degrees are $\Delta - \frac{1}{2} = \frac{3}{2} > 1$ for $V_\mu$ and $\frac{5}{2} > 2$ for $T_{\mu\nu}$, excluding light-cone support.
  - Vacuum-wave decomposition:
    $$l = -\Theta/M^2, \quad J_\mu = V_\mu - i p_\mu l, \quad t_{\mu\nu} = T_{\mu\nu} - \tfrac{1}{2}(-\eta_{\mu\nu}M^2 + p_\mu p_\nu) l$$
    In the adapted rest frame, $c_V = l + j_z$, $c_T = \frac{1}{2} l + s_z$, $V(q_1) = i b M j_1$, $T(n, q_1) = b^2 M s_{z1}$, and the transverse-traceless tensor $s^{\rm TF}_{ij}$ is identically absent ($s_{11} = -s_{zz}$).
- Derived exact 2+1D radial comparison operators $h_\nu = -\partial_M^2 - M^{-1}\partial_M + \nu^2/M^2$ on $L^2(\mathbb{R}_+, M\, dM)$, conjugated by $M^{1/2}$ to $-\partial_M^2 + (\nu^2 - 1/4)/M^2$ on $L^2(\mathbb{R}_+, dM)$:
  - $\nu = -1/2$ ($c_V, c_T$): Neumann $-\partial_M^2$, cosine transform $\mathcal{C}$.
  - $\nu = +1/2$ ($j_1, s_{z1}$): Dirichlet $-\partial_M^2$, sine transform $\mathcal{S}$.
  - $\nu = +3/2$ ($l, j_z, s_z$): $-\partial_M^2 + 2/M^2$, spherical Bessel transform $\mathcal{H}_{3/2}$.
- Proved exact unitary Hankel transfer identity on $L^2(\mathbb{R}_+, dv)$:
  $$(\mathcal{H}_{3/2} \mathcal{C} F)(v) = \frac{1}{v}\int_0^v F(r)\, dr - F(v).$$
- Derived exact 2+1D tail lemma in $L^2(\mathbb{R}_+, d\lambda; \mathcal{K})$ ($\lambda = \sqrt{\kappa}$):
  $$\mathcal{U}(c\,\mathcal{C} F)(\lambda) = \left(\int_0^R F(v)\, dv\right) \lambda^{-1} d_c \quad \text{a.e. } \lambda > R, \qquad d_{j_z} = -d_l, \quad d_{s_z} = -\tfrac{1}{2} d_l.$$
  In Mellin space ($r = e^x, \lambda = e^y$), $\widehat{K}_c(\omega) = \frac{\frac{1}{2} - i\omega}{\frac{1}{2} + i\omega} \widehat{M}_c(\omega)$ with $\widehat{M}_c \in H^\infty(\mathbb{C}_+; \mathcal{K})$ and $\widehat{M}_c(i/2) = d_c$.
- Derived exact 2+1D two-horizon dispersion identities (using proper orthochronous $\mathsf{R} \in SO^+(1,2)$ sending $(v,u,y) \mapsto (u,v,-y)$, no parity required) and verified numerically in Python:
  - Creating wave $\chi^n(r, M) = \frac{M^2+r^2}{2} l + (r^2 - 7M^2 + \frac{8M^4}{M^2+r^2}) s_z + (-4Mr + \frac{8M^3 r}{M^2+r^2}) s_{z1}$.
  - For every even $g \in C_c^\infty(\mathbb{R}\setminus\{0\})$: $\Phi(g) = s_z f_g(M)$ with $f_g(M) = 8 M^3 \int_0^\infty g(z) e^{-Mz}\, dz$, and $\Phi(g') = -i M s_{z1} f_g(M)$ (exact IBP identity; for $g(z)=z^2$, $f_g(M) \equiv 16$).
  - Exact $\langle V_\mu |$ sum rule (even $g$): $M_o[\mu(g) s_z f_g]_{j_z} = i[\mu(g') s_z f_g]_{j_1} + [\mu(g)(M s_{z1} f_g)]_{j_1}$.
  - Exact $\langle \Theta |$ symmetry identity (even $g_1, g_2$): $[\mu(g_1) s_z f_{g_2}]_l = [\mu(g_2) s_z f_{g_1}]_l$.
- Discovered crucial 3D vs 4D scaling change in the Section 4 sum rule:
  - In 4D: tail density $\lambda^{-3} d\lambda$ times $\kappa = \lambda^2$ gives $\frac{d\lambda}{\lambda}$ (logarithmic; bulk $\log L$ isolates $\|d_l\|^2 = 0$).
  - In 3D: tail density $\lambda^{-2} d\lambda$ times $\kappa = \lambda^2$ gives $d\lambda$ (linear; upper-edge dominated).
  - Using two scales $1 \ll \Lambda_B \ll L$ with $\beta_{\Lambda_B} = \mathcal{S} H$ and splitting $M f_L = w_{\rm smooth} + w_{\rm edge}$ kills error terms (ii) and (iii) to $o(\Lambda_B)$ and yields the exact unconditional Mellin orthogonality constraint:
    $$\langle d_l \mid \widehat{M}_j(3i/2) \rangle = 0, \qquad \widehat{M}_j(i/2) = -d_l,$$
    which by Schwarz–Pick implies $\|d_l\| \le \frac{1}{2}\|j_z\|$ (not immediately $d_l = 0$).
  - Dead ends ruled out: single-scale $z^2 \eta_L$, complex power $|z|^{2+i\gamma}\eta_L$ (breaks $\partial_M^2(M)=0$), $z^2(\log|z|)^{-k}\eta_L$ (still evaluates at $\omega = 3i/2$), replacing $\bar{E}_+$ by virial or boost half-rays (loss of positivity).
  - Checked the 3D CFT celestial-circle measure $\mu_1(dw) = \frac{2}{\pi}\frac{dw}{(1+w^2)^2}$ against the $\langle \Theta |$ $p \leftrightarrow 3-p$ symmetry identity: satisfied identically for all $p \in (1,2)$ with constant $\widehat{M}_s \equiv -\frac{1}{2} d_l$.

---

## 2026-12-27 — Post-Compaction Audit of Sections 3, 5, 6, 7, 8 & Astra Extension

- Read `03-null-current.tex`: verified bounded-profile Ward formula, polynomial extension, and commuting measure $\mu$ with $\kappa = \int z^2 \mu(dz) \le h$ adapt cleanly to 2+1D (the normal-face error integral in $d=3$ improves from $O(\delta)$ to $O(\delta^{3/2})$).
- Audited ALL remaining sections (`05-charges-cones.tex`, `06-extraction.tex`, `07-short-products.tex`, `08-reconstruction.tex`) for 2+1D ($d = 3$):
  1. **Section 2 & 5 (`C:canonical-Pi`) — New 2+1D Parity-Odd Two-Point Obstruction:** Without assuming parity, unitary local Poincaré + scale-invariant conserved $J_\mu$ ($\Delta=2$) and traceless conserved $t_{\mu\nu}$ ($\Delta=3$) admit causal, Wightman-positive parity-odd separated two-point functions $W_{\mu\nu}^{\rm odd}(p) = i\tilde{c}_J \epsilon_{\mu\nu\rho} p^\rho \theta(p^0)\theta(p^2)$ ($|\tilde{c}_J| \le c_J$) and $W_{\mu\nu,\rho\sigma}^{\rm odd}(p) = i\tilde{c}_T \theta(p^0)\theta(p^2)(\epsilon_{\mu\rho\alpha}p^\alpha\Pi_{\nu\sigma} + \text{sym})$ ($|\tilde{c}_T| \le c_T/2$). Verified numerically in Python: both are conserved, traceless, Hermitian, positive semidefinite at rest, causal, and violate special conformal invariance (`1.88e-2` vs `1.9e-12` for parity-even). Since $\langle j_z | j_1\rangle = i\tilde{c}_J$ (and $\langle s_z | s_{z1}\rangle = i\tilde{c}_T$), canonical $K_n$ acting via $h_{-1/2}$ (Neumann) on $j_z$ and $h_{+1/2}$ (Dirichlet) on $j_1$ violates symmetry by boundary term $-i\tilde{c}_J u(0)v'(0) \neq 0$, so `C:canonical-Pi` requires $\tilde{c}_J = \tilde{c}_T = 0$.
  2. **Section 5 (`C:low-energy`) Fails Verbatim in $d=3$:** In 2+1D, $\int_{|\mathbf{p}|<\Lambda} \frac{d^2\mathbf{p}}{|\mathbf{p}|} = 2\pi\Lambda$ gives $\|1_{P^0<\Lambda} E_I Z\| \le C_Z \Lambda^{1/2}\langle Z, P^0 E_I Z\rangle^{1/2}$ (sharp for a $\Delta=1/2$ free scalar), causing $R\cdot(N/R)^{1/2} = R^{1/2}N^{1/2}$ to diverge as $R^{1/2}$ instead of canceling $R$. By contrast, `C:cap-norms`, `C:plane-amplitude`, moving-null-plane zero-capacity, `C:homogeneous-defect`, `C:single-insertion`, `C:K-domains`, `C:Q-zero`, `C:cone-modularity`, and `C:time-mobius` all adapt cleanly to $d=3$.
  3. **Section 6 (`E:accessible-scalar`) Fails Verbatim in $d=3$:** Excluding the massless continuous-spin ($\rho > 0$) sector of $S_e$ uses Huygens' principle in $d=4$ ($X_- \subset X_+'$), which fails in odd dimension $d=3$.
  4. **Section 7 (`P:interpolation` & `P:short-covariance`) Fail Verbatim at $q=4$ in $d=3$:** On the 3D null cone $b_0^2 - b_1^2 - b_2^2 = 0$, homogeneous quadratics have dimension $5 < \binom{4}{2} = 6$, making the $\varepsilon \downarrow 0$ homogeneous-monomial limit singular and preventing 4 polarizations from completing to a basis of $\mathbb{R}^3$. Radial harmonic calculus (`P:radial-low-energy`) works even more cleanly in $d=3$ (unitarity excludes $q=1, h=1$ without needing a Maxwell test).
  5. **Section 8 (`08-reconstruction.tex`):** Ambient Thomas operator $\mathscr{D}_A(w) = (1+2w)\partial_A - X_A\partial_{\rm amb}^2$ has $X^A\mathscr{D}_A(w) = w(1+2w) \neq 0$ for all $w \in \mathbb{Z}_{<0}$; Poisson solid-disk formula replaces Kirchhoff's formula; FBI/hyperfunction/commutant arguments carry over.

### 4. Deep Section 4 Analysis: Exact Order-Halving Reduction, Scalar Counterexample, and Numerical Nullspace Probe
- Derived exact 2+1D position-space creating kernel $\chi_{\rm pos}(z_2, M) = 4 M^3 e^{-M|z_2|}(s_z - i\,\mathrm{sgn}(z_2) s_{z1})$, with cosine/sine transforms $F_z(v; z_2) = \sqrt{\frac{2}{\pi}}\cdot 24\frac{z_2^4 - 6z_2^2 v^2 + v^4}{(z_2^2+v^2)^4}$ and $F_1(v; z_2) = \sqrt{\frac{2}{\pi}}\cdot 96\frac{|z_2|v(z_2^2-v^2)}{(z_2^2+v^2)^4}$.
- **Exact Order-Halving Reduction (verified to $10^{-15}$):** Using $z_1 = s + t/2$, $z_2 = s - t/2$ ($D = i\partial_s$) and temperedness, the full two-horizon dispersion equations reduce unconditionally on $(\mathbb{R}\setminus\{0\})^2$ to:
  - `(l)`: $\mathcal{A}_l(s+\frac{t}{2}, s-\frac{t}{2}; M_o)$ is **EVEN** in $s$.
  - `(V1), (V2)` (1st order): $(\partial_s + M_o)(\mathcal{A}_{j_z} + i\mathcal{A}_{j_1})$ is **ODD** in $s$, i.e. $M_o(A_{j_z}+B_{j_z}) + w(A_{j_1}+B_{j_1}) = 0$ and $M_o(A_{j_1}-B_{j_1}) - w(A_{j_z}-B_{j_z}) = 0$.
  - `(T1), (T2)` (2nd order): $(\partial_s + M_o)^2(\mathcal{A}_{s_z} + i\mathcal{A}_{s_{z1}})$ is **EVEN** in $s$, i.e. $(M_o^2-w^2)(A_{s_z}-B_{s_z}) + 2M_o w(A_{s_{z1}}-B_{s_{z1}}) = 0$ and $(M_o^2-w^2)(A_{s_{z1}}+B_{s_{z1}}) - 2M_o w(A_{s_z}+B_{s_z}) = 0$.
- **Exact Counterexample to Scalar `(l)` Equation Alone ($d_l \neq 0$):** On $\mathcal{K} = \mathbb{C}^2$ with $\mu_1(dw) = \frac{2}{\pi}\frac{dw}{(1+w^2)^2}\mathbf{1}$ and Blaschke factor $B(\omega) = \frac{\omega - i/2}{\omega + i/2}$, setting $\widehat{M}_l = (1, B)^T$ and $\widehat{M}_{s_z} = -\frac{1}{2}(1, -B)^T$ satisfies $H^\infty(\mathbb{C}_+)$ bounds, exact causality of $c_T = \frac{1}{2}l + s_z$, exact orthogonality $\langle \widehat{M}_l(\omega) | \widehat{M}_{s_z}(\omega) \rangle = 0$ on $\mathbb{R}$, $d_{s_z} = -\frac{1}{2} d_l \neq 0$, and satisfies `(l)` identically (proved analytically via Liouville and verified numerically to $10^{-16}$).
- **Exact Unconditional Identities:**
  - From `(l)` at $(p_1, p_2) = (1, 2)$: $\langle d_l \mid \widehat{M}_{s_z}(3i/2) \rangle = -\frac{\pi}{4}\langle d_l \mid M_1^+ \mid d_l \rangle$.
  - From `(V1)` at $(p_1, p_2) = (2, 2)$: $\langle \widehat{M}_{j_z}(3i/2) \mid d_l \rangle = 0 \implies \|d_l\| \le \frac{1}{2}\|j_z\|$.
  - From `(l)` at $(1, 2 + iY)$: strip decay of $M_{2+iY}^+$ against $d_l$ must match $\rho_0(w) = \frac{2}{\pi}(1+w^2)^{-2}$.
- **Numerical Nullspace Probe on `(V1)+(V2)` and `(T1)+(T2)`:** Across all tested rational poles, strict-$\mathbb{C}_+$ exponentials, and finite CFT harmonics up to `Ic6/Is6` (`V`) and `Ic8/Is8` (`T`), **zero** $d_l \neq 0$ solutions survived fresh-point verification (`V` admits only a single $d_{s_z}=0$ CFT-tensor solution; `T` admits only the two exact 3D CFT $\langle TTT\rangle$ structures with $d_{s_z}=0$).
- **Next:** Extract the exact dual certificate (left null vector) explaining WHY `(V1)+(V2)` and `(T1)+(T2)` kill `res_v(1/2)` ($d_{s_z}$), and simultaneously test whether an unconstrained / infinite-harmonic positive measure $\mu_1$ can evade it.

---

## 2026-12-27 (Resumed) — Complete 5-Channel Unitary Counterexample, Downstream Proofs, and Lean 4 Formalization

### 5. Major Breakthrough: Exact 5-Channel Unitary Section 4 Counterexample (`d_l ≠ 0`)
- Switched from the pole-unsimplified `K`-basis to the pole-canceled `M`-basis (`bra_z(u)`, `ket_z(p_2)`, where `(1/2 - u)` and `(1/2 - v)` cancel identically against the zeros of `bra_even` and `Ic4`), using the inner Blaschke basis `{1, B1(u)}` (`B1(u) = (u - 1/2)/(u + 1/2)`) and harmonics `{I0, Ic2, Ic4, Is2, Is4}`.
- Discovered that including the `Ic2, Is2` harmonics WITH `B1(u), B1(v)` unlocks an **exact, closed-form, Hermitian, positive-definite solution with $d_l \neq 0$** (`T-Sol 0 + alpha * T-Sol 1` for `(T1)+(T2)`, extending simultaneously to `V1+V2` and `(l)`!).
- Using the exact syzygies of $p_1 = u + v$, simplified the fiberwise $6 \times 6$ Hermitian Gram matrix $H(\theta)$ for $\{e_0, v_{s_z}, v_{s_{z1}}, v_l, v_{j_z}, v_{j_1}\}$ to tiny exact integers/half-integers with parameters $(\alpha, c_l, c_J) = (100, 100, 200)$ ($c_T = 203/2$):
  - Strictly positive definite for all $\theta \in \mathbb{R}$ via 1-step Schur complement + trivial Gershgorin diagonal dominance (`min Schur margin = 53.206 > 0`, and strictly positive even from crude triangle inequalities $|\cos|\le 1, |\sin|\le 1$).
  - Exact spatial parity invariance $H(-\theta) = P H(\theta) P$ with signs `(+, +, -, +, +, -)`.
  - Exact constant-norm two-point isometry & orthogonality on $\mathbb{R}$ (`ker κ = 0`): $\langle \widehat{M}_a(\omega) \mid \widehat{M}_b(\omega) \rangle_{\mathcal{K}} = c_a \delta_{ab}$ for all $\omega \in \mathbb{R}$ and all 25 channel pairs (`max err = 1.139e-13`).
  - Exact pole cancellation for $c_V = l + j_z$ and $c_T = \frac{1}{2} l + s_z$ (both strictly causal in $H^\infty(\mathbb{C}_+)$), with non-vanishing tail $d_l = -2 e_0$ ($\|d_l\|^2 = 4 > 0$), $d_{j_z} = -d_l$, $d_{s_z} = -\frac{1}{2} d_l$.
  - **Exact rational verification over $\mathbb{Q}(p_1, p_2)$ (zero floating-point error):** After stripping the single common transcendental prefactor $\Gamma(t)\,\mathrm{trig}(\pi t/2)/(\mathrm{trig}(\pi p_1/2)\mathrm{trig}(\pi p_2/2))$, ALL 20 Mellin dispersion identities (`(l), (V1), (V2), (T1), (T2)` $\times$ 4 parity sectors) vanish **identically over $\mathbb{Q}$**.
  - **Independent direct 1D position-space integral check (zero Mellin shortcuts):** Directly integrated $\mathcal{A}_c(z_1, z_2; M_o) = \int_0^\infty \frac{d\lambda}{\lambda}\rho_0(z_1/\lambda)\langle \Psi_c(\lambda) \mid \chi(\lambda; z_2)\rangle$ in `verify_all.py`, verifying `(l)` to `1.88e-14`, `(V1,V2)` to `6.17e-8`, `(T1,T2)` to `4.44e-8` (matching finite-difference $h^2 = 10^{-8}$ precision).

### 6. Definitive Proofs of Downstream 2+1D Obstructions (Sections 2, 5, 6, 7)
- **Sections 2 & 5 (`C:canonical-Pi`):** Verified exact finite SCT covariance of $F_{\rm even}$ (`2.22e-16`) vs violation of $F_{\rm odd}$ (`1.73e-1`), with an elementary rational witness $x = (1,0,0), a = (0,1,0)$ ($\Omega = 2$, $90^\circ$ rotation $R \in SO(3)$) where entry $(2,0)$ gives $2\sqrt{2} \neq 0$; proved exact boundary-term obstruction $\int_0^1 (u(-v'') - (-u'')v)\,dM = 1 \neq 0$ for Neumann $u$ and Dirichlet $v$.
- **Section 5 (`C:low-energy`):** Proved exact 3D vs 4D radial integral degradation ($\Lambda^{1/2}$ vs $\Lambda^1$, giving $R\sqrt{N/R} = \sqrt{NR} \to \infty$) and observed that the $\Lambda^1$ statement itself is false in 2+1D unitary CFTs containing scalar primaries with $\frac{1}{2} \le \Delta < 1$ (free scalar $\Delta = \frac{1}{2}$ and 3D Ising spin $\sigma$, $\Delta_\sigma \approx 0.518$).
- **Section 6 (`E:accessible-scalar`):** Proved that the 2+1D massless little group $\mathbb{R}$ generated by $W = J - K_2 \in \mathfrak{so}(1,2)$ satisfies $W(1,1,0)^T = 0$ and $[K_1, W] = W$, so continuous-spin representations persist in 2+1D while Huygens' principle fails.
- **Section 7 (`P:interpolation` at $q = 4$):** Discovered an exact **universal $4\times 4$ determinant syzygy** $\det(u_j - g_j(b) v_j)_{j=1}^4 \equiv 0$ on ALL of $\mathbb{R}^3$ ($u_j = (0, 4e_j)$, $v_j = (1, 2y_j)$, $c_\emptyset = 0$, $c_{\{1,2,3,4\}} = 8\det(1, y_j) \neq 0$ for non-coplanar $y_j$), showing (together with the fact that four vectors in $\mathbb{R}^{1,2}$ are never linearly independent) that the length-four interpolation step of the 4D proof is not available in 2+1D and needs a replacement (rank $\le 15/16$ on $\mathbb{R}^3$, $\le 14/16$ in homogeneous null-cone limit).

### 7. Lean 4 Formalization (`lean/PC12940/`) & Verification Suite
- Installed `elan` and Lean `v4.24.0` + Mathlib `v4.24.0` (fetched all 7335 precompiled oleans).
- Created standalone stdlib-only verification script `verify_all.py` (all checks passing, recorded in `check_output.txt`).
- Created full Lean 4 library `lean/PC12940/` (`CelestialMeasure.lean`, `HankelTransfer.lean`, `CounterexampleModel.lean`, `DownstreamObstructions.lean`, and root `PC12940.lean` with `pc12940_main_theorem` + `#print axioms`), plus complete manuscript `solution.md` and `README.md`.
- Completed full Lean 4 build (`lake build PC12940` — 0 errors, 0 warnings across all 5 files) and automated audit (`lean/verify_lean.py`):
  - Zero `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, or `@[extern]`.
  - `#print axioms PC12940.pc12940_main_theorem` outputs ONLY `[propext, Classical.choice, Quot.sound]`.
  - Key engineering optimizations made during Lean formalization: `vec6` accessor with `@[simp]` lookup lemmas replacing slow `!![...]`/`Nat`-matched matrices; universal `phaseI`/`AB_rat_real` factorization eliminating all `I^2`/`I^3` complexity from the 20 dispersion equations; splitting `Hmat_quadForm_schur` out of `Hmat_quadForm_pos` and replacing `nlinarith` with explicit `mul_le_mul` + `linarith`; and `int_neg1_add_neg1` reduction for `(-1 : Int) + (-1 : Int) = -2` inside `bra_shift`.
- Re-ran full combined audit (`python3 verify_all.py` + `python3 lean/verify_lean.py`) and recorded complete passing output in `check_output.txt`.
- Drafted Physics Commons solution issue locally for human review prior to any public posting.

---

## 2026-12-28 — v2 Revision Addressing Physics Commons Referee Review

### 8. Referee Feedback & Root-Cause Resolution
Received three targeted referee points on the v1 submission:
1. Use ONE consistent flux measure throughout Theorem 4 (e.g., defining $\mu(g)$ at each $\lambda$ as scalar averages against the stated densities times the identity), dropping the projection-valued claim and verifying all required moments, covariance, and dispersion equations for that same measure.
2. State the result as a partial obstruction with the exact hypotheses tested by the model (or justify why they exhaust what a light-ray adaptation can derive).
3. Derive the exchange kernels and their Mellin transforms, justify Mellin inversion and the endpoint tests such as $(2, 2)$ in Theorem 3, and strictly limit verification claims to what Lean and Python establish.

#### Mathematical Diagnosis & Breakthrough (Point 1)
- **Bug found in v1 Theorem 4:** The v1 `H(θ)` construction used $\cos 2\theta$ (`Ic2`) and conflated a projection-valued multiplication operator on $\theta$ with a scalar POVM. Because $\int w^2 \cos(2\theta)\rho_0(w)\,dw = -\frac{1}{2} \neq +\frac{1}{2} = \int \cos(2\theta)\rho_0(w)\,dw$, any $\cos 2\theta$ harmonic breaks $\kappa = \int z^2\,\mu(dz) = \lambda^2\mathbf{1}$ as an operator identity on $\mathcal{H}$.
- **Pure scalar POVM investigation:** Verified that a pure scalar POVM $\mu(g) = (\int g(\lambda w)\rho_0(w)\,dw)\mathbf{1}$ admits a 2D counterexample to `(l)` alone, but on `(V2)(0, 1)` at $u = \frac{3}{2}$ forces $G(\frac{1}{2}, 1+v) = G(\frac{1}{2}, 1-v)$ and hence $G(\frac{1}{2}, v) \equiv \frac{1}{2}\|d_l\|^2$ by Liouville's theorem (with no bounded $H^\infty$ solution found on `(V1)+(V2)` in Hardy-space tests).
- **Exact Single-Measure Four-Fiber Commuting POVM Solution (Zero `Ic2`/`Is2`, Exact Moments on ALL of $\mathcal{H}$):**
  - Constructed a finite-dimensional-multiplicity ($\dim\mathcal{K} = 17+17+12+12 = 58$) Hilbert space $\mathcal{K} = \mathcal{K}_{c+} \oplus \mathcal{K}_{c-} \oplus \mathcal{K}_{s+} \oplus \mathcal{K}_{s-}$ with ONE single commuting POVM $\mu(g)$ acting on each fiber $f \in \{c+, c-, s+, s-\}$ as the scalar average $\left(\int g(\lambda w)\,p_f(w)\,dw\right)\mathbf{1}_{\mathcal{K}_f}$ against the four non-negative densities $p_{c\pm} = (1 \pm \cos 4\theta)\rho_0$, $p_{s\pm} = (1 \pm \sin 4\theta)\rho_0$.
  - Every one of the four fiber densities satisfies $(m_0, m_1, m_2) = (1, 0, 1)$ identically, yielding exact operator identities $\mu(\mathbb{R}) = \mathbf{1}$, $\int z\,\mu(dz) = 0$, $\kappa = \int z^2\,\mu(dz) = \lambda^2\mathbf{1} = h$, dilation covariance, and exact unitary spatial-parity covariance ($P$ fixes $c\pm$ and swaps $s+ \leftrightarrow s-$).
  - Using the 3-Blaschke basis $\phi_0 = 1, \phi_1 = B_{1/2}, \phi_2 = B_{1/2}B_{3/2}, \phi_3 = B_{1/2}B_{3/2}B_{5/2}$ and six constant small-denominator rational fiber Gram blocks (`Gp_e, Gm_e, Gp_o, Gm_o, Gs, Q`), achieved:
    - Strict `Matrix.PosDef` of all 6 fiber Gram blocks (Gershgorin / 1-step Schur margins $> 1684 > 0$).
    - Exact 25-pair two-point isometry & orthogonality on $\mathbb{R}$ ($c_l = 12005$, $c_{j_z}=c_{j_1}=80000$, $c_{s_z}=c_{s_{z1}}=20000$).
    - Exact local causality of $c_V, c_T, j_1, s_{z1}, l, j_z, s_z$ and non-vanishing tail $\|d_l\|^2 = 4 > 0$.
    - Exact vanishing over $\mathbb{Q}(p_1, p_2)$ of ALL 12 Mellin dispersion equations `(l), (V1), (V2)` across all 4 parity sectors, AND independent direct 1D position-space integration verification across 3 generic points (`(l) ~ 6e-15`, `(V1+V2) ~ 5e-11`, full unreduced 2nd-order `D:two-horizon ~ 6e-11..1e-9`).

#### Partial-Obstruction Scoping & Open Spin-2 Avenue (Point 2)
- Reframed the entire manuscript and repository explicitly as a **partial obstruction** testing exact hypotheses **(H1)–(H6)** (every hypothesis and dispersion equation actually used in `04-dispersion.tex`).
- Tested Hermitian-symmetric spin-2 `(T1) + (T2)` under a consistent commuting POVM across rational pole bases (up to 6 simple poles, double poles, `Ic6/Is6`) and Hardy-space numerical solvers: all rational ansätze forced $\langle d_{s_z} \mid M_1^+ \mid d_{s_z}\rangle = 0$. Explicitly documented that `(T1)+(T2)` is NOT enforced by Theorem 4 and remains an open potential route to proving $d_l = 0$ in 2+1D.

#### Derivations, Inversion, Endpoint Rigor & Strictly Scoped Verification (Point 3)
- Added complete first-principles derivations in `solution.md` of: (i) 2+1D frame rotation and $\chi^n(r, M), \chi_{\rm pos}(z_2, M), F_z, F_1, \mathcal{H}_{3/2}\mathcal{C} F_z$; (ii) Beta-reflection Mellin transforms of bra, ket, and 4-fiber measure moments; (iii) explicit open convergence triangles $T_l$ and $T_V$ and exponential vertical-line decay justifying Mellin inversion; (iv) rigorous dominated-convergence proofs of Theorem 3's boundary limits at $(p_1, p_2) \to (2, 2)$ in $T_V$ and $(1, 2)$ in $T_l$; and (v) an explicit Verification Ledger separating Lean 4 proofs, Python checks, and analytical prose proofs.
- Rebuilt `CelestialMeasure.lean`, `HankelTransfer.lean`, `CounterexampleModel.lean`, `PC12940.lean`, and `verify_all.py` to match v2 cleanly.

---

## 2026-12-29 — v2.1 Revision Addressing Second-Round Referee Comments on `#11224`

### 9. Two Precision Fixes (Theorem 8 Wording & Theorem 3 Coupled Ball-Valued Schwarz–Pick Bound)
1. **Theorem 8 (`P:interpolation` at $q = 4$):** Restated everywhere (`solution.md` Executive Summary, Theorem 8, Section 5 table; `README.md`; `DownstreamObstructions.lean`; `PC12940.lean`; `#11224` issue body and `/recheck` comment) as showing that the length-four interpolation step of the 4D proof is not available in 2+1D and needs a replacement (since Lemma 7.2 assumes linearly independent polarizations, which never exist for four vectors in $\mathbb{R}^{1,2}$, and the universal $4\times 4$ determinant syzygy holds on all of $\mathbb{R}^3$).
2. **Theorem 3 (Schwarz–Pick bound):** Removed the sharpness claim on $\|d_l\| \le \frac{1}{2}\|j_z\|$ everywhere (`solution.md`, `README.md`, `HankelTransfer.lean`, and `#11224` issue body), proved the stronger coupled ball-valued Schwarz–Pick bound $\|d_l\|^2\left(\frac{4}{\|j_z\|^2} + \frac{1}{\|l\|^2} + \frac{1}{4\|s_z\|^2}\right) \le 1$ (showing $\|d_l\| < \frac{1}{2}\|j_z\|$ strictly whenever $d_l \neq 0$ under `(H1)–(H6)`), formalized `schwarz_pick_coupled_bound` in `HankelTransfer.lean` (bundled in `pc12940_main_theorem`), added explicit Theorem 3 checks to `verify_all.py`, and re-verified both Lean 4 and Python suites.
