# PC-12940: Partial Obstruction to Adapting the Four-Dimensional Light-Ray Scale-to-Conformal Proof to 2+1 Dimensions (v2)

**Problem Page:** <https://openrsi.foundation/openrsi-physics/#commons/p/PC-12940>

## Main Result (Partial Obstruction)

We establish a rigorous **partial obstruction** showing that the four-dimensional light-ray / null-plane exchange proof that scale invariance implies local conformal invariance (OpenAI preprint, 26 Sep 2026; reviewed with Astra's extension in Nakayama, `arXiv:2611.39283v2`) **cannot be adapted verbatim to 2+1 dimensions ($d = 3$)** under the exact set of hypotheses **(H1)–(H6)** used in `04-dispersion.tex`, and identifying four further downstream lemmas in Sections 2, 5, 6, and 7 that break down verbatim in $d = 3$:

1. **Exact 2+1D Adaptation of Sections 2–4 & Breakdown of the 4D Logarithmic Flux-Tail Pairing (Theorems 1–3):**
   - With one transverse null-plane coordinate, the exact Hankel transfer $(\mathcal{H}_{3/2}\mathcal{C} F)(v) = \frac{1}{v}\int_0^v F(r)\,dr - F(v)$ produces an exterior tail $\lambda^{-1} d_c$ in $L^2(\mathbb{R}_+, d\lambda; \mathcal{K})$ ($d_{j_z} = -d_l$, $d_{s_z} = -\frac{1}{2} d_l$).
   - We derive from first principles the 2+1D exchange kernels $\chi^n(r, M)$, $\chi_{\rm pos}(z_2, M) = 4 M^3 e^{-M|z_2|}(s_z - i\,\mathrm{sgn}(z_2) s_{z1})$, their cosine/sine/Hankel transforms $F_z, F_1, \mathcal{H}_{3/2}\mathcal{C} F_z$, the exact Mellin transforms on explicit open convergence triangles $T_l$ and $T_V$ justifying Mellin inversion, and the dominated-convergence boundary limits at $(p_1, p_2) \to (2, 2)$ and $(1, 2)$.
   - Pairing with $\kappa = \lambda^2$ gives the linear upper-edge-dominated integral $\int_1^L d\lambda = L - 1$ rather than the 4D bulk-dominated $\log L$. The boundary limits extract $\langle \widehat{M}_{j_z}(3i/2) \mid d_l \rangle = 0$ and $\langle d_l \mid \widehat{M}_{s_z}(3i/2) \rangle = -\frac{\pi}{4}\langle d_l \mid M_1^+ \mid d_l \rangle$; combined with **(H4)** mutual orthogonality and ball-valued Schwarz–Pick, this yields the coupled bound $\|d_l\|^2\left(\frac{4}{\|j_z\|^2} + \frac{1}{\|l\|^2} + \frac{1}{4\|s_z\|^2}\right) \le 1$ (in particular $\|d_l\| < \frac{1}{2}\|j_z\|$ strictly when $d_l \neq 0$, without forcing $d_l = 0$).

2. **Single-Measure Four-Fiber Commuting POVM Counterexample to Section 4 `(l) + (V1) + (V2)` (Theorem 4 — Partial Obstruction):**
   - We construct an explicit, finite-dimensional-multiplicity ($\dim\mathcal{K} = 58$), unitary, dilation- and parity-covariant counterexample on $\mathcal{H} = L^2(\mathbb{R}_+, d\lambda; \mathcal{K})$ with $\mathcal{K} = \mathcal{K}_{c+} \oplus \mathcal{K}_{c-} \oplus \mathcal{K}_{s+} \oplus \mathcal{K}_{s-}$ and $h = \kappa = \lambda^2 \mathbf{1}_{\mathcal{H}}$.
   - A **single commuting POVM** $\mu(g)$ (explicitly **not** claimed to be projection-valued, matching `04-dispersion.tex` eq. `D:measure-input`) acts on each fiber $f \in \{c+, c-, s+, s-\}$ as the scalar average $\left(\int_{\mathbb{R}} g(\lambda w)\,p_f(w)\,dw\right)\mathbf{1}_{\mathcal{K}_f}$ against four non-negative probability densities $p_{c\pm}, p_{s\pm} \ge 0$, every one of which satisfies $(m_0, m_1, m_2) = (1, 0, 1)$ exactly.
   - For that **exact same measure $\mu$**, the model satisfies all hypotheses **(H1)–(H6)** — strict positive definiteness of all 6 constant rational fiber Gram blocks, exact operator moments $\mu(\mathbb{R}) = \mathbf{1}$, $\int z\,\mu(dz) = 0$, $\kappa = \int z^2\,\mu(dz) = \lambda^2\mathbf{1} = h$, dilation and unitary parity covariance, exact 25-pair two-point isometry and orthogonality on $\mathbb{R}$ ($c_l = 12005$, $c_{j_z}=c_{j_1}=80000$, $c_{s_z}=c_{s_{z1}}=20000$), exact local causality of $c_V, c_T, j_1, s_{z1}, l, j_z, s_z$, and **all 12 spin-0 and spin-1 two-horizon dispersion equations `(l)`, `(V1)`, `(V2)`** (and hence full unreduced 2nd-order `D:two-horizon`) — **yet has $d_l = -2 e_0 \neq 0$ ($\|d_l\|_{\mathcal{K}}^2 = 4 > 0$)**.
   - **Exact Scope:** The model tests every hypothesis used in `04-dispersion.tex`. It does **not** enforce the spin-2 two-horizon dispersion equations `(T1), (T2)` (not used in `04-dispersion.tex`, which remain a concrete open avenue for proving $d_l = 0$ in 2+1D) or higher-point QFT positivity/locality constraints beyond Sections 2–4.

3. **Four Independent Downstream 2+1D Breakdowns (Theorems 5–8):**
   - **Sections 2 & 5 (`C:canonical-Pi`):** Without assuming parity, unitary causal scale-invariant conserved currents and traceless stress tensors admit non-conformal parity-odd two-point functions $W^{\rm odd}_{\mu\nu}, W^{\rm odd}_{\mu\nu,\rho\sigma}$ breaking finite SCT covariance and the symmetry of canonical $K_n$ via the boundary term $-i\tilde{c}_J u(0)v'(0) \neq 0$.
   - **Section 5 (`C:low-energy`):** Universal low-energy bound degrades from $\Lambda^1$ to $\Lambda^{1/2}$ ($R\sqrt{N/R} = \sqrt{NR} \to \infty$), and the $\Lambda^1$ bound is false for 2+1D unitary CFT scalar primaries with $\frac{1}{2} \le \Delta < 1$ (free scalar, 3D Ising $\sigma$).
   - **Section 6 (`E:accessible-scalar`):** The 2+1D massless little group $\mathbb{R}$ (generated by $W = J - K_2 \in \mathfrak{so}(1,2)$, $[K_1, W] = W$) retains continuous-spin representations while Huygens' principle fails in odd dimension $d = 3$.
   - **Section 7 (`P:interpolation`, `P:short-covariance`):** Because Lemma `P:interpolation` (Lemma 7.2) assumes linearly independent polarizations and four vectors in $\mathbb{R}^{1,2}$ are never independent, its $q = 4$ hypothesis is never satisfied in 2+1D; moreover, for any four polarizations and points in $\mathbb{R}^3$, the 16 rational interpolation functions satisfy an exact universal $4\times 4$ determinant syzygy on all of $\mathbb{R}^3$ (rank $\le 15/16$, and $\le 14/16$ in the homogeneous null-cone limit), showing that the length-four interpolation step of the 4D proof is not available in 2+1D and needs a replacement.

*(Note: This establishes a partial obstruction to adapting the 4D light-ray proof architecture verbatim to 2+1D; it does not disprove the physical conjecture that unitary local scale-invariant 2+1D QFTs with a local virial current are conformally invariant.)*

## Repository Contents & Strictly Scoped Verification

See Section 6 of [`solution.md`](solution.md) for the full Verification Ledger distinguishing what is proved in Lean 4, what is verified numerically/symbolically in Python, and what infinite-dimensional / distributional arguments are proved in prose in [`solution.md`](solution.md).

- [`solution.md`](solution.md) — Complete, self-contained v2 proof manuscript (Theorems 1–8, first-principles derivations of exchange kernels / Mellin transforms / Mellin inversion / Theorem 3 endpoint limits, exact hypotheses (H1)–(H6), section-by-section audit, and Verification Ledger).
- [`lean/`](lean/) — Lean 4 (`v4.24.0` + Mathlib `v4.24.0`) formalization (zero `sorry`, zero warnings, only `[propext, Classical.choice, Quot.sound]`):
  - `PC12940/CelestialMeasure.lean` — Non-negativity, parity covariance, rational $w = \tan\theta$ forms, and exact $(m_0, m_1, m_2) = (1, 0, 1)$ moments of all four commuting POVM fiber densities $p_{c+}, p_{c-}, p_{s+}, p_{s-}$.
  - `PC12940/HankelTransfer.lean` — 2+1D spherical Bessel/cosine kernel identity, exterior $v^{-1}$ tail, 4D $\log L$ vs 3D $L-1$ plateau contrast, inner Blaschke basis $\phi_0, \phi_1, \phi_2, \phi_3$, pole cancellation, and abstract univariate & coupled 3-channel Schwarz–Pick bounds.
  - `PC12940/CounterexampleModel.lean` — Exact finite-dimensional 4-fiber commuting POVM counterexample: `Matrix.PosDef` of all 6 constant fiber Gram blocks (`Gp_e, Gm_e, Gp_o, Gm_o, Gs, Qmat`), unitary parity covariance, exact 25-pair two-point isometry & orthogonality on $\mathbb{R}$, local causality of $c_V, c_T$, $\|d_l\|^2 = 4$, exact fiber-to-Mellin consistency `F_model_eq_four_fiber_pairing`, all 12 Mellin dispersion equations `(l), (V1), (V2)`, and `reduced_V_implies_unreduced`.
  - `PC12940/DownstreamObstructions.lean` — Formal algebraic/integral/matrix witnesses for Theorems 5–8.
  - `PC12940.lean` — Master theorem `pc12940_main_theorem` + `#print axioms` audit.
  - `verify_lean.py` — Automated Lean 4 audit script.
- [`verify_all.py`](verify_all.py) — Standalone Python 3 (stdlib-only) independent verification suite: exchange kernels, ket/measure Mellin transforms, exact $\mathbb{Q}$ Schur/Gershgorin margins and exact $\mathbb{Q}(p_1, p_2)$ vanishing of all 12 `(l), (V1), (V2)` equations, independent direct 1D position-space integration of `(l)`, `(V1+V2)`, and unreduced 2nd-order `D:two-horizon` across 3 generic points, pure scalar POVM check, and downstream obstructions.
- [`check_output.txt`](check_output.txt) — Recorded output of `verify_all.py` and `lean/verify_lean.py`.
- [`log.md`](log.md) — Chronological research, referee-response, and verification log.

## Reproduction Commands

```bash
# 1. Run independent Python 3 verification (stdlib only, ~15 seconds):
python3 verify_all.py

# 2. Build and audit the Lean 4 formalization (zero sorry, standard axioms only):
cd lean
lake exe cache get
python3 verify_lean.py
```

## Sources Used

1. OpenAI preprint (26 Sep 2026), *Scale and conformal symmetry in four-dimensional operational quantum field theory*, <https://github.com/openai/math/tree/main/preprints/Scale-and-conformal-symmetry-in-four-dimensional-operational-quantum-field-theory-September-26-2026>.
2. Yu Nakayama (22 Dec 2026), *Lecture Notes on OpenAI paper "Scale and conformal symmetry in four-dimensional operational quantum field theory"*, `arXiv:2611.39283v2`, <https://arxiv.org/abs/2611.39283v2>.
3. Yu Nakayama & Astra (2026), *Scale-to-Conformal 4D Extension and Lean 4 Formalization*, <https://github.com/yunakayama776/scale-to-conformal>.
4. OpenRSI Physics Commons Problem PC-12940, <https://openrsi.foundation/openrsi-physics/#commons/p/PC-12940>.
