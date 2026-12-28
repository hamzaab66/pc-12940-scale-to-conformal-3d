import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PC12940.CelestialMeasure
import PC12940.HankelTransfer

/-!
# Complete 5-Channel Unitary 2+1D Section 4 Counterexample (`d_l ≠ 0`)

We construct the explicit, closed-form, unitary, parity-even, exact-isometry (`ker κ = 0`),
positive-measure 2+1D Section 4 spectral-dispersion model on
`K = L²((-π/2, π/2), ρ₀(θ) dθ) ⊗ ℂ⁶` with `ρ₀(θ) = (2/π) cos²(θ)`, `μ₁(dw) = (2/π)(1+w²)⁻² dw`,
and single inner Blaschke factor `B(ω) = (ω - i/2)/(ω + i/2)`:

  `M_l(ω; θ)   = -2 e₀ + B(ω) v_l(θ)`
  `M_jz(ω; θ)  = +2 e₀ + B(ω) v_jz(θ)`
  `K_j1(ω; θ)  =         v_j1(θ)`
  `M_sz(ω; θ)  = +1 e₀ + B(ω) v_sz(θ)`
  `K_sz1(ω; θ) =         v_sz1(θ)`

with `(α, c_l, c_J) = (100, 100, 200)` (`c_T = α + 3/2 = 203/2`).

We formally prove (zero `sorry`, standard axioms only):
1. `Hmat_isHermitian`: The 6×6 fiberwise Gram matrix `H(θ)` is Hermitian for all `θ ∈ ℝ`.
2. `Hmat_parity`: Exact invariance under spatial parity `θ ↦ -θ` with signs `(+, +, -, +, +, -)`.
3. `Hmat_posDef`: `H(θ)` is **strictly positive definite** for every `θ ∈ ℝ` (via exact 1-step
   Schur complement + Gershgorin diagonal dominance).
4. `exact_isometry_and_orthogonality_on_R`: For EVERY `ω ∈ ℝ` and all 25 pairs `(a, b)` of
   channels `{l, jz, j1, sz, sz1}`,
   `∫_{-π/2}^{π/2} ρ₀(θ) ⟨M_a(ω; θ), M_b(ω; θ)⟩ dθ = c_a δ_{ab}`,
   with `c_l = 100`, `c_jz = c_j1 = 200`, `c_sz = c_sz1 = 203/2`.
5. `local_cV_causal`, `local_cT_causal`, `tail_dl_norm_sq`: `d_l = -2 e₀ ≠ 0` (`‖d_l‖² = 4 > 0`),
   `d_jz = -d_l`, `d_sz = -(1/2) d_l`, and the local combinations `c_V = l + j_z`,
   `c_T = (1/2) l + s_z` have exact pole cancellation at `ω = i/2`.
6. `dispersion_l`, `dispersion_V1`, `dispersion_V2`, `dispersion_T1`, `dispersion_T2`:
   ALL 20 two-horizon dispersion equations across all 4 parity sectors `(s₁, s₂) ∈ {0, 1}²`
   vanish identically, and imply the full unreduced 2nd-order spin-1 (`D:two-horizon`) and
   4th-order spin-2 dispersion identities.
-/

noncomputable section

open Real Complex Matrix BigOperators Finset intervalIntegral
open scoped ComplexOrder

namespace PC12940

/-! ### 0. Fast 6-Tuple Accessor with `@[simp]` Reduction -/

/-- Fast 6-element vector constructor with zero-cost `@[simp]` lookup lemmas. -/
def vec6 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : Fin 6 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5

@[simp] lemma vec6_0 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : vec6 a0 a1 a2 a3 a4 a5 0 = a0 := rfl
@[simp] lemma vec6_1 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : vec6 a0 a1 a2 a3 a4 a5 1 = a1 := rfl
@[simp] lemma vec6_2 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : vec6 a0 a1 a2 a3 a4 a5 2 = a2 := rfl
@[simp] lemma vec6_3 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : vec6 a0 a1 a2 a3 a4 a5 3 = a3 := rfl
@[simp] lemma vec6_4 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : vec6 a0 a1 a2 a3 a4 a5 4 = a4 := rfl
@[simp] lemma vec6_5 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : vec6 a0 a1 a2 a3 a4 a5 5 = a5 := rfl

/-! ### 1. Exact 6×6 Fiberwise Hermitian Gram Matrix `H(θ)` -/

/-- Parameterized 6×6 Gram matrix in terms of `(c2, c4, s4) = (cos 2θ, cos 4θ, sin 4θ)`. -/
def HmatOf (c2 c4 s4 : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  vec6
    (vec6 1                       (3 * c4)                         (3 * I * s4)               0    (-2 + 4 * c2 + 3 * c4)    (3 * I * s4))
    (vec6 (3 * c4)                ((199 / 2 : ℂ) + 2 * c2 - 6 * c4) (-3 * I * s4)             2    (-1 - 2 * c2 - 9 * c4)    (-3 * I * s4))
    (vec6 (-3 * I * s4)           (3 * I * s4)                     ((201 / 2 : ℂ) + 2 * c2)   0    (6 * I * s4)              (-1 + 2 * c2))
    (vec6 0                       2                                0                          96   4                         0)
    (vec6 (-2 + 4 * c2 + 3 * c4)  (-1 - 2 * c2 - 9 * c4)           (-6 * I * s4)              4    196                       0)
    (vec6 (-3 * I * s4)           (3 * I * s4)                     (-1 + 2 * c2)              0    0                         200)

/-- The 6×6 Hermitian fiberwise Gram matrix `H(θ)` for `{e₀, v_sz, v_sz1, v_l, v_jz, v_j1}`
    at `(α, c_l, c_J) = (100, 100, 200)`. -/
def Hmat (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  HmatOf ((Real.cos (2 * θ) : ℝ) : ℂ) ((Real.cos (4 * θ) : ℝ) : ℂ) ((Real.sin (4 * θ) : ℝ) : ℂ)

theorem Hmat_isHermitian (θ : ℝ) : (Hmat θ).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, star_def, Hmat, HmatOf]
  fin_cases i <;> fin_cases j <;>
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk,
      map_add, map_sub, map_mul, map_neg, map_div₀, map_one, map_zero, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal] <;> ring

/-- Spatial parity signs on the 6 fiber vectors: even on `{e₀, v_sz, v_l, v_jz}`,
    odd on `{v_sz1, v_j1}`. -/
def paritySign : Fin 6 → ℂ := vec6 1 1 (-1) 1 1 (-1)

/-- Exact invariance of `H(θ)` under spatial parity `θ ↦ -θ`. -/
theorem Hmat_parity (θ : ℝ) (i j : Fin 6) :
    Hmat (-θ) i j = paritySign i * paritySign j * Hmat θ i j := by
  have hc2 : Real.cos (2 * -θ) = Real.cos (2 * θ) := by
    rw [show 2 * -θ = -(2 * θ) by ring, Real.cos_neg]
  have hc4 : Real.cos (4 * -θ) = Real.cos (4 * θ) := by
    rw [show 4 * -θ = -(4 * θ) by ring, Real.cos_neg]
  have hs4 : Real.sin (4 * -θ) = -Real.sin (4 * θ) := by
    rw [show 4 * -θ = -(4 * θ) by ring, Real.sin_neg]
  simp only [Hmat, HmatOf, paritySign, hc2, hc4, hs4, Complex.ofReal_neg]
  fin_cases i <;> fin_cases j <;>
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk] <;> ring

/-! ### 2. Strict Positive Definiteness of `H(θ)` for ALL `θ ∈ ℝ` -/

private lemma offdiag_re_lower_bound {s a b : ℂ} {M : ℝ} (hs : ‖s‖ ≤ M) :
    -M * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ 2 * (starRingEnd ℂ a * s * b).re := by
  have h1 : -(starRingEnd ℂ a * s * b).re ≤ ‖starRingEnd ℂ a * s * b‖ := by
    have := Complex.abs_re_le_norm (starRingEnd ℂ a * s * b)
    linarith [neg_le_abs (starRingEnd ℂ a * s * b).re]
  have h2 : ‖starRingEnd ℂ a * s * b‖ = ‖a‖ * ‖s‖ * ‖b‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
  have h3 : ‖a‖ * ‖s‖ * ‖b‖ ≤ M * (‖a‖ * ‖b‖) := by
    have hab : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
    nlinarith
  have h4 : 2 * (‖a‖ * ‖b‖) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hM : 0 ≤ M := le_trans (norm_nonneg s) hs
  nlinarith

private lemma conj_mul_self_re (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

private lemma real_mul_conj_mul_self_re (r : ℝ) (z : ℂ) :
    ((r : ℂ) * (starRingEnd ℂ z * z)).re = r * ‖z‖ ^ 2 := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, conj_mul_self_re]

private lemma norm_ofReal_cos_le_one (x : ℝ) : ‖((Real.cos x : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one x

private lemma norm_ofReal_sin_le_one (x : ℝ) : ‖((Real.sin x : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one x

private lemma Hmat_quadForm_schur (θ : ℝ) (x : Fin 6 → ℂ) :
    let c2 : ℂ := ((Real.cos (2 * θ) : ℝ) : ℂ)
    let c4 : ℂ := ((Real.cos (4 * θ) : ℝ) : ℂ)
    let s4 : ℂ := ((Real.sin (4 * θ) : ℝ) : ℂ)
    let h01 : ℂ := 3 * c4
    let h02 : ℂ := 3 * I * s4
    let h04 : ℂ := -2 + 4 * c2 + 3 * c4
    let h05 : ℂ := 3 * I * s4
    let z0 : ℂ := x 0 + h01 * x 1 + h02 * x 2 + h04 * x 4 + h05 * x 5
    let s11 : ℝ := 199 / 2 + 2 * Real.cos (2 * θ) - 6 * Real.cos (4 * θ) - 9 * (Real.cos (4 * θ)) ^ 2
    let s22 : ℝ := 201 / 2 + 2 * Real.cos (2 * θ) - 9 * (Real.sin (4 * θ)) ^ 2
    let s33 : ℝ := 96
    let s44 : ℝ := 196 - (-2 + 4 * Real.cos (2 * θ) + 3 * Real.cos (4 * θ)) ^ 2
    let s55 : ℝ := 200 - 9 * (Real.sin (4 * θ)) ^ 2
    let s12 : ℂ := -3 * I * s4 - starRingEnd ℂ h01 * h02
    let s13 : ℂ := 2
    let s14 : ℂ := (-1 - 2 * c2 - 9 * c4) - starRingEnd ℂ h01 * h04
    let s15 : ℂ := -3 * I * s4 - starRingEnd ℂ h01 * h05
    let s24 : ℂ := 6 * I * s4 - starRingEnd ℂ h02 * h04
    let s25 : ℂ := (-1 + 2 * c2) - starRingEnd ℂ h02 * h05
    let s34 : ℂ := 4
    let s45 : ℂ := -starRingEnd ℂ h04 * h05
    (star x ⬝ᵥ (Hmat θ).mulVec x).re =
      ‖z0‖ ^ 2 +
      s11 * ‖x 1‖ ^ 2 + s22 * ‖x 2‖ ^ 2 + s33 * ‖x 3‖ ^ 2 + s44 * ‖x 4‖ ^ 2 + s55 * ‖x 5‖ ^ 2 +
      2 * (starRingEnd ℂ (x 1) * s12 * x 2).re +
      2 * (starRingEnd ℂ (x 1) * s13 * x 3).re +
      2 * (starRingEnd ℂ (x 1) * s14 * x 4).re +
      2 * (starRingEnd ℂ (x 1) * s15 * x 5).re +
      2 * (starRingEnd ℂ (x 2) * s24 * x 4).re +
      2 * (starRingEnd ℂ (x 2) * s25 * x 5).re +
      2 * (starRingEnd ℂ (x 3) * s34 * x 4).re +
      2 * (starRingEnd ℂ (x 4) * s45 * x 5).re := by
  intro c2 c4 s4 h01 h02 h04 h05 z0 s11 s22 s33 s44 s55 s12 s13 s14 s15 s24 s25 s34 s45
  have hschur_C :
      star x ⬝ᵥ (Hmat θ).mulVec x =
        starRingEnd ℂ z0 * z0 +
        (s11 : ℂ) * (starRingEnd ℂ (x 1) * x 1) +
        (s22 : ℂ) * (starRingEnd ℂ (x 2) * x 2) +
        (s33 : ℂ) * (starRingEnd ℂ (x 3) * x 3) +
        (s44 : ℂ) * (starRingEnd ℂ (x 4) * x 4) +
        (s55 : ℂ) * (starRingEnd ℂ (x 5) * x 5) +
        (starRingEnd ℂ (x 1) * s12 * x 2 + starRingEnd ℂ (starRingEnd ℂ (x 1) * s12 * x 2)) +
        (starRingEnd ℂ (x 1) * s13 * x 3 + starRingEnd ℂ (starRingEnd ℂ (x 1) * s13 * x 3)) +
        (starRingEnd ℂ (x 1) * s14 * x 4 + starRingEnd ℂ (starRingEnd ℂ (x 1) * s14 * x 4)) +
        (starRingEnd ℂ (x 1) * s15 * x 5 + starRingEnd ℂ (starRingEnd ℂ (x 1) * s15 * x 5)) +
        (starRingEnd ℂ (x 2) * s24 * x 4 + starRingEnd ℂ (starRingEnd ℂ (x 2) * s24 * x 4)) +
        (starRingEnd ℂ (x 2) * s25 * x 5 + starRingEnd ℂ (starRingEnd ℂ (x 2) * s25 * x 5)) +
        (starRingEnd ℂ (x 3) * s34 * x 4 + starRingEnd ℂ (starRingEnd ℂ (x 3) * s34 * x 4)) +
        (starRingEnd ℂ (x 4) * s45 * x 5 + starRingEnd ℂ (starRingEnd ℂ (x 4) * s45 * x 5)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, Pi.star_apply, star_def,
      Hmat, HmatOf, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      z0, h01, h02, h04, h05, c2, c4, s4,
      s11, s22, s33, s44, s55, s12, s13, s14, s15, s24, s25, s34, s45,
      map_add, map_sub, map_mul, map_neg, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination
      (9 * ((Real.sin (4 * θ) : ℝ) : ℂ) ^ 2 *
        (starRingEnd ℂ (x 2) * x 2 + starRingEnd ℂ (x 5) * x 5)) * I_sq
  rw [hschur_C]
  simp only [Complex.add_re, conj_mul_self_re, real_mul_conj_mul_self_re, Complex.conj_re]
  ring

/-- **Strict positive definiteness of `H(θ)` for every `θ ∈ ℝ`**:
    1-step Schur complement eliminating row/col `0` + Gershgorin diagonal dominance on the
    5×5 Schur block `S(θ)`. -/
theorem Hmat_quadForm_pos (θ : ℝ) (x : Fin 6 → ℂ) (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ (Hmat θ).mulVec x).re := by
  let c2 : ℂ := ((Real.cos (2 * θ) : ℝ) : ℂ)
  let c4 : ℂ := ((Real.cos (4 * θ) : ℝ) : ℂ)
  let s4 : ℂ := ((Real.sin (4 * θ) : ℝ) : ℂ)
  let h01 : ℂ := 3 * c4
  let h02 : ℂ := 3 * I * s4
  let h04 : ℂ := -2 + 4 * c2 + 3 * c4
  let h05 : ℂ := 3 * I * s4
  let z0 : ℂ := x 0 + h01 * x 1 + h02 * x 2 + h04 * x 4 + h05 * x 5
  let s11 : ℝ := 199 / 2 + 2 * Real.cos (2 * θ) - 6 * Real.cos (4 * θ) - 9 * (Real.cos (4 * θ)) ^ 2
  let s22 : ℝ := 201 / 2 + 2 * Real.cos (2 * θ) - 9 * (Real.sin (4 * θ)) ^ 2
  let s33 : ℝ := 96
  let s44 : ℝ := 196 - (-2 + 4 * Real.cos (2 * θ) + 3 * Real.cos (4 * θ)) ^ 2
  let s55 : ℝ := 200 - 9 * (Real.sin (4 * θ)) ^ 2
  let s12 : ℂ := -3 * I * s4 - starRingEnd ℂ h01 * h02
  let s13 : ℂ := 2
  let s14 : ℂ := (-1 - 2 * c2 - 9 * c4) - starRingEnd ℂ h01 * h04
  let s15 : ℂ := -3 * I * s4 - starRingEnd ℂ h01 * h05
  let s24 : ℂ := 6 * I * s4 - starRingEnd ℂ h02 * h04
  let s25 : ℂ := (-1 + 2 * c2) - starRingEnd ℂ h02 * h05
  let s34 : ℂ := 4
  let s45 : ℂ := -starRingEnd ℂ h04 * h05
  have hschur :
      (star x ⬝ᵥ (Hmat θ).mulVec x).re =
        ‖z0‖ ^ 2 +
        s11 * ‖x 1‖ ^ 2 + s22 * ‖x 2‖ ^ 2 + 96 * ‖x 3‖ ^ 2 + s44 * ‖x 4‖ ^ 2 + s55 * ‖x 5‖ ^ 2 +
        2 * (starRingEnd ℂ (x 1) * s12 * x 2).re +
        2 * (starRingEnd ℂ (x 1) * s13 * x 3).re +
        2 * (starRingEnd ℂ (x 1) * s14 * x 4).re +
        2 * (starRingEnd ℂ (x 1) * s15 * x 5).re +
        2 * (starRingEnd ℂ (x 2) * s24 * x 4).re +
        2 * (starRingEnd ℂ (x 2) * s25 * x 5).re +
        2 * (starRingEnd ℂ (x 3) * s34 * x 4).re +
        2 * (starRingEnd ℂ (x 4) * s45 * x 5).re :=
    Hmat_quadForm_schur θ x
  have hc2_le : |Real.cos (2 * θ)| ≤ 1 := Real.abs_cos_le_one (2 * θ)
  have hc4_le : |Real.cos (4 * θ)| ≤ 1 := Real.abs_cos_le_one (4 * θ)
  have hs4_le : |Real.sin (4 * θ)| ≤ 1 := Real.abs_sin_le_one (4 * θ)
  have hc2_n : ‖c2‖ ≤ 1 := norm_ofReal_cos_le_one (2 * θ)
  have hc4_n : ‖c4‖ ≤ 1 := norm_ofReal_cos_le_one (4 * θ)
  have hs4_n : ‖s4‖ ≤ 1 := norm_ofReal_sin_le_one (4 * θ)
  have hh01 : ‖h01‖ ≤ 3 := by
    change ‖(3 : ℂ) * c4‖ ≤ 3
    rw [norm_mul, Complex.norm_ofNat]; linarith
  have hh02 : ‖h02‖ ≤ 3 := by
    change ‖(3 : ℂ) * I * s4‖ ≤ 3
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]; linarith
  have hh05 : ‖h05‖ ≤ 3 := hh02
  have hh04 : ‖h04‖ ≤ 9 := by
    change ‖(-2 : ℂ) + 4 * c2 + 3 * c4‖ ≤ 9
    calc ‖(-2 : ℂ) + 4 * c2 + 3 * c4‖
        ≤ ‖(-2 : ℂ) + 4 * c2‖ + ‖(3 : ℂ) * c4‖ := norm_add_le _ _
      _ ≤ ‖(-2 : ℂ)‖ + ‖(4 : ℂ) * c2‖ + ‖(3 : ℂ) * c4‖ := by linarith [norm_add_le (-2 : ℂ) (4 * c2)]
      _ = 2 + 4 * ‖c2‖ + 3 * ‖c4‖ := by
          rw [norm_neg, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat]
      _ ≤ 9 := by linarith
  have hb12 : ‖s12‖ ≤ 12 := by
    calc ‖s12‖ ≤ ‖(-3 : ℂ) * I * s4‖ + ‖starRingEnd ℂ h01 * h02‖ := norm_sub_le _ _
      _ = 3 * ‖s4‖ + ‖h01‖ * ‖h02‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
            norm_mul, Complex.norm_conj]
      _ ≤ 12 := by
          have := mul_le_mul hh01 hh02 (norm_nonneg h02) (by norm_num)
          linarith
  have hb13 : ‖s13‖ ≤ 2 := by
    change ‖(2 : ℂ)‖ ≤ 2; rw [Complex.norm_ofNat]
  have hb14 : ‖s14‖ ≤ 39 := by
    have ht1 : ‖(-1 : ℂ) - 2 * c2 - 9 * c4‖ ≤ 12 := by
      calc ‖(-1 : ℂ) - 2 * c2 - 9 * c4‖
          ≤ ‖(-1 : ℂ) - 2 * c2‖ + ‖(9 : ℂ) * c4‖ := norm_sub_le _ _
        _ ≤ ‖(-1 : ℂ)‖ + ‖(2 : ℂ) * c2‖ + ‖(9 : ℂ) * c4‖ := by linarith [norm_sub_le (-1 : ℂ) (2 * c2)]
        _ = 1 + 2 * ‖c2‖ + 9 * ‖c4‖ := by
            rw [norm_neg, norm_one, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat]
        _ ≤ 12 := by linarith
    calc ‖s14‖ ≤ ‖(-1 : ℂ) - 2 * c2 - 9 * c4‖ + ‖starRingEnd ℂ h01 * h04‖ := norm_sub_le _ _
      _ = ‖(-1 : ℂ) - 2 * c2 - 9 * c4‖ + ‖h01‖ * ‖h04‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 39 := by
          have := mul_le_mul hh01 hh04 (norm_nonneg h04) (by norm_num)
          linarith
  have hb15 : ‖s15‖ ≤ 12 := by
    calc ‖s15‖ ≤ ‖(-3 : ℂ) * I * s4‖ + ‖starRingEnd ℂ h01 * h05‖ := norm_sub_le _ _
      _ = 3 * ‖s4‖ + ‖h01‖ * ‖h05‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
            norm_mul, Complex.norm_conj]
      _ ≤ 12 := by
          have := mul_le_mul hh01 hh05 (norm_nonneg h05) (by norm_num)
          linarith
  have hb24 : ‖s24‖ ≤ 33 := by
    calc ‖s24‖ ≤ ‖(6 : ℂ) * I * s4‖ + ‖starRingEnd ℂ h02 * h04‖ := norm_sub_le _ _
      _ = 6 * ‖s4‖ + ‖h02‖ * ‖h04‖ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            norm_mul, Complex.norm_conj]
      _ ≤ 33 := by
          have := mul_le_mul hh02 hh04 (norm_nonneg h04) (by norm_num)
          linarith
  have hb25 : ‖s25‖ ≤ 12 := by
    have ht1 : ‖(-1 : ℂ) + 2 * c2‖ ≤ 3 := by
      calc ‖(-1 : ℂ) + 2 * c2‖ ≤ ‖(-1 : ℂ)‖ + ‖(2 : ℂ) * c2‖ := norm_add_le _ _
        _ = 1 + 2 * ‖c2‖ := by rw [norm_neg, norm_one, norm_mul, Complex.norm_ofNat]
        _ ≤ 3 := by linarith
    calc ‖s25‖ ≤ ‖(-1 : ℂ) + 2 * c2‖ + ‖starRingEnd ℂ h02 * h05‖ := norm_sub_le _ _
      _ = ‖(-1 : ℂ) + 2 * c2‖ + ‖h02‖ * ‖h05‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 12 := by
          have := mul_le_mul hh02 hh05 (norm_nonneg h05) (by norm_num)
          linarith
  have hb34 : ‖s34‖ ≤ 4 := by
    change ‖(4 : ℂ)‖ ≤ 4; rw [Complex.norm_ofNat]
  have hb45 : ‖s45‖ ≤ 27 := by
    show ‖-starRingEnd ℂ h04 * h05‖ ≤ 27
    rw [norm_mul, norm_neg, Complex.norm_conj]
    have := mul_le_mul hh04 hh05 (norm_nonneg h05) (by norm_num)
    linarith
  have hd11 : 82 ≤ s11 := by
    dsimp only [s11]
    have hsq : (Real.cos (4 * θ)) ^ 2 ≤ 1 := by
      rw [← sq_abs, sq]
      have := mul_le_mul hc4_le hc4_le (abs_nonneg _) (by norm_num)
      linarith
    linarith [abs_le.mp hc2_le, abs_le.mp hc4_le]
  have hd22 : 89 ≤ s22 := by
    dsimp only [s22]
    have hsq : (Real.sin (4 * θ)) ^ 2 ≤ 1 := by
      rw [← sq_abs, sq]
      have := mul_le_mul hs4_le hs4_le (abs_nonneg _) (by norm_num)
      linarith
    linarith [abs_le.mp hc2_le]
  have hd44 : 115 ≤ s44 := by
    dsimp only [s44]
    have ha : |(-2 : ℝ) + 4 * Real.cos (2 * θ) + 3 * Real.cos (4 * θ)| ≤ 9 := by
      rw [abs_le]; constructor <;> linarith [abs_le.mp hc2_le, abs_le.mp hc4_le]
    have hsq : (-2 + 4 * Real.cos (2 * θ) + 3 * Real.cos (4 * θ)) ^ 2 ≤ 81 := by
      rw [← sq_abs, sq]
      have := mul_le_mul ha ha (abs_nonneg _) (by norm_num)
      linarith
    linarith
  have hd55 : 191 ≤ s55 := by
    dsimp only [s55]
    have hsq : (Real.sin (4 * θ)) ^ 2 ≤ 1 := by
      rw [← sq_abs, sq]
      have := mul_le_mul hs4_le hs4_le (abs_nonneg _) (by norm_num)
      linarith
    linarith
  have ho12 := offdiag_re_lower_bound (a := x 1) (b := x 2) hb12
  have ho13 := offdiag_re_lower_bound (a := x 1) (b := x 3) hb13
  have ho14 := offdiag_re_lower_bound (a := x 1) (b := x 4) hb14
  have ho15 := offdiag_re_lower_bound (a := x 1) (b := x 5) hb15
  have ho24 := offdiag_re_lower_bound (a := x 2) (b := x 4) hb24
  have ho25 := offdiag_re_lower_bound (a := x 2) (b := x 5) hb25
  have ho34 := offdiag_re_lower_bound (a := x 3) (b := x 4) hb34
  have ho45 := offdiag_re_lower_bound (a := x 4) (b := x 5) hb45
  have hm1 := mul_le_mul_of_nonneg_right hd11 (sq_nonneg ‖x 1‖)
  have hm2 := mul_le_mul_of_nonneg_right hd22 (sq_nonneg ‖x 2‖)
  have hm4 := mul_le_mul_of_nonneg_right hd44 (sq_nonneg ‖x 4‖)
  have hm5 := mul_le_mul_of_nonneg_right hd55 (sq_nonneg ‖x 5‖)
  have hlower :
      ‖z0‖ ^ 2 + 17 * ‖x 1‖ ^ 2 + 32 * ‖x 2‖ ^ 2 + 90 * ‖x 3‖ ^ 2 + 12 * ‖x 4‖ ^ 2 + 140 * ‖x 5‖ ^ 2 ≤
        (star x ⬝ᵥ (Hmat θ).mulVec x).re := by
    rw [hschur]
    linarith [hm1, hm2, hm4, hm5, ho12, ho13, ho14, ho15, ho24, ho25, ho34, ho45]
  by_cases htail : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0
  · rcases htail with ⟨h1, h2, h3, h4, h5⟩
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i <;> assumption
    have hz0 : z0 = x 0 := by simp [z0, h1, h2, h4, h5]
    have hpos : 0 < ‖z0‖ ^ 2 := by
      rw [hz0]
      exact sq_pos_of_pos (norm_pos_iff.mpr hx0)
    linarith [hlower, hpos, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖, sq_nonneg ‖x 3‖, sq_nonneg ‖x 4‖, sq_nonneg ‖x 5‖]
  · push_neg at htail
    have hsum_pos :
        0 < 17 * ‖x 1‖ ^ 2 + 32 * ‖x 2‖ ^ 2 + 90 * ‖x 3‖ ^ 2 + 12 * ‖x 4‖ ^ 2 + 140 * ‖x 5‖ ^ 2 := by
      by_cases h1 : x 1 ≠ 0
      · have := sq_pos_of_pos (norm_pos_iff.mpr h1)
        linarith [sq_nonneg ‖x 2‖, sq_nonneg ‖x 3‖, sq_nonneg ‖x 4‖, sq_nonneg ‖x 5‖]
      · push_neg at h1
        by_cases h2 : x 2 ≠ 0
        · have := sq_pos_of_pos (norm_pos_iff.mpr h2)
          linarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 3‖, sq_nonneg ‖x 4‖, sq_nonneg ‖x 5‖]
        · push_neg at h2
          by_cases h3 : x 3 ≠ 0
          · have := sq_pos_of_pos (norm_pos_iff.mpr h3)
            linarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖, sq_nonneg ‖x 4‖, sq_nonneg ‖x 5‖]
          · push_neg at h3
            by_cases h4 : x 4 ≠ 0
            · have := sq_pos_of_pos (norm_pos_iff.mpr h4)
              linarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖, sq_nonneg ‖x 3‖, sq_nonneg ‖x 5‖]
            · push_neg at h4
              have h5 : x 5 ≠ 0 := htail h1 h2 h3 h4
              have := sq_pos_of_pos (norm_pos_iff.mpr h5)
              linarith [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖, sq_nonneg ‖x 3‖, sq_nonneg ‖x 4‖]
    linarith [hlower, hsum_pos, sq_nonneg ‖z0‖]

/-- Full Mathlib `Matrix.PosDef` certification of `H(θ)` for all `θ ∈ ℝ`. -/
theorem Hmat_posDef (θ : ℝ) : (Hmat θ).PosDef := by
  refine ⟨Hmat_isHermitian θ, fun x hx => ?_⟩
  have hre := Hmat_quadForm_pos θ x hx
  have him : (star x ⬝ᵥ (Hmat θ).mulVec x).im = 0 := by
    have hh := (Hmat_isHermitian θ).eq
    have hconj : starRingEnd ℂ (star x ⬝ᵥ (Hmat θ).mulVec x) = star x ⬝ᵥ (Hmat θ).mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_def, map_sum, map_mul,
        Complex.conj_conj, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hij : starRingEnd ℂ (Hmat θ j i) = Hmat θ i j := by
        have := congr_fun (congr_fun hh i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [hij]; ring
    have := congr_arg Complex.im hconj
    simp at this
    linarith
  rw [Complex.pos_iff]
  exact ⟨hre, him.symm⟩

/-! ### 3. The 5 Channel Mellin Vectors, Exact Causality, Tail Relations, and Isometry on `ℝ` -/

inductive Channel
  | l | jz | j1 | sz | sz1
  deriving DecidableEq

/-- Coefficient vector in the 6-element fiber basis `{e₀, v_sz, v_sz1, v_l, v_jz, v_j1}`. -/
def channelCoeff (a : Channel) (ω : ℂ) : Fin 6 → ℂ :=
  match a with
  | .l   => vec6 (-2) 0 0 (blaschke ω) 0 0
  | .jz  => vec6 2 0 0 0 (blaschke ω) 0
  | .j1  => vec6 0 0 0 0 0 1
  | .sz  => vec6 1 (blaschke ω) 0 0 0 0
  | .sz1 => vec6 0 0 1 0 0 0

theorem tail_dl : channelCoeff .l ((1 / 2 : ℂ) * I) = fun i => if i = 0 then -2 else 0 := by
  ext i
  simp only [channelCoeff, blaschke_at_half_I]
  fin_cases i <;> simp

theorem tail_djz_eq_neg_dl :
    channelCoeff .jz ((1 / 2 : ℂ) * I) = -channelCoeff .l ((1 / 2 : ℂ) * I) := by
  ext i
  simp only [channelCoeff, blaschke_at_half_I, Pi.neg_apply]
  fin_cases i <;> simp

theorem tail_dsz_eq_neg_half_dl :
    channelCoeff .sz ((1 / 2 : ℂ) * I) = -(1 / 2 : ℂ) • channelCoeff .l ((1 / 2 : ℂ) * I) := by
  ext i
  simp only [channelCoeff, blaschke_at_half_I, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp

theorem tail_dl_norm_sq (θ : ℝ) :
    star (channelCoeff .l ((1 / 2 : ℂ) * I)) ⬝ᵥ
      (Hmat θ).mulVec (channelCoeff .l ((1 / 2 : ℂ) * I)) = 4 := by
  rw [tail_dl]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, Pi.star_apply, star_def,
    Hmat, HmatOf, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, map_neg, map_zero, map_ofNat]
  ring

theorem local_cV_causal {ω : ℂ}
    (h1 : (1 / 2 : ℂ) + I * ω ≠ 0) (h2 : ω + (1 / 2 : ℂ) * I ≠ 0) :
    mellinTransfer ω • (channelCoeff .l ω + channelCoeff .jz ω) =
      fun i => if i = 3 ∨ i = 4 then -1 else 0 := by
  ext i
  have hm := mellinTransfer_mul_blaschke h1 h2
  fin_cases i <;> simp [channelCoeff, hm]

theorem local_cT_causal {ω : ℂ}
    (h1 : (1 / 2 : ℂ) + I * ω ≠ 0) (h2 : ω + (1 / 2 : ℂ) * I ≠ 0) :
    mellinTransfer ω • ((1 / 2 : ℂ) • channelCoeff .l ω + channelCoeff .sz ω) =
      fun i => if i = 1 then -1 else if i = 3 then -(1 / 2) else 0 := by
  ext i
  have hm := mellinTransfer_mul_blaschke h1 h2
  fin_cases i <;> simp [channelCoeff]
  · linear_combination hm
  · linear_combination (1 / 2 : ℂ) * hm

def channelFiberIP (a b : Channel) (ω : ℝ) (θ : ℝ) : ℂ :=
  star (channelCoeff a (ω : ℂ)) ⬝ᵥ (Hmat θ).mulVec (channelCoeff b (ω : ℂ))

def channelNormSq : Channel → ℂ
  | .l   => 100
  | .jz  => 200
  | .j1  => 200
  | .sz  => 203 / 2
  | .sz1 => 203 / 2

private lemma integral_complex_trig_rho0 (k0 k2 k4 l4 : ℂ) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      ((rho0 θ : ℝ) : ℂ) *
        (k0 + k2 * ((Real.cos (2 * θ) : ℝ) : ℂ) + k4 * ((Real.cos (4 * θ) : ℝ) : ℂ) +
          l4 * ((Real.sin (4 * θ) : ℝ) : ℂ)) =
      k0 + (1 / 2 : ℂ) * k2 := by
  have hi0 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ((rho0 θ : ℝ) : ℂ) = 1 := by
    rw [intervalIntegral.integral_ofReal, integral_rho0]; norm_num
  have hi2 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      ((rho0 θ * Real.cos (2 * θ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [intervalIntegral.integral_ofReal]
    have : (fun θ => rho0 θ * Real.cos (2 * θ)) = (fun θ => Real.cos (2 * θ) * rho0 θ) := by
      ext θ; ring
    rw [this, integral_cos2_rho0]; norm_num
  have hi4 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      ((rho0 θ * Real.cos (4 * θ) : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal]
    have : (fun θ => rho0 θ * Real.cos (4 * θ)) = (fun θ => Real.cos (4 * θ) * rho0 θ) := by
      ext θ; ring
    rw [this, integral_cos4_rho0]; norm_num
  have hs4 : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      ((rho0 θ * Real.sin (4 * θ) : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal]
    have : (fun θ => rho0 θ * Real.sin (4 * θ)) = (fun θ => Real.sin (4 * θ) * rho0 θ) := by
      ext θ; ring
    rw [this, integral_sin4_rho0]; norm_num
  have hrew : (fun θ : ℝ => ((rho0 θ : ℝ) : ℂ) *
      (k0 + k2 * ((Real.cos (2 * θ) : ℝ) : ℂ) + k4 * ((Real.cos (4 * θ) : ℝ) : ℂ) +
        l4 * ((Real.sin (4 * θ) : ℝ) : ℂ))) =
      fun θ => k0 * ((rho0 θ : ℝ) : ℂ) +
               k2 * ((rho0 θ * Real.cos (2 * θ) : ℝ) : ℂ) +
               k4 * ((rho0 θ * Real.cos (4 * θ) : ℝ) : ℂ) +
               l4 * ((rho0 θ * Real.sin (4 * θ) : ℝ) : ℂ) := by
    ext θ; push_cast; ring
  rw [hrew]
  have hc0 : Continuous (fun θ : ℝ => k0 * ((rho0 θ : ℝ) : ℂ)) := by unfold rho0; fun_prop
  have hc2 : Continuous (fun θ : ℝ => k2 * ((rho0 θ * Real.cos (2 * θ) : ℝ) : ℂ)) := by unfold rho0; fun_prop
  have hc4 : Continuous (fun θ : ℝ => k4 * ((rho0 θ * Real.cos (4 * θ) : ℝ) : ℂ)) := by unfold rho0; fun_prop
  have hs4c : Continuous (fun θ : ℝ => l4 * ((rho0 θ * Real.sin (4 * θ) : ℝ) : ℂ)) := by unfold rho0; fun_prop
  rw [intervalIntegral.integral_add (((hc0.add hc2).add hc4).intervalIntegrable _ _) (hs4c.intervalIntegrable _ _),
      intervalIntegral.integral_add ((hc0.add hc2).intervalIntegrable _ _) (hc4.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc0.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hi0, hi2, hi4, hs4]
  ring

private lemma eval_fiber_integral {a b : Channel} {ω : ℝ} {k0 k2 k4 l4 target : ℂ}
    (hpt : ∀ θ : ℝ, channelFiberIP a b ω θ =
      k0 + k2 * ((Real.cos (2 * θ) : ℝ) : ℂ) + k4 * ((Real.cos (4 * θ) : ℝ) : ℂ) +
        l4 * ((Real.sin (4 * θ) : ℝ) : ℂ))
    (ht : k0 + (1 / 2 : ℂ) * k2 = target) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ((rho0 θ : ℝ) : ℂ) * channelFiberIP a b ω θ = target := by
  have hfun : (fun θ : ℝ => ((rho0 θ : ℝ) : ℂ) * channelFiberIP a b ω θ) =
      fun θ => ((rho0 θ : ℝ) : ℂ) *
        (k0 + k2 * ((Real.cos (2 * θ) : ℝ) : ℂ) + k4 * ((Real.cos (4 * θ) : ℝ) : ℂ) +
          l4 * ((Real.sin (4 * θ) : ℝ) : ℂ)) := by
    ext θ; rw [hpt θ]
  rw [hfun, integral_complex_trig_rho0, ht]

/-- **Exact two-point isometry and orthogonality on `ℝ` (`ker κ = 0`)**:
    For EVERY real frequency `ω ∈ ℝ` and ALL 25 pairs `(a, b) ∈ Channel × Channel`,
    `∫_{-π/2}^{π/2} ρ₀(θ) ⟨M_a(ω; θ), M_b(ω; θ)⟩ dθ = c_a δ_{ab}` (constant in `ω`)! -/
theorem exact_isometry_and_orthogonality_on_R (a b : Channel) (ω : ℝ) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      ((rho0 θ : ℝ) : ℂ) * channelFiberIP a b ω θ =
      if a = b then channelNormSq a else 0 := by
  set B : ℂ := blaschke (ω : ℂ)
  set Bc : ℂ := starRingEnd ℂ B
  have hB : Bc * B = 1 := by
    have hn := blaschke_norm_on_real ω
    have hns : Complex.normSq B = 1 := by
      rw [← Complex.sq_norm, hn]; norm_num
    rw [mul_comm, Complex.mul_conj, hns]; simp
  cases a <;> cases b <;> simp only [channelNormSq, reduceCtorEq, ↓reduceIte]
  · -- (l, l) = 100
    refine eval_fiber_integral (k0 := 100) (k2 := 0) (k4 := 0) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_neg, map_zero, map_ofNat]
    linear_combination 96 * hB
  · -- (l, jz) = 0
    refine eval_fiber_integral (k0 := 4 * B) (k2 := -8 * B) (k4 := -6 * B) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_neg, map_zero, map_ofNat]
    linear_combination 4 * hB
  · -- (l, j1) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := -6 * I) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_neg, map_zero, map_ofNat]; ring
  · -- (l, sz) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := -6 * B) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_neg, map_zero, map_ofNat]
    linear_combination 2 * hB
  · -- (l, sz1) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := -6 * I) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_neg, map_zero, map_ofNat]; ring
  · -- (jz, l) = 0
    refine eval_fiber_integral (k0 := 4 * Bc) (k2 := -8 * Bc) (k4 := -6 * Bc) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_ofNat]
    linear_combination 4 * hB
  · -- (jz, jz) = 200
    refine eval_fiber_integral (k0 := 200 - 4 * (B + Bc)) (k2 := 8 * (B + Bc)) (k4 := 6 * (B + Bc)) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_ofNat]
    linear_combination 196 * hB
  · -- (jz, j1) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := 6 * I) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_ofNat]; ring
  · -- (jz, sz) = 0
    refine eval_fiber_integral (k0 := 1 - 2 * Bc) (k2 := -2 + 4 * Bc) (k4 := 6 * B + 3 * Bc - 9) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_ofNat]
    linear_combination (-1 - 2 * ((Real.cos (2 * θ) : ℝ) : ℂ) - 9 * ((Real.cos (4 * θ) : ℝ) : ℂ)) * hB
  · -- (jz, sz1) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := 6 * I * (1 - Bc)) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_ofNat]; ring
  · -- (j1, l) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := 6 * I) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (j1, jz) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := -6 * I) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (j1, j1) = 200
    refine eval_fiber_integral (k0 := 200) (k2 := 0) (k4 := 0) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (j1, sz) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := 3 * I * (B - 1)) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (j1, sz1) = 0
    refine eval_fiber_integral (k0 := -1) (k2 := 2) (k4 := 0) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (sz, l) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := -6 * Bc) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]
    linear_combination 2 * hB
  · -- (sz, jz) = 0
    refine eval_fiber_integral (k0 := 1 - 2 * B) (k2 := -2 + 4 * B) (k4 := 6 * Bc + 3 * B - 9) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]
    linear_combination (-1 - 2 * ((Real.cos (2 * θ) : ℝ) : ℂ) - 9 * ((Real.cos (4 * θ) : ℝ) : ℂ)) * hB
  · -- (sz, j1) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := 3 * I * (1 - Bc)) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (sz, sz) = 203/2
    refine eval_fiber_integral (k0 := 201 / 2) (k2 := 2) (k4 := 3 * (B + Bc) - 6) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]
    linear_combination ((199 / 2 : ℂ) + 2 * ((Real.cos (2 * θ) : ℝ) : ℂ) - 6 * ((Real.cos (4 * θ) : ℝ) : ℂ)) * hB
  · -- (sz, sz1) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := 3 * I * (1 - Bc)) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (sz1, l) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := 6 * I) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (sz1, jz) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := 6 * I * (B - 1)) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (sz1, j1) = 0
    refine eval_fiber_integral (k0 := -1) (k2 := 2) (k4 := 0) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (sz1, sz) = 0
    refine eval_fiber_integral (k0 := 0) (k2 := 0) (k4 := 0) (l4 := 3 * I * (B - 1)) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring
  · -- (sz1, sz1) = 203/2
    refine eval_fiber_integral (k0 := 201 / 2) (k2 := 2) (k4 := 0) (l4 := 0) (fun θ => ?_) (by ring)
    simp only [channelFiberIP, channelCoeff, Hmat, HmatOf, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Pi.star_apply, star_def, map_zero, map_one]; ring

/-! ### 4. Exact Algebraic Verification of ALL 20 Two-Horizon Dispersion Equations -/

def I0_num (q : ℂ) : ℂ := 1 - q
def Ic2_num (q : ℂ) : ℂ := (1 / 2 : ℂ) * (1 - q) ^ 2
def Ic4_num (q : ℂ) : ℂ := (1 / 3 : ℂ) * q * (q - 2) * (1 - q)
def Is4_num (q : ℂ) : ℂ := -(1 / 3 : ℂ) * q * (q - 2) * (1 - q)

def B1 (x : ℂ) : ℂ := (x - 1 / 2) / (x + 1 / 2)

/-- Purely `I`-free rational core of `F_model_num`. -/
def F_model_real (bc kc : Channel) (u v q : ℂ) (t1 : Fin 2) : ℂ :=
  let bu := B1 u
  let bv := B1 v
  match bc, kc, t1 with
  | .l,   .sz,  0 => -2 * I0_num q - 6 * bv * Ic4_num q + 2 * bu * bv * I0_num q
  | .l,   .sz1, 1 => -6 * Is4_num q
  | .jz,  .sz,  0 => 2 * I0_num q + 6 * bv * Ic4_num q +
                     bu * (-2 * I0_num q + 4 * Ic2_num q + 3 * Ic4_num q) +
                     bu * bv * (-I0_num q - 2 * Ic2_num q - 9 * Ic4_num q)
  | .jz,  .sz1, 1 => 6 * (1 - bu) * Is4_num q
  | .j1,  .sz,  1 => -3 * (1 - bv) * Is4_num q
  | .j1,  .sz1, 0 => -I0_num q + 2 * Ic2_num q
  | .sz,  .sz,  0 => I0_num q + 3 * (bu + bv) * Ic4_num q +
                     bu * bv * ((199 / 2 : ℂ) * I0_num q + 2 * Ic2_num q - 6 * Ic4_num q)
  | .sz,  .sz1, 1 => 3 * (1 - bu) * Is4_num q
  | .sz1, .sz,  1 => -3 * (1 - bv) * Is4_num q
  | .sz1, .sz1, 0 => (201 / 2 : ℂ) * I0_num q + 2 * Ic2_num q
  | _,    _,    _ => 0

def F_model_num (bc kc : Channel) (u v q : ℂ) (t1 : Fin 2) : ℂ :=
  (if t1 = 0 then 1 else I) * F_model_real bc kc u v q t1

def bra_shift (bc : Channel) (ds : Int) (t : ℂ) : ℂ :=
  match bc, ds with
  | .l,   0  => t / (1 - t)
  | .jz,  0  => t / (1 - t)
  | .sz,  0  => t / (1 - t)
  | .l,   -1 => 1 / (2 - t)
  | .jz,  -1 => 1 / (2 - t)
  | .sz,  -1 => 1 / (2 - t)
  | .l,   -2 => -(1 / (t - 1)) * (1 / (3 - t))
  | .jz,  -2 => -(1 / (t - 1)) * (1 / (3 - t))
  | .sz,  -2 => -(1 / (t - 1)) * (1 / (3 - t))
  | .j1,  0  => 1
  | .sz1, 0  => 1
  | .j1,  -1 => -(1 / (t - 1))
  | .sz1, -1 => -(1 / (t - 1))
  | .j1,  -2 => -(1 / (t - 1)) * (1 / (t - 2))
  | .sz1, -2 => -(1 / (t - 1)) * (1 / (t - 2))
  | _,    _  => 0

def trigSign (s : Fin 2) (dq : Int) : ℂ :=
  match s, dq with
  | _, 0  => 1
  | 0, -1 => 1
  | 1, -1 => -1
  | _, -2 => -1
  | _, _  => 0

/-- Purely `I`-free rational core of `ket_shift`. -/
def ket_shift_real (t2 : Fin 2) (q : ℂ) (dq : Int) : ℂ :=
  trigSign t2 dq *
    match t2 with
    | 0 => (1 / 3 : ℂ) * q * (3 - q) * (1 - q)
    | 1 => -(1 / 3 : ℂ) * q * (q - 2) * (1 - q)

def ket_shift (t2 : Fin 2) (q : ℂ) (dq : Int) : ℂ :=
  (if t2 = 0 then 1 else I) * ket_shift_real t2 q dq

def epsCh : Channel → ℂ
  | .l | .jz | .sz => 1
  | .j1 | .sz1     => -1

def flip2 : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

def phaseI : Fin 2 → Fin 2 → ℂ
  | 0, 0 => 1
  | 0, 1 => I
  | 1, 0 => I
  | 1, 1 => -1

/-- Purely `I`-free rational core of `AB_rat`. -/
def AB_rat_real (bc : Channel) (signB : ℂ) (p₁ p₂ : ℂ) (dq₁ dq₂ : Int) (t₁ t₂ : Fin 2) : ℂ :=
  let q₁ : ℂ := p₁ + (dq₁ : ℂ)
  let q₂ : ℂ := p₂ + (dq₂ : ℂ)
  let t : ℂ := p₁ + p₂ - 2
  let u : ℂ := q₁ + q₂ - 5 / 2
  let vA : ℂ := 5 / 2 - q₂
  let vB : ℂ := 5 / 2 - q₁
  let kcA : Channel := if t₂ = 0 then .sz else .sz1
  let kcB : Channel := if t₁ = 0 then .sz else .sz1
  let bf := bra_shift bc (dq₁ + dq₂) t
  let termA := bf * ket_shift_real t₂ q₂ dq₂ * trigSign t₁ dq₁ * F_model_real bc kcA u vA q₁ t₁
  let bpar : ℂ := if t₁ = t₂ then 1 else -1
  let termB := signB * epsCh bc * bpar * bf * ket_shift_real t₁ q₁ dq₁ * trigSign t₂ dq₂ *
    F_model_real bc kcB u vB q₂ t₂
  termA + termB

def AB_rat (bc : Channel) (signB : ℂ) (p₁ p₂ : ℂ) (dq₁ dq₂ : Int) (t₁ t₂ : Fin 2) : ℂ :=
  let q₁ : ℂ := p₁ + (dq₁ : ℂ)
  let q₂ : ℂ := p₂ + (dq₂ : ℂ)
  let t : ℂ := p₁ + p₂ - 2
  let u : ℂ := q₁ + q₂ - 5 / 2
  let vA : ℂ := 5 / 2 - q₂
  let vB : ℂ := 5 / 2 - q₁
  let kcA : Channel := if t₂ = 0 then .sz else .sz1
  let kcB : Channel := if t₁ = 0 then .sz else .sz1
  let bf := bra_shift bc (dq₁ + dq₂) t
  let termA := bf * ket_shift t₂ q₂ dq₂ * trigSign t₁ dq₁ * F_model_num bc kcA u vA q₁ t₁
  let bpar : ℂ := if t₁ = t₂ then 1 else -1
  let termB := signB * epsCh bc * bpar * bf * ket_shift t₁ q₁ dq₁ * trigSign t₂ dq₂ *
    F_model_num bc kcB u vB q₂ t₂
  termA + termB

private lemma int_neg1_add_neg1 : (-1 : Int) + (-1 : Int) = -2 := rfl

/-- Exact universal factorization separating all powers of `I` from the rational core `AB_rat_real`. -/
theorem AB_rat_eq_phase_mul_real (bc : Channel) (signB p₁ p₂ : ℂ) (dq₁ dq₂ : Int) (t₁ t₂ : Fin 2) :
    AB_rat bc signB p₁ p₂ dq₁ dq₂ t₁ t₂ =
      phaseI t₁ t₂ * AB_rat_real bc signB p₁ p₂ dq₁ dq₂ t₁ t₂ := by
  fin_cases t₁ <;> fin_cases t₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [AB_rat, AB_rat_real, ket_shift, F_model_num, phaseI, ↓reduceIte]; ring
  · simp only [AB_rat, AB_rat_real, ket_shift, F_model_num, phaseI, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]; ring
  · simp only [AB_rat, AB_rat_real, ket_shift, F_model_num, phaseI, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]; ring
  · simp only [AB_rat, AB_rat_real, ket_shift, F_model_num, phaseI, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]
    linear_combination
      (bra_shift bc (dq₁ + dq₂) (p₁ + p₂ - 2) *
        ket_shift_real 1 (p₂ + ↑dq₂) dq₂ * trigSign 1 dq₁ *
        F_model_real bc Channel.sz1 (p₁ + ↑dq₁ + (p₂ + ↑dq₂) - 5 / 2) (5 / 2 - (p₂ + ↑dq₂)) (p₁ + ↑dq₁) 1 +
       signB * epsCh bc * 1 * bra_shift bc (dq₁ + dq₂) (p₁ + p₂ - 2) *
        ket_shift_real 1 (p₁ + ↑dq₁) dq₁ * trigSign 1 dq₂ *
        F_model_real bc Channel.sz1 (p₁ + ↑dq₁ + (p₂ + ↑dq₂) - 5 / 2) (5 / 2 - (p₁ + ↑dq₁)) (p₂ + ↑dq₂) 1) * I_sq

/-- **Theorem 4A — Scalar `(l)` Dispersion Identity (all 4 parities):** `A_l - B_l ≡ 0`. -/
theorem dispersion_l (p₁ p₂ : ℂ) (s₁ s₂ : Fin 2)
    (ht1 : p₁ + p₂ - 3 ≠ 0) (ht2 : p₁ + p₂ - 2 ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0) :
    AB_rat .l (-1) p₁ p₂ 0 0 s₁ s₂ = 0 := by
  rw [AB_rat_eq_phase_mul_real]
  suffices h : AB_rat_real .l (-1) p₁ p₂ 0 0 s₁ s₂ = 0 by rw [h, mul_zero]
  fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
      B1, I0_num, Ic4_num, Int.cast_zero, add_zero, ↓reduceIte]
    have h1 : p₁ + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 2 := by ring
    have h2 : 5 / 2 - p₂ + 1 / 2 = 3 - p₂ := by ring
    have h3 : 5 / 2 - p₁ + 1 / 2 = 3 - p₁ := by ring
    have h4 : 1 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 3) := by ring
    simp only [h1, h2, h3, h4]
    field_simp [ht1, ht2, hp1, hp2]
    ring
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh]
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh]
  · simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
      Is4_num, Int.cast_zero, add_zero, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    have h4 : 1 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 3) := by ring
    simp only [h4]
    field_simp [ht1]
    ring

/-- **Theorem 4B — Spin-1 `(V1)` Dispersion Identity (all 4 parities):**
    `(A_jz + B_jz) + D(A_j1 + B_j1) ≡ 0`. -/
theorem dispersion_V1 (p₁ p₂ : ℂ) (s₁ s₂ : Fin 2)
    (ht1 : p₁ + p₂ - 3 ≠ 0) (ht2 : p₁ + p₂ - 2 ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0)
    (hp1p : 4 - p₁ ≠ 0) (hp2p : 4 - p₂ ≠ 0) :
    AB_rat .jz 1 p₁ p₂ 0 0 s₁ s₂ -
      I * p₁ * AB_rat .j1 1 p₁ p₂ (-1) 0 (flip2 s₁) s₂ -
      I * p₂ * AB_rat .j1 1 p₁ p₂ 0 (-1) s₁ (flip2 s₂) = 0 := by
  rw [AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real]
  fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · -- (0, 0)
    have hred :
        AB_rat_real .jz 1 p₁ p₂ 0 0 0 0 +
          p₁ * AB_rat_real .j1 1 p₁ p₂ (-1) 0 1 0 +
          p₂ * AB_rat_real .j1 1 p₁ p₂ 0 (-1) 0 1 = 0 := by
      simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
        B1, I0_num, Ic2_num, Ic4_num, Is4_num,
        Int.cast_zero, Int.cast_neg, Int.cast_one, add_zero, zero_add, ↓reduceIte,
        Fin.isValue, Fin.reduceEq]
      have h1 : p₁ + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 2 := by ring
      have h2 : 5 / 2 - p₂ + 1 / 2 = 3 - p₂ := by ring
      have h3 : 5 / 2 - p₁ + 1 / 2 = 3 - p₁ := by ring
      have h4 : 1 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 3) := by ring
      have h5 : p₁ + p₂ - 2 - 1 = p₁ + p₂ - 3 := by ring
      simp only [h1, h2, h3, h4, h5]
      field_simp [ht1, ht2, hp1, hp2]
      ring
    simp only [flip2, phaseI]
    linear_combination hred -
      (p₁ * AB_rat_real .j1 1 p₁ p₂ (-1) 0 1 0 +
       p₂ * AB_rat_real .j1 1 p₁ p₂ 0 (-1) 0 1) * I_sq
  · -- (0, 1): vanishes identically by parity
    simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]
  · -- (1, 0): vanishes identically by parity
    simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]
  · -- (1, 1)
    have hred :
        -AB_rat_real .jz 1 p₁ p₂ 0 0 1 1 +
          p₁ * AB_rat_real .j1 1 p₁ p₂ (-1) 0 0 1 +
          p₂ * AB_rat_real .j1 1 p₁ p₂ 0 (-1) 1 0 = 0 := by
      simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
        B1, I0_num, Ic2_num, Is4_num,
        Int.cast_zero, Int.cast_neg, Int.cast_one, add_zero, zero_add, ↓reduceIte,
        Fin.isValue, Fin.reduceEq]
      have h1 : p₁ + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 2 := by ring
      have h2m : 5 / 2 - (p₂ + -1) + 1 / 2 = 4 - p₂ := by ring
      have h3m : 5 / 2 - (p₁ + -1) + 1 / 2 = 4 - p₁ := by ring
      have h4 : 1 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 3) := by ring
      have h5 : p₁ + p₂ - 2 - 1 = p₁ + p₂ - 3 := by ring
      simp only [h1, h2m, h3m, h4, h5]
      field_simp [ht1, ht2, hp1p, hp2p]
      ring
    simp only [flip2, phaseI]
    linear_combination hred -
      (p₁ * AB_rat_real .j1 1 p₁ p₂ (-1) 0 0 1 +
       p₂ * AB_rat_real .j1 1 p₁ p₂ 0 (-1) 1 0) * I_sq

/-- **Theorem 4C — Spin-1 `(V2)` Dispersion Identity (all 4 parities):**
    `(A_j1 - B_j1) - D(A_jz - B_jz) ≡ 0`. -/
theorem dispersion_V2 (p₁ p₂ : ℂ) (s₁ s₂ : Fin 2)
    (ht1 : p₁ + p₂ - 3 ≠ 0) (ht3 : p₁ + p₂ - 4 ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0)
    (hp1p : 4 - p₁ ≠ 0) (hp2p : 4 - p₂ ≠ 0) :
    AB_rat .j1 (-1) p₁ p₂ 0 0 s₁ s₂ +
      I * p₁ * AB_rat .jz (-1) p₁ p₂ (-1) 0 (flip2 s₁) s₂ +
      I * p₂ * AB_rat .jz (-1) p₁ p₂ 0 (-1) s₁ (flip2 s₂) = 0 := by
  rw [AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real]
  fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]
  · -- (0, 1)
    have hred :
        AB_rat_real .j1 (-1) p₁ p₂ 0 0 0 1 -
          p₁ * AB_rat_real .jz (-1) p₁ p₂ (-1) 0 1 1 +
          p₂ * AB_rat_real .jz (-1) p₁ p₂ 0 (-1) 0 0 = 0 := by
      simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
        B1, I0_num, Ic2_num, Ic4_num, Is4_num,
        Int.cast_zero, Int.cast_neg, Int.cast_one, add_zero, zero_add, ↓reduceIte,
        Fin.isValue, Fin.reduceEq]
      have h1m : p₁ + -1 + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
      have h1m' : p₁ + (p₂ + -1) - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
      have h3 : 5 / 2 - p₁ + 1 / 2 = 3 - p₁ := by ring
      have h2m : 5 / 2 - (p₂ + -1) + 1 / 2 = 4 - p₂ := by ring
      have h4 : 2 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 4) := by ring
      simp only [h1m, h1m', h3, h2m, h4]
      field_simp [ht1, ht3, hp1, hp2p]
      ring
    simp only [flip2, phaseI]
    linear_combination I * hred
  · -- (1, 0)
    have hred :
        AB_rat_real .j1 (-1) p₁ p₂ 0 0 1 0 +
          p₁ * AB_rat_real .jz (-1) p₁ p₂ (-1) 0 0 0 -
          p₂ * AB_rat_real .jz (-1) p₁ p₂ 0 (-1) 1 1 = 0 := by
      simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
        B1, I0_num, Ic2_num, Ic4_num, Is4_num,
        Int.cast_zero, Int.cast_neg, Int.cast_one, add_zero, zero_add, ↓reduceIte,
        Fin.isValue, Fin.reduceEq]
      have h1m : p₁ + -1 + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
      have h1m' : p₁ + (p₂ + -1) - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
      have h2 : 5 / 2 - p₂ + 1 / 2 = 3 - p₂ := by ring
      have h3m : 5 / 2 - (p₁ + -1) + 1 / 2 = 4 - p₁ := by ring
      have h4 : 2 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 4) := by ring
      simp only [h1m, h1m', h2, h3m, h4]
      field_simp [ht1, ht3, hp2, hp1p]
      ring
    simp only [flip2, phaseI]
    linear_combination I * hred
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]

/-- **Theorem 4D — Spin-2 `(T1)` Dispersion Identity (all 4 parities):**
    `(1 - D²)(A_sz - B_sz) + 2 D(A_sz1 - B_sz1) ≡ 0`. -/
theorem dispersion_T1 (p₁ p₂ : ℂ) (s₁ s₂ : Fin 2)
    (ht1 : p₁ + p₂ - 3 ≠ 0) (ht2 : p₁ + p₂ - 2 ≠ 0)
    (ht3 : p₁ + p₂ - 4 ≠ 0) (ht4 : p₁ + p₂ - 5 ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0)
    (hp1p : 4 - p₁ ≠ 0) (hp2p : 4 - p₂ ≠ 0)
    (hp1pp : 5 - p₁ ≠ 0) (hp2pp : 5 - p₂ ≠ 0) :
    AB_rat .sz (-1) p₁ p₂ 0 0 s₁ s₂ +
      p₁ * (p₁ - 1) * AB_rat .sz (-1) p₁ p₂ (-2) 0 s₁ s₂ +
      2 * p₁ * p₂ * AB_rat .sz (-1) p₁ p₂ (-1) (-1) (flip2 s₁) (flip2 s₂) +
      p₂ * (p₂ - 1) * AB_rat .sz (-1) p₁ p₂ 0 (-2) s₁ s₂ -
      2 * I * p₁ * AB_rat .sz1 (-1) p₁ p₂ (-1) 0 (flip2 s₁) s₂ -
      2 * I * p₂ * AB_rat .sz1 (-1) p₁ p₂ 0 (-1) s₁ (flip2 s₂) = 0 := by
  rw [AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real,
      AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real]
  fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · -- (0, 0)
    have hred :
        AB_rat_real .sz (-1) p₁ p₂ 0 0 0 0 +
          p₁ * (p₁ - 1) * AB_rat_real .sz (-1) p₁ p₂ (-2) 0 0 0 -
          2 * p₁ * p₂ * AB_rat_real .sz (-1) p₁ p₂ (-1) (-1) 1 1 +
          p₂ * (p₂ - 1) * AB_rat_real .sz (-1) p₁ p₂ 0 (-2) 0 0 +
          2 * p₁ * AB_rat_real .sz1 (-1) p₁ p₂ (-1) 0 1 0 +
          2 * p₂ * AB_rat_real .sz1 (-1) p₁ p₂ 0 (-1) 0 1 = 0 := by
      simp only [AB_rat_real, int_neg1_add_neg1, bra_shift, ket_shift_real, trigSign, F_model_real,
        epsCh, B1, I0_num, Ic2_num, Ic4_num, Is4_num,
        Int.cast_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        add_zero, zero_add, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      have h1 : p₁ + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 2 := by ring
      have h1mm1 : p₁ + -2 + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 4 := by ring
      have h1mm2 : p₁ + -1 + (p₂ + -1) - 5 / 2 + 1 / 2 = p₁ + p₂ - 4 := by ring
      have h1mm3 : p₁ + (p₂ + -2) - 5 / 2 + 1 / 2 = p₁ + p₂ - 4 := by ring
      have h2 : 5 / 2 - p₂ + 1 / 2 = 3 - p₂ := by ring
      have h3 : 5 / 2 - p₁ + 1 / 2 = 3 - p₁ := by ring
      have h2mm : 5 / 2 - (p₂ + -2) + 1 / 2 = 5 - p₂ := by ring
      have h3mm : 5 / 2 - (p₁ + -2) + 1 / 2 = 5 - p₁ := by ring
      have h4 : 1 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 3) := by ring
      have h5 : p₁ + p₂ - 2 - 1 = p₁ + p₂ - 3 := by ring
      have h6 : 3 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 5) := by ring
      simp only [h1, h1mm1, h1mm2, h1mm3, h2, h3, h2mm, h3mm, h4, h5, h6]
      field_simp [ht1, ht2, ht3, ht4, hp1, hp2, hp1pp, hp2pp]
      ring
    simp only [flip2, phaseI]
    linear_combination hred -
      (2 * p₁ * AB_rat_real .sz1 (-1) p₁ p₂ (-1) 0 1 0 +
       2 * p₂ * AB_rat_real .sz1 (-1) p₁ p₂ 0 (-1) 0 1) * I_sq
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]
  · -- (1, 1)
    have hred :
        -AB_rat_real .sz (-1) p₁ p₂ 0 0 1 1 -
          p₁ * (p₁ - 1) * AB_rat_real .sz (-1) p₁ p₂ (-2) 0 1 1 +
          2 * p₁ * p₂ * AB_rat_real .sz (-1) p₁ p₂ (-1) (-1) 0 0 -
          p₂ * (p₂ - 1) * AB_rat_real .sz (-1) p₁ p₂ 0 (-2) 1 1 +
          2 * p₁ * AB_rat_real .sz1 (-1) p₁ p₂ (-1) 0 0 1 +
          2 * p₂ * AB_rat_real .sz1 (-1) p₁ p₂ 0 (-1) 1 0 = 0 := by
      simp only [AB_rat_real, int_neg1_add_neg1, bra_shift, ket_shift_real, trigSign, F_model_real,
        epsCh, B1, I0_num, Ic2_num, Ic4_num, Is4_num,
        Int.cast_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        add_zero, zero_add, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      have h1 : p₁ + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 2 := by ring
      have h1mm1 : p₁ + -2 + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 4 := by ring
      have h1mm2 : p₁ + -1 + (p₂ + -1) - 5 / 2 + 1 / 2 = p₁ + p₂ - 4 := by ring
      have h1mm3 : p₁ + (p₂ + -2) - 5 / 2 + 1 / 2 = p₁ + p₂ - 4 := by ring
      have h2m : 5 / 2 - (p₂ + -1) + 1 / 2 = 4 - p₂ := by ring
      have h3m : 5 / 2 - (p₁ + -1) + 1 / 2 = 4 - p₁ := by ring
      have h4 : 1 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 3) := by ring
      have h5 : p₁ + p₂ - 2 - 1 = p₁ + p₂ - 3 := by ring
      have h6 : 3 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 5) := by ring
      simp only [h1, h1mm1, h1mm2, h1mm3, h2m, h3m, h4, h5, h6]
      field_simp [ht1, ht2, ht3, ht4, hp1p, hp2p]
      ring
    simp only [flip2, phaseI]
    linear_combination hred -
      (2 * p₁ * AB_rat_real .sz1 (-1) p₁ p₂ (-1) 0 0 1 +
       2 * p₂ * AB_rat_real .sz1 (-1) p₁ p₂ 0 (-1) 1 0) * I_sq

/-- **Theorem 4E — Spin-2 `(T2)` Dispersion Identity (all 4 parities):**
    `(1 - D²)(A_sz1 + B_sz1) - 2 D(A_sz + B_sz) ≡ 0`. -/
theorem dispersion_T2 (p₁ p₂ : ℂ) (s₁ s₂ : Fin 2)
    (ht1 : p₁ + p₂ - 3 ≠ 0) (ht3 : p₁ + p₂ - 4 ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0)
    (hp1p : 4 - p₁ ≠ 0) (hp2p : 4 - p₂ ≠ 0)
    (hp1pp : 5 - p₁ ≠ 0) (hp2pp : 5 - p₂ ≠ 0) :
    AB_rat .sz1 1 p₁ p₂ 0 0 s₁ s₂ +
      p₁ * (p₁ - 1) * AB_rat .sz1 1 p₁ p₂ (-2) 0 s₁ s₂ +
      2 * p₁ * p₂ * AB_rat .sz1 1 p₁ p₂ (-1) (-1) (flip2 s₁) (flip2 s₂) +
      p₂ * (p₂ - 1) * AB_rat .sz1 1 p₁ p₂ 0 (-2) s₁ s₂ +
      2 * I * p₁ * AB_rat .sz 1 p₁ p₂ (-1) 0 (flip2 s₁) s₂ +
      2 * I * p₂ * AB_rat .sz 1 p₁ p₂ 0 (-1) s₁ (flip2 s₂) = 0 := by
  rw [AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real,
      AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real]
  fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]
  · -- (0, 1)
    have hred :
        AB_rat_real .sz1 1 p₁ p₂ 0 0 0 1 +
          p₁ * (p₁ - 1) * AB_rat_real .sz1 1 p₁ p₂ (-2) 0 0 1 +
          2 * p₁ * p₂ * AB_rat_real .sz1 1 p₁ p₂ (-1) (-1) 1 0 +
          p₂ * (p₂ - 1) * AB_rat_real .sz1 1 p₁ p₂ 0 (-2) 0 1 -
          2 * p₁ * AB_rat_real .sz 1 p₁ p₂ (-1) 0 1 1 +
          2 * p₂ * AB_rat_real .sz 1 p₁ p₂ 0 (-1) 0 0 = 0 := by
      simp only [AB_rat_real, int_neg1_add_neg1, bra_shift, ket_shift_real, trigSign, F_model_real,
        epsCh, B1, I0_num, Ic2_num, Ic4_num, Is4_num,
        Int.cast_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        add_zero, zero_add, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      have h1m : p₁ + -1 + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
      have h1m' : p₁ + (p₂ + -1) - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
      have h3 : 5 / 2 - p₁ + 1 / 2 = 3 - p₁ := by ring
      have h2m : 5 / 2 - (p₂ + -1) + 1 / 2 = 4 - p₂ := by ring
      have h3mm : 5 / 2 - (p₁ + -2) + 1 / 2 = 5 - p₁ := by ring
      have h4 : 2 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 4) := by ring
      have h5 : p₁ + p₂ - 2 - 1 = p₁ + p₂ - 3 := by ring
      have h6 : p₁ + p₂ - 2 - 2 = p₁ + p₂ - 4 := by ring
      simp only [h1m, h1m', h3, h2m, h3mm, h4, h5, h6]
      field_simp [ht1, ht3, hp1, hp2p, hp1pp]
      ring
    simp only [flip2, phaseI]
    linear_combination I * hred
  · -- (1, 0)
    have hred :
        AB_rat_real .sz1 1 p₁ p₂ 0 0 1 0 +
          p₁ * (p₁ - 1) * AB_rat_real .sz1 1 p₁ p₂ (-2) 0 1 0 +
          2 * p₁ * p₂ * AB_rat_real .sz1 1 p₁ p₂ (-1) (-1) 0 1 +
          p₂ * (p₂ - 1) * AB_rat_real .sz1 1 p₁ p₂ 0 (-2) 1 0 +
          2 * p₁ * AB_rat_real .sz 1 p₁ p₂ (-1) 0 0 0 -
          2 * p₂ * AB_rat_real .sz 1 p₁ p₂ 0 (-1) 1 1 = 0 := by
      simp only [AB_rat_real, int_neg1_add_neg1, bra_shift, ket_shift_real, trigSign, F_model_real,
        epsCh, B1, I0_num, Ic2_num, Ic4_num, Is4_num,
        Int.cast_zero, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        add_zero, zero_add, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      have h1m : p₁ + -1 + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
      have h1m' : p₁ + (p₂ + -1) - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
      have h2 : 5 / 2 - p₂ + 1 / 2 = 3 - p₂ := by ring
      have h3m : 5 / 2 - (p₁ + -1) + 1 / 2 = 4 - p₁ := by ring
      have h2mm : 5 / 2 - (p₂ + -2) + 1 / 2 = 5 - p₂ := by ring
      have h4 : 2 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 4) := by ring
      have h5 : p₁ + p₂ - 2 - 1 = p₁ + p₂ - 3 := by ring
      have h6 : p₁ + p₂ - 2 - 2 = p₁ + p₂ - 4 := by ring
      simp only [h1m, h1m', h2, h3m, h2mm, h4, h5, h6]
      field_simp [ht1, ht3, hp2, hp1p, hp2pp]
      ring
    simp only [flip2, phaseI]
    linear_combination I * hred
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]

/-! ### 5. Exact Algebraic Equivalence of Reduced `(V1,V2)/(T1,T2)` to Full Unreduced Equations -/

theorem reduced_V_implies_unreduced {Mo w Ajz Bjz Aj1 Bj1 : ℂ}
    (hV1 : Mo * (Ajz + Bjz) + w * (Aj1 + Bj1) = 0)
    (hV2 : Mo * (Aj1 - Bj1) - w * (Ajz - Bjz) = 0) :
    (Mo ^ 2 + w ^ 2) * Ajz - (w ^ 2 - Mo ^ 2) * Bjz + 2 * Mo * w * Bj1 = 0 ∧
    (Mo ^ 2 + w ^ 2) * Aj1 + (w ^ 2 - Mo ^ 2) * Bj1 + 2 * Mo * w * Bjz = 0 := by
  constructor
  · linear_combination Mo * hV1 - w * hV2
  · linear_combination w * hV1 + Mo * hV2

theorem reduced_T_implies_unreduced {Mo w Asz Bsz Asz1 Bsz1 : ℂ}
    (hT1 : (Mo ^ 2 - w ^ 2) * (Asz - Bsz) + 2 * Mo * w * (Asz1 - Bsz1) = 0)
    (hT2 : (Mo ^ 2 - w ^ 2) * (Asz1 + Bsz1) - 2 * Mo * w * (Asz + Bsz) = 0) :
    (Mo ^ 2 + w ^ 2) ^ 2 * Asz - (w ^ 4 - 6 * Mo ^ 2 * w ^ 2 + Mo ^ 4) * Bsz +
      4 * Mo * w * (w ^ 2 - Mo ^ 2) * Bsz1 = 0 ∧
    (Mo ^ 2 + w ^ 2) ^ 2 * Asz1 + (w ^ 4 - 6 * Mo ^ 2 * w ^ 2 + Mo ^ 4) * Bsz1 +
      4 * Mo * w * (w ^ 2 - Mo ^ 2) * Bsz = 0 := by
  constructor
  · linear_combination (Mo ^ 2 - w ^ 2) * hT1 - 2 * Mo * w * hT2
  · linear_combination 2 * Mo * w * hT1 + (Mo ^ 2 - w ^ 2) * hT2

end PC12940
