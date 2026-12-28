import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# 3D Celestial Measure and the Four-Fiber Commuting POVM Densities

We formalize the base 2+1D celestial probability density
`ρ₀(θ) dθ = (2 / π) cos²(θ) dθ` on `(-π/2, π/2)` (corresponding under `w = tan θ`,
`dθ = dw / (1 + w²)` to `ρ₀(w) dw = (2 / π) (1 + w²)⁻² dw` on `ℝ`) together with the
**four explicit fiber probability densities** of the single commuting POVM `μ` used in
Theorem 4:

* `p_cp(θ) = (1 + cos 4θ) ρ₀(θ)`  (in `w`-coordinates: `(1 + (1 - 6w² + w⁴)/(1+w²)²) ρ₀(w)`),
* `p_cm(θ) = (1 - cos 4θ) ρ₀(θ)`  (in `w`-coordinates: `(1 - (1 - 6w² + w⁴)/(1+w²)²) ρ₀(w)`),
* `p_sp(θ) = (1 + sin 4θ) ρ₀(θ)`  (in `w`-coordinates: `(1 + 4w(1-w²)/(1+w²)²) ρ₀(w)`),
* `p_sm(θ) = (1 - sin 4θ) ρ₀(θ)`  (in `w`-coordinates: `(1 - 4w(1-w²)/(1+w²)²) ρ₀(w)`).

For **every** one of the four fiber densities `p_f` (`f ∈ {cp, cm, sp, sm}`), we prove:
1. Non-negativity: `0 ≤ p_f(θ)` for all `θ ∈ ℝ`.
2. Parity covariance: `p_cp(-θ) = p_cp(θ)`, `p_cm(-θ) = p_cm(θ)`, `p_sp(-θ) = p_sm(θ)`,
   `p_sm(-θ) = p_sp(θ)`.
3. Exact moments `(m₀, m₁, m₂) = (1, 0, 1)`:
   * `∫_{-π/2}^{π/2} p_f(θ) dθ = 1`  (`μ(ℝ) = 1`),
   * `∫_{-π/2}^{π/2} tan(θ) p_f(θ) dθ = 0`  (`∫ z μ(dz) = 0`),
   * `∫_{-π/2}^{π/2} tan²(θ) p_f(θ) dθ = 1`  (`κ = ∫ z² μ(dz) = λ² 1`).
4. Exact rational trigonometric identities expressing `cos 4θ` and `sin 4θ` in terms of
   `w = tan θ`.
-/

noncomputable section

open Real MeasureTheory intervalIntegral

namespace PC12940

/-- The base 3D celestial density in angular coordinates `θ ∈ (-π/2, π/2)`, where `w = tan θ`. -/
def rho0 (θ : ℝ) : ℝ := (2 / Real.pi) * (Real.cos θ) ^ 2

/-- The four non-negative probability densities for the four commuting POVM fibers. -/
def p_cp (θ : ℝ) : ℝ := (1 + Real.cos (4 * θ)) * rho0 θ
def p_cm (θ : ℝ) : ℝ := (1 - Real.cos (4 * θ)) * rho0 θ
def p_sp (θ : ℝ) : ℝ := (1 + Real.sin (4 * θ)) * rho0 θ
def p_sm (θ : ℝ) : ℝ := (1 - Real.sin (4 * θ)) * rho0 θ

theorem rho0_nonneg (θ : ℝ) : 0 ≤ rho0 θ := by
  unfold rho0
  positivity

theorem p_cp_nonneg (θ : ℝ) : 0 ≤ p_cp θ := by
  unfold p_cp
  exact mul_nonneg (by linarith [Real.neg_one_le_cos (4 * θ)]) (rho0_nonneg θ)

theorem p_cm_nonneg (θ : ℝ) : 0 ≤ p_cm θ := by
  unfold p_cm
  exact mul_nonneg (by linarith [Real.cos_le_one (4 * θ)]) (rho0_nonneg θ)

theorem p_sp_nonneg (θ : ℝ) : 0 ≤ p_sp θ := by
  unfold p_sp
  exact mul_nonneg (by linarith [Real.neg_one_le_sin (4 * θ)]) (rho0_nonneg θ)

theorem p_sm_nonneg (θ : ℝ) : 0 ≤ p_sm θ := by
  unfold p_sm
  exact mul_nonneg (by linarith [Real.sin_le_one (4 * θ)]) (rho0_nonneg θ)

theorem rho0_even (θ : ℝ) : rho0 (-θ) = rho0 θ := by
  unfold rho0
  rw [Real.cos_neg]

theorem p_cp_even (θ : ℝ) : p_cp (-θ) = p_cp θ := by
  unfold p_cp
  rw [show 4 * -θ = -(4 * θ) by ring, Real.cos_neg, rho0_even]

theorem p_cm_even (θ : ℝ) : p_cm (-θ) = p_cm θ := by
  unfold p_cm
  rw [show 4 * -θ = -(4 * θ) by ring, Real.cos_neg, rho0_even]

theorem p_sp_neg (θ : ℝ) : p_sp (-θ) = p_sm θ := by
  unfold p_sp p_sm
  rw [show 4 * -θ = -(4 * θ) by ring, Real.sin_neg, rho0_even]
  ring

theorem p_sm_neg (θ : ℝ) : p_sm (-θ) = p_sp θ := by
  unfold p_sm p_sp
  rw [show 4 * -θ = -(4 * θ) by ring, Real.sin_neg, rho0_even]
  ring

/-- Exact algebraic reduction: `tan θ * cos² θ = sin θ * cos θ` for `cos θ ≠ 0`. -/
theorem tan_mul_cos_sq {θ : ℝ} (h : Real.cos θ ≠ 0) :
    Real.tan θ * (Real.cos θ) ^ 2 = Real.sin θ * Real.cos θ := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp [h]

/-- Exact algebraic reduction: `tan² θ * cos² θ = sin² θ` for `cos θ ≠ 0`. -/
theorem tan_sq_mul_cos_sq {θ : ℝ} (h : Real.cos θ ≠ 0) :
    (Real.tan θ) ^ 2 * (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp [h]

/-- Rational `w = tan θ` expression for `cos(4θ)`:
    `cos(4θ) = (1 - 6 tan²θ + tan⁴θ) / (1 + tan²θ)²`. -/
theorem cos_four_mul_eq_tan {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    Real.cos (4 * θ) =
      (1 - 6 * (Real.tan θ) ^ 2 + (Real.tan θ) ^ 4) / (1 + (Real.tan θ) ^ 2) ^ 2 := by
  have h1 : 1 + (Real.tan θ) ^ 2 = ((Real.cos θ) ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hc4 : Real.cos (4 * θ) = 2 * (Real.cos (2 * θ)) ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  rw [hc4, Real.cos_two_mul, h1, Real.tan_eq_sin_div_cos]
  have hsc := Real.sin_sq_add_cos_sq θ
  field_simp [hc]
  nlinarith [hsc]

/-- Rational `w = tan θ` expression for `sin(4θ)`:
    `sin(4θ) = 4 tan θ (1 - tan²θ) / (1 + tan²θ)²`. -/
theorem sin_four_mul_eq_tan {θ : ℝ} (hc : Real.cos θ ≠ 0) :
    Real.sin (4 * θ) =
      4 * Real.tan θ * (1 - (Real.tan θ) ^ 2) / (1 + (Real.tan θ) ^ 2) ^ 2 := by
  have h1 : 1 + (Real.tan θ) ^ 2 = ((Real.cos θ) ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hs4 : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul]
  rw [hs4, Real.sin_two_mul, Real.cos_two_mul', h1, Real.tan_eq_sin_div_cos]
  have hsc := Real.sin_sq_add_cos_sq θ
  field_simp [hc]
  nlinarith [hsc]

/-! ### Helper integrals of `cos(2kθ)` and `sin(2kθ)` on `[-π/2, π/2]` -/

private lemma integral_cos_even_mul (k : ℕ) (hk : k ≠ 0) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos ((2 * k : ℝ) * θ) = 0 := by
  let c : ℝ := (2 * k : ℝ)
  have hc : c ≠ 0 := by positivity
  let F : ℝ → ℝ := fun θ => Real.sin (c * θ) / c
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F (Real.cos (c * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => c * x) c θ := by
      simpa using (hasDerivAt_id θ).const_mul c
    have h2 := ((Real.hasDerivAt_sin (c * θ)).comp θ h1).div_const c
    convert h2 using 1
    field_simp [hc]
  have hcont : Continuous (fun θ : ℝ => Real.cos (c * θ)) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, c]
  have h1 : (2 * (k : ℝ)) * (Real.pi / 2) = (k : ℝ) * Real.pi := by ring
  have h2 : (2 * (k : ℝ)) * -(Real.pi / 2) = -((k : ℝ) * Real.pi) := by ring
  rw [h1, h2, Real.sin_neg, Real.sin_nat_mul_pi]
  ring

private lemma integral_sin_even_mul (k : ℕ) (hk : k ≠ 0) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin ((2 * k : ℝ) * θ) = 0 := by
  let c : ℝ := (2 * k : ℝ)
  have hc : c ≠ 0 := by positivity
  let F : ℝ → ℝ := fun θ => -Real.cos (c * θ) / c
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F (Real.sin (c * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => c * x) c θ := by
      simpa using (hasDerivAt_id θ).const_mul c
    have h2 := (((Real.hasDerivAt_cos (c * θ)).comp θ h1).neg).div_const c
    convert h2 using 1
    field_simp [hc]
  have hcont : Continuous (fun θ : ℝ => Real.sin (c * θ)) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, c]
  have h2 : (2 * (k : ℝ)) * -(Real.pi / 2) = -((2 * (k : ℝ)) * (Real.pi / 2)) := by ring
  rw [h2, Real.cos_neg]
  ring

/-! ### Exact moments of the base density `ρ₀` -/

/-- Zeroth moment `m₀ = ∫_{-π/2}^{π/2} (2/π) cos² θ dθ = 1`. -/
theorem integral_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), rho0 θ = 1 := by
  have heq : (fun θ : ℝ => rho0 θ) =
      fun θ => (1 / Real.pi) + (1 / Real.pi) * Real.cos ((2 * (1 : ℕ) : ℝ) * θ) := by
    ext θ; unfold rho0
    rw [Nat.cast_one, mul_one, Real.cos_two_mul]
    ring
  have h2 : IntervalIntegrable (fun θ : ℝ => (1 / Real.pi) * Real.cos ((2 * (1 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_add intervalIntegral.intervalIntegrable_const h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_cos_even_mul 1 one_ne_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [smul_eq_mul, mul_zero, add_zero]
  field_simp [hpi]
  ring

/-- First moment `m₁ = ∫_{-π/2}^{π/2} (2/π) sin θ cos θ dθ = 0` (`= ∫ w ρ₀(w) dw`). -/
theorem integral_w_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (2 / Real.pi) * (Real.sin θ * Real.cos θ) = 0 := by
  have heq : (fun θ : ℝ => (2 / Real.pi) * (Real.sin θ * Real.cos θ)) =
      fun θ => (1 / Real.pi) * Real.sin ((2 * (1 : ℕ) : ℝ) * θ) := by
    ext θ
    rw [Nat.cast_one, mul_one, Real.sin_two_mul]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_sin_even_mul 1 one_ne_zero, mul_zero]

/-- Second moment `m₂ = ∫_{-π/2}^{π/2} (2/π) sin² θ dθ = 1` (`= ∫ w² ρ₀(w) dw`). -/
theorem integral_w_sq_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (2 / Real.pi) * (Real.sin θ) ^ 2 = 1 := by
  have heq : (fun θ : ℝ => (2 / Real.pi) * (Real.sin θ) ^ 2) =
      fun θ => (1 / Real.pi) + (-(1 / Real.pi)) * Real.cos ((2 * (1 : ℕ) : ℝ) * θ) := by
    ext θ
    rw [Nat.cast_one, mul_one, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (1 / Real.pi) * hsc
  have h2 : IntervalIntegrable (fun θ : ℝ => (-(1 / Real.pi)) * Real.cos ((2 * (1 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_add intervalIntegral.intervalIntegrable_const h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_cos_even_mul 1 one_ne_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [smul_eq_mul, mul_zero, add_zero]
  field_simp [hpi]
  ring

/-! ### Exact harmonic perturbation moments (all vanish for `cos 4θ` and `sin 4θ`!) -/

/-- `∫_{-π/2}^{π/2} cos(4θ) ρ₀(θ) dθ = 0`. -/
theorem integral_cos4_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos (4 * θ) * rho0 θ = 0 := by
  have heq : (fun θ : ℝ => Real.cos (4 * θ) * rho0 θ) = fun θ =>
      (1 / Real.pi) * Real.cos ((2 * (2 : ℕ) : ℝ) * θ) +
      ((1 / (2 * Real.pi)) * Real.cos ((2 * (1 : ℕ) : ℝ) * θ) +
       (1 / (2 * Real.pi)) * Real.cos ((2 * (3 : ℕ) : ℝ) * θ)) := by
    ext θ; unfold rho0
    have hc6 : Real.cos (6 * θ) = 2 * Real.cos (4 * θ) * Real.cos (2 * θ) - Real.cos (2 * θ) := by
      have h1 := Real.cos_add (4 * θ) (2 * θ)
      have h2 := Real.cos_sub (4 * θ) (2 * θ)
      rw [show 4 * θ + 2 * θ = 6 * θ by ring] at h1
      rw [show 4 * θ - 2 * θ = 2 * θ by ring] at h2
      linarith
    push_cast
    rw [show (2 : ℝ) * 2 * θ = 4 * θ by ring, show (2 : ℝ) * 1 * θ = 2 * θ by ring,
        show (2 : ℝ) * 3 * θ = 6 * θ by ring, hc6, Real.cos_two_mul]
    ring
  rw [heq]
  have hi1 : IntervalIntegrable (fun θ : ℝ => (1 / Real.pi) * Real.cos ((2 * (2 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => (1 / (2 * Real.pi)) * Real.cos ((2 * (1 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ : ℝ => (1 / (2 * Real.pi)) * Real.cos ((2 * (3 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 (hi2.add hi3), intervalIntegral.integral_add hi2 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_even_mul 2 (by norm_num),
      integral_cos_even_mul 1 (by norm_num),
      integral_cos_even_mul 3 (by norm_num)]
  ring

/-- `∫_{-π/2}^{π/2} sin(4θ) ρ₀(θ) dθ = 0`. -/
theorem integral_sin4_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin (4 * θ) * rho0 θ = 0 := by
  have heq : (fun θ : ℝ => Real.sin (4 * θ) * rho0 θ) = fun θ =>
      (1 / Real.pi) * Real.sin ((2 * (2 : ℕ) : ℝ) * θ) +
      ((1 / (2 * Real.pi)) * Real.sin ((2 * (1 : ℕ) : ℝ) * θ) +
       (1 / (2 * Real.pi)) * Real.sin ((2 * (3 : ℕ) : ℝ) * θ)) := by
    ext θ; unfold rho0
    have hs6 : Real.sin (6 * θ) = 2 * Real.sin (4 * θ) * Real.cos (2 * θ) - Real.sin (2 * θ) := by
      have h1 := Real.sin_add (4 * θ) (2 * θ)
      have h2 := Real.sin_sub (4 * θ) (2 * θ)
      rw [show 4 * θ + 2 * θ = 6 * θ by ring] at h1
      rw [show 4 * θ - 2 * θ = 2 * θ by ring] at h2
      linarith
    push_cast
    rw [show (2 : ℝ) * 2 * θ = 4 * θ by ring, show (2 : ℝ) * 1 * θ = 2 * θ by ring,
        show (2 : ℝ) * 3 * θ = 6 * θ by ring, hs6, Real.cos_two_mul]
    ring
  rw [heq]
  have hi1 : IntervalIntegrable (fun θ : ℝ => (1 / Real.pi) * Real.sin ((2 * (2 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => (1 / (2 * Real.pi)) * Real.sin ((2 * (1 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ : ℝ => (1 / (2 * Real.pi)) * Real.sin ((2 * (3 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 (hi2.add hi3), intervalIntegral.integral_add hi2 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_sin_even_mul 2 (by norm_num),
      integral_sin_even_mul 1 (by norm_num),
      integral_sin_even_mul 3 (by norm_num)]
  ring

/-- `∫_{-π/2}^{π/2} cos(4θ) · (2/π) sin θ cos θ dθ = 0` (first-moment perturbation for `p_cp, p_cm`). -/
theorem integral_w_cos4_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      Real.cos (4 * θ) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ)) = 0 := by
  have heq : (fun θ : ℝ => Real.cos (4 * θ) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ))) =
      fun θ => (1 / (2 * Real.pi)) * Real.sin ((2 * (3 : ℕ) : ℝ) * θ) +
               (-(1 / (2 * Real.pi))) * Real.sin ((2 * (1 : ℕ) : ℝ) * θ) := by
    ext θ
    have hs6 : Real.sin (6 * θ) - Real.sin (2 * θ) = 2 * Real.cos (4 * θ) * Real.sin (2 * θ) := by
      have h1 := Real.sin_add (4 * θ) (2 * θ)
      have h2 := Real.sin_sub (4 * θ) (2 * θ)
      rw [show 4 * θ + 2 * θ = 6 * θ by ring] at h1
      rw [show 4 * θ - 2 * θ = 2 * θ by ring] at h2
      linarith
    push_cast
    rw [show (2 : ℝ) * 3 * θ = 6 * θ by ring, show (2 : ℝ) * 1 * θ = 2 * θ by ring]
    have hst := Real.sin_two_mul θ
    linear_combination -(1 / (2 * Real.pi)) * hs6 - (1 / Real.pi) * Real.cos (4 * θ) * hst
  rw [heq]
  have hi1 : IntervalIntegrable (fun θ : ℝ => (1 / (2 * Real.pi)) * Real.sin ((2 * (3 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => (-(1 / (2 * Real.pi))) * Real.sin ((2 * (1 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_sin_even_mul 3 (by norm_num), integral_sin_even_mul 1 (by norm_num)]
  ring

/-- `∫_{-π/2}^{π/2} sin(4θ) · (2/π) sin θ cos θ dθ = 0` (first-moment perturbation for `p_sp, p_sm`). -/
theorem integral_w_sin4_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      Real.sin (4 * θ) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ)) = 0 := by
  have heq : (fun θ : ℝ => Real.sin (4 * θ) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ))) =
      fun θ => (1 / (2 * Real.pi)) * Real.cos ((2 * (1 : ℕ) : ℝ) * θ) +
               (-(1 / (2 * Real.pi))) * Real.cos ((2 * (3 : ℕ) : ℝ) * θ) := by
    ext θ
    have hc : Real.cos (2 * θ) - Real.cos (6 * θ) = 2 * Real.sin (4 * θ) * Real.sin (2 * θ) := by
      have h1 := Real.cos_add (4 * θ) (2 * θ)
      have h2 := Real.cos_sub (4 * θ) (2 * θ)
      rw [show 4 * θ + 2 * θ = 6 * θ by ring] at h1
      rw [show 4 * θ - 2 * θ = 2 * θ by ring] at h2
      linarith
    push_cast
    rw [show (2 : ℝ) * 3 * θ = 6 * θ by ring, show (2 : ℝ) * 1 * θ = 2 * θ by ring]
    have hst := Real.sin_two_mul θ
    linear_combination -(1 / (2 * Real.pi)) * hc - (1 / Real.pi) * Real.sin (4 * θ) * hst
  rw [heq]
  have hi1 : IntervalIntegrable (fun θ : ℝ => (1 / (2 * Real.pi)) * Real.cos ((2 * (1 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => (-(1 / (2 * Real.pi))) * Real.cos ((2 * (3 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_even_mul 1 (by norm_num), integral_cos_even_mul 3 (by norm_num)]
  ring

/-- `∫_{-π/2}^{π/2} cos(4θ) · (2/π) sin² θ dθ = 0` (second-moment perturbation for `p_cp, p_cm`). -/
theorem integral_w_sq_cos4_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      Real.cos (4 * θ) * ((2 / Real.pi) * (Real.sin θ) ^ 2) = 0 := by
  have heq : (fun θ : ℝ => Real.cos (4 * θ) * ((2 / Real.pi) * (Real.sin θ) ^ 2)) = fun θ =>
      (1 / Real.pi) * Real.cos ((2 * (2 : ℕ) : ℝ) * θ) +
      ((-(1 / (2 * Real.pi))) * Real.cos ((2 * (1 : ℕ) : ℝ) * θ) +
       (-(1 / (2 * Real.pi))) * Real.cos ((2 * (3 : ℕ) : ℝ) * θ)) := by
    ext θ
    have hc6 : Real.cos (6 * θ) + Real.cos (2 * θ) = 2 * Real.cos (4 * θ) * Real.cos (2 * θ) := by
      have h1 := Real.cos_add (4 * θ) (2 * θ)
      have h2 := Real.cos_sub (4 * θ) (2 * θ)
      rw [show 4 * θ + 2 * θ = 6 * θ by ring] at h1
      rw [show 4 * θ - 2 * θ = 2 * θ by ring] at h2
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    have hc2 := Real.cos_two_mul' θ
    push_cast
    rw [show (2 : ℝ) * 2 * θ = 4 * θ by ring, show (2 : ℝ) * 1 * θ = 2 * θ by ring,
        show (2 : ℝ) * 3 * θ = 6 * θ by ring]
    linear_combination (1 / (2 * Real.pi)) * hc6 +
      (1 / Real.pi) * Real.cos (4 * θ) * (hc2 + hsc)
  rw [heq]
  have hi1 : IntervalIntegrable (fun θ : ℝ => (1 / Real.pi) * Real.cos ((2 * (2 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => (-(1 / (2 * Real.pi))) * Real.cos ((2 * (1 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ : ℝ => (-(1 / (2 * Real.pi))) * Real.cos ((2 * (3 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 (hi2.add hi3), intervalIntegral.integral_add hi2 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_even_mul 2 (by norm_num),
      integral_cos_even_mul 1 (by norm_num),
      integral_cos_even_mul 3 (by norm_num)]
  ring

/-- `∫_{-π/2}^{π/2} sin(4θ) · (2/π) sin² θ dθ = 0` (second-moment perturbation for `p_sp, p_sm`). -/
theorem integral_w_sq_sin4_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      Real.sin (4 * θ) * ((2 / Real.pi) * (Real.sin θ) ^ 2) = 0 := by
  have heq : (fun θ : ℝ => Real.sin (4 * θ) * ((2 / Real.pi) * (Real.sin θ) ^ 2)) = fun θ =>
      (1 / Real.pi) * Real.sin ((2 * (2 : ℕ) : ℝ) * θ) +
      ((-(1 / (2 * Real.pi))) * Real.sin ((2 * (1 : ℕ) : ℝ) * θ) +
       (-(1 / (2 * Real.pi))) * Real.sin ((2 * (3 : ℕ) : ℝ) * θ)) := by
    ext θ
    have hs6 : Real.sin (6 * θ) + Real.sin (2 * θ) = 2 * Real.sin (4 * θ) * Real.cos (2 * θ) := by
      have h1 := Real.sin_add (4 * θ) (2 * θ)
      have h2 := Real.sin_sub (4 * θ) (2 * θ)
      rw [show 4 * θ + 2 * θ = 6 * θ by ring] at h1
      rw [show 4 * θ - 2 * θ = 2 * θ by ring] at h2
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    have hc2 := Real.cos_two_mul' θ
    push_cast
    rw [show (2 : ℝ) * 2 * θ = 4 * θ by ring, show (2 : ℝ) * 1 * θ = 2 * θ by ring,
        show (2 : ℝ) * 3 * θ = 6 * θ by ring]
    linear_combination (1 / (2 * Real.pi)) * hs6 +
      (1 / Real.pi) * Real.sin (4 * θ) * (hc2 + hsc)
  rw [heq]
  have hi1 : IntervalIntegrable (fun θ : ℝ => (1 / Real.pi) * Real.sin ((2 * (2 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => (-(1 / (2 * Real.pi))) * Real.sin ((2 * (1 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ : ℝ => (-(1 / (2 * Real.pi))) * Real.sin ((2 * (3 : ℕ) : ℝ) * θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 (hi2.add hi3), intervalIntegral.integral_add hi2 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_sin_even_mul 2 (by norm_num),
      integral_sin_even_mul 1 (by norm_num),
      integral_sin_even_mul 3 (by norm_num)]
  ring

/-! ### Exact `(m₀, m₁, m₂) = (1, 0, 1)` for EVERY ONE of the 4 Commuting POVM Fibers -/

/-- All four commuting POVM fiber densities have exact zeroth moment `m₀ = 1`. -/
theorem four_fiber_m0 :
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), p_cp θ) = 1 ∧
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), p_cm θ) = 1 ∧
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), p_sp θ) = 1 ∧
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), p_sm θ) = 1 := by
  have hr : IntervalIntegrable rho0 volume (-(Real.pi / 2)) (Real.pi / 2) :=
    (by unfold rho0; fun_prop : Continuous _).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun θ => Real.cos (4 * θ) * rho0 θ) volume (-(Real.pi / 2)) (Real.pi / 2) :=
    (by unfold rho0; fun_prop : Continuous _).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun θ => Real.sin (4 * θ) * rho0 θ) volume (-(Real.pi / 2)) (Real.pi / 2) :=
    (by unfold rho0; fun_prop : Continuous _).intervalIntegrable _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : p_cp = fun θ => rho0 θ + Real.cos (4 * θ) * rho0 θ := by ext θ; unfold p_cp; ring
    rw [this, intervalIntegral.integral_add hr hc, integral_rho0, integral_cos4_rho0, add_zero]
  · have : p_cm = fun θ => rho0 θ - Real.cos (4 * θ) * rho0 θ := by ext θ; unfold p_cm; ring
    rw [this, intervalIntegral.integral_sub hr hc, integral_rho0, integral_cos4_rho0, sub_zero]
  · have : p_sp = fun θ => rho0 θ + Real.sin (4 * θ) * rho0 θ := by ext θ; unfold p_sp; ring
    rw [this, intervalIntegral.integral_add hr hs, integral_rho0, integral_sin4_rho0, add_zero]
  · have : p_sm = fun θ => rho0 θ - Real.sin (4 * θ) * rho0 θ := by ext θ; unfold p_sm; ring
    rw [this, intervalIntegral.integral_sub hr hs, integral_rho0, integral_sin4_rho0, sub_zero]

/-- All four commuting POVM fiber densities have exact first moment `m₁ = 0` (`∫ z μ(dz) = 0`). -/
theorem four_fiber_m1 :
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (1 + Real.cos (4 * θ)) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ))) = 0 ∧
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (1 - Real.cos (4 * θ)) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ))) = 0 ∧
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (1 + Real.sin (4 * θ)) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ))) = 0 ∧
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (1 - Real.sin (4 * θ)) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ))) = 0 := by
  have hr : IntervalIntegrable (fun θ => (2 / Real.pi) * (Real.sin θ * Real.cos θ))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun θ => Real.cos (4 * θ) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ)))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun θ => Real.sin (4 * θ) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ)))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (fun θ => (1 + Real.cos (4 * θ)) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ))) =
        fun θ => (2 / Real.pi) * (Real.sin θ * Real.cos θ) + Real.cos (4 * θ) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ)) := by
      ext θ; ring
    rw [this, intervalIntegral.integral_add hr hc, integral_w_rho0, integral_w_cos4_rho0, add_zero]
  · have : (fun θ => (1 - Real.cos (4 * θ)) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ))) =
        fun θ => (2 / Real.pi) * (Real.sin θ * Real.cos θ) - Real.cos (4 * θ) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ)) := by
      ext θ; ring
    rw [this, intervalIntegral.integral_sub hr hc, integral_w_rho0, integral_w_cos4_rho0, sub_zero]
  · have : (fun θ => (1 + Real.sin (4 * θ)) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ))) =
        fun θ => (2 / Real.pi) * (Real.sin θ * Real.cos θ) + Real.sin (4 * θ) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ)) := by
      ext θ; ring
    rw [this, intervalIntegral.integral_add hr hs, integral_w_rho0, integral_w_sin4_rho0, add_zero]
  · have : (fun θ => (1 - Real.sin (4 * θ)) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ))) =
        fun θ => (2 / Real.pi) * (Real.sin θ * Real.cos θ) - Real.sin (4 * θ) * ((2 / Real.pi) * (Real.sin θ * Real.cos θ)) := by
      ext θ; ring
    rw [this, intervalIntegral.integral_sub hr hs, integral_w_rho0, integral_w_sin4_rho0, sub_zero]

/-- All four commuting POVM fiber densities have exact second moment `m₂ = 1` (`κ = ∫ z² μ(dz) = λ² 1`). -/
theorem four_fiber_m2 :
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (1 + Real.cos (4 * θ)) * ((2 / Real.pi) * (Real.sin θ) ^ 2)) = 1 ∧
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (1 - Real.cos (4 * θ)) * ((2 / Real.pi) * (Real.sin θ) ^ 2)) = 1 ∧
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (1 + Real.sin (4 * θ)) * ((2 / Real.pi) * (Real.sin θ) ^ 2)) = 1 ∧
    (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (1 - Real.sin (4 * θ)) * ((2 / Real.pi) * (Real.sin θ) ^ 2)) = 1 := by
  have hr : IntervalIntegrable (fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2)
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun θ => Real.cos (4 * θ) * ((2 / Real.pi) * (Real.sin θ) ^ 2))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun θ => Real.sin (4 * θ) * ((2 / Real.pi) * (Real.sin θ) ^ 2))
      volume (-(Real.pi / 2)) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (fun θ => (1 + Real.cos (4 * θ)) * ((2 / Real.pi) * (Real.sin θ) ^ 2)) =
        fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2 + Real.cos (4 * θ) * ((2 / Real.pi) * (Real.sin θ) ^ 2) := by
      ext θ; ring
    rw [this, intervalIntegral.integral_add hr hc, integral_w_sq_rho0, integral_w_sq_cos4_rho0, add_zero]
  · have : (fun θ => (1 - Real.cos (4 * θ)) * ((2 / Real.pi) * (Real.sin θ) ^ 2)) =
        fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2 - Real.cos (4 * θ) * ((2 / Real.pi) * (Real.sin θ) ^ 2) := by
      ext θ; ring
    rw [this, intervalIntegral.integral_sub hr hc, integral_w_sq_rho0, integral_w_sq_cos4_rho0, sub_zero]
  · have : (fun θ => (1 + Real.sin (4 * θ)) * ((2 / Real.pi) * (Real.sin θ) ^ 2)) =
        fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2 + Real.sin (4 * θ) * ((2 / Real.pi) * (Real.sin θ) ^ 2) := by
      ext θ; ring
    rw [this, intervalIntegral.integral_add hr hs, integral_w_sq_rho0, integral_w_sq_sin4_rho0, add_zero]
  · have : (fun θ => (1 - Real.sin (4 * θ)) * ((2 / Real.pi) * (Real.sin θ) ^ 2)) =
        fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2 - Real.sin (4 * θ) * ((2 / Real.pi) * (Real.sin θ) ^ 2) := by
      ext θ; ring
    rw [this, intervalIntegral.integral_sub hr hs, integral_w_sq_rho0, integral_w_sq_sin4_rho0, sub_zero]

end PC12940
