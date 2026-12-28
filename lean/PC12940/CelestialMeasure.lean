import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# 3D Celestial Measure and Exact Trigonometric Moments

We formalize the 2+1D celestial-circle probability measure
`ρ₀(θ) dθ = (2 / π) cos²(θ) dθ` on `(-π/2, π/2)` (corresponding to
`μ₁(dw) = (2 / π) (1 + w²)⁻² dw` under `w = tan θ`) and prove its exact
normalization, zero first moment, unit variance, and harmonic moments used in
the 2+1D Section 4 counterexample model.
-/

noncomputable section

open Real MeasureTheory intervalIntegral

namespace PC12940

/-- The 3D celestial density in angular coordinates `θ ∈ (-π/2, π/2)`, where `w = tan θ`. -/
def rho0 (θ : ℝ) : ℝ := (2 / Real.pi) * (Real.cos θ) ^ 2

theorem rho0_nonneg (θ : ℝ) : 0 ≤ rho0 θ := by
  unfold rho0
  positivity

theorem rho0_even (θ : ℝ) : rho0 (-θ) = rho0 θ := by
  unfold rho0
  rw [Real.cos_neg]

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

/-- Zeroth moment `m₀ = ∫_{-π/2}^{π/2} (2/π) cos² θ dθ = 1`. -/
theorem integral_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), rho0 θ = 1 := by
  let F : ℝ → ℝ := fun θ => (1 / Real.pi) * (θ + (1 / 2) * Real.sin (2 * θ))
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt F (rho0 θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ h1
    have h3 : HasDerivAt F ((1 / Real.pi) * (1 + (1 / 2) * (Real.cos (2 * θ) * 2))) θ :=
      ((hasDerivAt_id θ).add (h2.const_mul (1 / 2 : ℝ))).const_mul (1 / Real.pi)
    convert h3 using 1
    unfold rho0
    rw [Real.cos_two_mul]
    ring
  have hcont : Continuous rho0 := by
    unfold rho0
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [F]
  have hs1 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this, Real.sin_pi]
  have hs2 : Real.sin (2 * -(Real.pi / 2)) = 0 := by
    have : 2 * -(Real.pi / 2) = -Real.pi := by ring
    rw [this, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hs1, hs2]
  field_simp [hpi]
  ring

/-- First moment `m₁ = ∫_{-π/2}^{π/2} (2/π) sin θ cos θ dθ = 0` (`= ∫ w μ₁(dw)`). -/
theorem integral_w_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (2 / Real.pi) * (Real.sin θ * Real.cos θ) = 0 := by
  let F : ℝ → ℝ := fun θ => -(1 / (2 * Real.pi)) * Real.cos (2 * θ)
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F ((2 / Real.pi) * (Real.sin θ * Real.cos θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * θ) * 2) θ :=
      (Real.hasDerivAt_cos (2 * θ)).comp θ h1
    have h3 : HasDerivAt F (-(1 / (2 * Real.pi)) * (-Real.sin (2 * θ) * 2)) θ :=
      h2.const_mul (-(1 / (2 * Real.pi)))
    convert h3 using 1
    rw [Real.sin_two_mul]
    ring
  have hcont : Continuous (fun θ : ℝ => (2 / Real.pi) * (Real.sin θ * Real.cos θ)) := by
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F]
  have hc1 : Real.cos (2 * -(Real.pi / 2)) = Real.cos (2 * (Real.pi / 2)) := by
    have : 2 * -(Real.pi / 2) = -(2 * (Real.pi / 2)) := by ring
    rw [this, Real.cos_neg]
  rw [hc1, sub_self]

/-- Second moment `m₂ = ∫_{-π/2}^{π/2} (2/π) sin² θ dθ = 1` (`= ∫ w² μ₁(dw)`). -/
theorem integral_w_sq_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (2 / Real.pi) * (Real.sin θ) ^ 2 = 1 := by
  let F : ℝ → ℝ := fun θ => (1 / Real.pi) * (θ - (1 / 2) * Real.sin (2 * θ))
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F ((2 / Real.pi) * (Real.sin θ) ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ h1
    have h3 : HasDerivAt F ((1 / Real.pi) * (1 - (1 / 2) * (Real.cos (2 * θ) * 2))) θ :=
      ((hasDerivAt_id θ).sub (h2.const_mul (1 / 2 : ℝ))).const_mul (1 / Real.pi)
    convert h3 using 1
    rw [Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (1 / Real.pi) * hsc
  have hcont : Continuous (fun θ : ℝ => (2 / Real.pi) * (Real.sin θ) ^ 2) := by
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [F]
  have hs1 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this, Real.sin_pi]
  have hs2 : Real.sin (2 * -(Real.pi / 2)) = 0 := by
    have : 2 * -(Real.pi / 2) = -Real.pi := by ring
    rw [this, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hs1, hs2]
  field_simp [hpi]
  ring

/-- Harmonic moment `∫_{-π/2}^{π/2} cos(2θ) ρ₀(θ) dθ = 1/2`. -/
theorem integral_cos2_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos (2 * θ) * rho0 θ = 1 / 2 := by
  let F : ℝ → ℝ := fun θ =>
    (1 / Real.pi) * ((1 / 2) * θ + (1 / 2) * Real.sin (2 * θ) + (1 / 8) * Real.sin (4 * θ))
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F (Real.cos (2 * θ) * rho0 θ) θ := by
    intro θ _
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ))
    have h4 : HasDerivAt (fun x : ℝ => Real.sin (4 * x)) (Real.cos (4 * θ) * 4) θ :=
      (Real.hasDerivAt_sin (4 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul (4 : ℝ))
    have hF : HasDerivAt F
        ((1 / Real.pi) * ((1 / 2) * 1 + (1 / 2) * (Real.cos (2 * θ) * 2) +
          (1 / 8) * (Real.cos (4 * θ) * 4))) θ :=
      ((((hasDerivAt_id θ).const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ))).add
        (h4.const_mul (1 / 8 : ℝ))).const_mul (1 / Real.pi)
    convert hF using 1
    unfold rho0
    have hc4 : Real.cos (4 * θ) = 2 * (Real.cos (2 * θ)) ^ 2 - 1 := by
      have : 4 * θ = 2 * (2 * θ) := by ring
      rw [this, Real.cos_two_mul]
    rw [hc4, Real.cos_two_mul]
    ring
  have hcont : Continuous (fun θ : ℝ => Real.cos (2 * θ) * rho0 θ) := by
    unfold rho0; fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [F]
  have hs2p : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have hs2m : Real.sin (2 * -(Real.pi / 2)) = 0 := by
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
  have hs4p : Real.sin (4 * (Real.pi / 2)) = 0 := by
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]
  have hs4m : Real.sin (4 * -(Real.pi / 2)) = 0 := by
    rw [show 4 * -(Real.pi / 2) = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
  rw [hs2p, hs2m, hs4p, hs4m]
  field_simp [hpi]
  ring

/-- Harmonic moment `∫_{-π/2}^{π/2} cos(4θ) ρ₀(θ) dθ = 0`. -/
theorem integral_cos4_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos (4 * θ) * rho0 θ = 0 := by
  let F : ℝ → ℝ := fun θ =>
    (1 / Real.pi) * ((1 / 4) * Real.sin (4 * θ) + (1 / 4) * Real.sin (2 * θ) +
      (1 / 12) * Real.sin (6 * θ))
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F (Real.cos (4 * θ) * rho0 θ) θ := by
    intro θ _
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ))
    have h4 : HasDerivAt (fun x : ℝ => Real.sin (4 * x)) (Real.cos (4 * θ) * 4) θ :=
      (Real.hasDerivAt_sin (4 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul (4 : ℝ))
    have h6 : HasDerivAt (fun x : ℝ => Real.sin (6 * x)) (Real.cos (6 * θ) * 6) θ :=
      (Real.hasDerivAt_sin (6 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul (6 : ℝ))
    have hF : HasDerivAt F
        ((1 / Real.pi) * ((1 / 4) * (Real.cos (4 * θ) * 4) + (1 / 4) * (Real.cos (2 * θ) * 2) +
          (1 / 12) * (Real.cos (6 * θ) * 6))) θ :=
      (((h4.const_mul (1 / 4 : ℝ)).add (h2.const_mul (1 / 4 : ℝ))).add
        (h6.const_mul (1 / 12 : ℝ))).const_mul (1 / Real.pi)
    convert hF using 1
    unfold rho0
    have hc6 : Real.cos (6 * θ) = 2 * Real.cos (4 * θ) * Real.cos (2 * θ) - Real.cos (2 * θ) := by
      have hadd := Real.cos_add (4 * θ) (2 * θ)
      have hsub := Real.cos_sub (4 * θ) (2 * θ)
      have h1 : 4 * θ + 2 * θ = 6 * θ := by ring
      have h2' : 4 * θ - 2 * θ = 2 * θ := by ring
      rw [h1] at hadd
      rw [h2'] at hsub
      linarith
    rw [hc6, Real.cos_two_mul]
    ring
  have hcont : Continuous (fun θ : ℝ => Real.cos (4 * θ) * rho0 θ) := by
    unfold rho0; fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F]
  have hs2p : Real.sin (2 * (Real.pi / 2)) = 0 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  have hs2m : Real.sin (2 * -(Real.pi / 2)) = 0 := by
    rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
  have hs4p : Real.sin (4 * (Real.pi / 2)) = 0 := by
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]
  have hs4m : Real.sin (4 * -(Real.pi / 2)) = 0 := by
    rw [show 4 * -(Real.pi / 2) = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
  have hs6p : Real.sin (6 * (Real.pi / 2)) = 0 := by
    rw [show 6 * (Real.pi / 2) = 3 * Real.pi by ring]
    simpa using Real.sin_nat_mul_pi 3
  have hs6m : Real.sin (6 * -(Real.pi / 2)) = 0 := by
    rw [show 6 * -(Real.pi / 2) = -(3 * Real.pi) by ring, Real.sin_neg]
    simpa using Real.sin_nat_mul_pi 3
  rw [hs2p, hs2m, hs4p, hs4m, hs6p, hs6m]
  ring

/-- Odd harmonic moment `∫_{-π/2}^{π/2} sin(4θ) ρ₀(θ) dθ = 0`. -/
theorem integral_sin4_rho0 :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.sin (4 * θ) * rho0 θ = 0 := by
  let F : ℝ → ℝ := fun θ =>
    -(1 / Real.pi) * ((1 / 4) * Real.cos (4 * θ) + (1 / 4) * Real.cos (2 * θ) +
      (1 / 12) * Real.cos (6 * θ))
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt F (Real.sin (4 * θ) * rho0 θ) θ := by
    intro θ _
    have h2 : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * θ) * 2) θ :=
      (Real.hasDerivAt_cos (2 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ))
    have h4 : HasDerivAt (fun x : ℝ => Real.cos (4 * x)) (-Real.sin (4 * θ) * 4) θ :=
      (Real.hasDerivAt_cos (4 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul (4 : ℝ))
    have h6 : HasDerivAt (fun x : ℝ => Real.cos (6 * x)) (-Real.sin (6 * θ) * 6) θ :=
      (Real.hasDerivAt_cos (6 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul (6 : ℝ))
    have hF : HasDerivAt F
        (-(1 / Real.pi) * ((1 / 4) * (-Real.sin (4 * θ) * 4) + (1 / 4) * (-Real.sin (2 * θ) * 2) +
          (1 / 12) * (-Real.sin (6 * θ) * 6))) θ :=
      (((h4.const_mul (1 / 4 : ℝ)).add (h2.const_mul (1 / 4 : ℝ))).add
        (h6.const_mul (1 / 12 : ℝ))).const_mul (-(1 / Real.pi))
    convert hF using 1
    unfold rho0
    have hs6 : Real.sin (6 * θ) = 2 * Real.sin (4 * θ) * Real.cos (2 * θ) - Real.sin (2 * θ) := by
      have hadd := Real.sin_add (4 * θ) (2 * θ)
      have hsub := Real.sin_sub (4 * θ) (2 * θ)
      have h1 : 4 * θ + 2 * θ = 6 * θ := by ring
      have h2' : 4 * θ - 2 * θ = 2 * θ := by ring
      rw [h1] at hadd
      rw [h2'] at hsub
      linarith
    rw [hs6, Real.cos_two_mul]
    ring
  have hcont : Continuous (fun θ : ℝ => Real.sin (4 * θ) * rho0 θ) := by
    unfold rho0; fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F]
  have hc2 : Real.cos (2 * -(Real.pi / 2)) = Real.cos (2 * (Real.pi / 2)) := by
    rw [show 2 * -(Real.pi / 2) = -(2 * (Real.pi / 2)) by ring, Real.cos_neg]
  have hc4 : Real.cos (4 * -(Real.pi / 2)) = Real.cos (4 * (Real.pi / 2)) := by
    rw [show 4 * -(Real.pi / 2) = -(4 * (Real.pi / 2)) by ring, Real.cos_neg]
  have hc6 : Real.cos (6 * -(Real.pi / 2)) = Real.cos (6 * (Real.pi / 2)) := by
    rw [show 6 * -(Real.pi / 2) = -(6 * (Real.pi / 2)) by ring, Real.cos_neg]
  rw [hc2, hc4, hc6]
  ring

end PC12940
