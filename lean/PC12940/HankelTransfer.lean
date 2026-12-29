import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# 2+1D Hankel Transfer, Exact Exterior Tail, 3D vs 4D Plateau Scaling, and Blaschke Factor

We formalize:
1. The exact 2+1D spherical Bessel (`ν = 3/2`) to cosine (`ν = -1/2`) kernel identity:
   `sin(M v) / (M v) - cos(M v) = (1/v) ∫₀^v cos(M r) dr - cos(M v)`.
2. The exact 2+1D transfer operator `T(F)(v) = (1/v) ∫₀^v F(r) dr - F(v)` and its
   exact `v⁻¹` exterior tail for `v > R` when `supp F ⊆ [0, R]`.
3. The exact dimensional contrast in the Section 4 plateau integral:
   - 4D: `∫₁^L λ² · (λ⁻²)² · λ dλ = log L` (logarithmic, bulk-dominated),
   - 3D: `∫₁^L λ² · (λ⁻¹)² dλ = L - 1` (linear, upper-edge dominated).
4. The exact inner Blaschke factor `B(ω) = (ω - i/2) / (ω + i/2)`:
   unit modulus on `ℝ`, `‖B(ω)‖ ≤ 1` on `Im(ω) ≥ 0`, vanishing at `ω = i/2`,
   exact cancellation of the Hankel pole `((1/2 - iω)/(1/2 + iω)) * B(ω) = -1`,
   and the univariate and coupled 3-channel ball-valued Schwarz–Pick bounds.
-/

noncomputable section

open Real Complex MeasureTheory intervalIntegral

namespace PC12940

/-- Exact kernel identity linking the 2+1D spherical Bessel (`ν = 3/2`) kernel
    `sin(Mv)/(Mv) - cos(Mv)` to the cosine (`ν = -1/2`) kernel `cos(Mr)`. -/
theorem spherical_bessel_cosine_identity {M v : ℝ} (hM : M ≠ 0) (hv : v ≠ 0) :
    Real.sin (M * v) / (M * v) - Real.cos (M * v) =
      (1 / v) * (∫ r in (0 : ℝ)..v, Real.cos (M * r)) - Real.cos (M * v) := by
  have hint : ∫ r in (0 : ℝ)..v, Real.cos (M * r) = Real.sin (M * v) / M := by
    let F : ℝ → ℝ := fun r => Real.sin (M * r) / M
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) v, HasDerivAt F (Real.cos (M * r)) r := by
      intro r _
      have h1 : HasDerivAt (fun x : ℝ => M * x) M r := by
        simpa using (hasDerivAt_id r).const_mul M
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (M * x)) (Real.cos (M * r) * M) r :=
        (Real.hasDerivAt_sin (M * r)).comp r h1
      have h3 : HasDerivAt F ((Real.cos (M * r) * M) / M) r := h2.div_const M
      convert h3 using 1
      field_simp [hM]
    have hcont : Continuous (fun r : ℝ => Real.cos (M * r)) := by fun_prop
    rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp [F]
  rw [hint]
  field_simp [hM, hv]

/-- The 2+1D Hankel transfer operator `(H_{3/2} C F)(v) = (1/v) ∫₀^v F(r) dr - F(v)`. -/
def hankelTransfer (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1 / v) * (∫ r in (0 : ℝ)..v, F r) - F v

/-- Exact 2+1D exterior tail: if `F` vanishes on `[R, ∞)`, then for all `v > R`,
    `(H_{3/2} C F)(v) = (∫₀^R F(r) dr) · v⁻¹`. -/
theorem hankelTransfer_exterior_tail {F : ℝ → ℝ} {R v : ℝ}
    (hv : R < v)
    (hF_int : IntervalIntegrable F volume 0 R)
    (hsupp : ∀ r, R ≤ r → F r = 0) :
    hankelTransfer F v = (∫ r in (0 : ℝ)..R, F r) * v⁻¹ := by
  unfold hankelTransfer
  have hFv : F v = 0 := hsupp v (le_of_lt hv)
  have hzero : ∫ r in R..v, F r = 0 := by
    have hcongr : ∀ r ∈ Set.uIcc R v, F r = 0 := by
      intro r hr
      rw [Set.uIcc_of_le (le_of_lt hv)] at hr
      exact hsupp r hr.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hzero_int : IntervalIntegrable F volume R v := by
    apply IntervalIntegrable.congr (f := fun _ => (0 : ℝ))
    · intro r hr
      rw [Set.uIoc_of_le (le_of_lt hv)] at hr
      exact (hsupp r (le_of_lt hr.1)).symm
    · exact intervalIntegral.intervalIntegrable_const
  rw [← integral_add_adjacent_intervals hF_int hzero_int, hzero, add_zero, hFv, sub_zero]
  ring

/-- Exact 4D vs 3D plateau bulk-integral contrast on `[1, L]` for `L ≥ 1`:
    - 4D: `∫₁^L λ² · (λ⁻²)² · λ dλ = log L` (logarithmic bulk),
    - 3D: `∫₁^L λ² · (λ⁻¹)² dλ = L - 1` (linear, upper-edge dominated). -/
theorem plateau_integral_4d {L : ℝ} (hL : 1 ≤ L) :
    ∫ lam in (1 : ℝ)..L, lam ^ 2 * (lam ^ (-2 : ℤ)) ^ 2 * lam = Real.log L := by
  have hcongr : ∀ lam ∈ Set.uIcc (1 : ℝ) L,
      lam ^ 2 * (lam ^ (-2 : ℤ)) ^ 2 * lam = lam⁻¹ := by
    intro lam hlam
    rw [Set.uIcc_of_le hL] at hlam
    have hpos : (0 : ℝ) < lam := lt_of_lt_of_le zero_lt_one hlam.1
    have hne : lam ≠ 0 := ne_of_gt hpos
    rw [zpow_neg, zpow_ofNat]
    field_simp [hne]
  rw [integral_congr hcongr]
  rw [integral_inv_of_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hL)]
  simp

theorem plateau_integral_3d {L : ℝ} (hL : 1 ≤ L) :
    ∫ lam in (1 : ℝ)..L, lam ^ 2 * (lam ^ (-1 : ℤ)) ^ 2 = L - 1 := by
  have hcongr : ∀ lam ∈ Set.uIcc (1 : ℝ) L,
      lam ^ 2 * (lam ^ (-1 : ℤ)) ^ 2 = (1 : ℝ) := by
    intro lam hlam
    rw [Set.uIcc_of_le hL] at hlam
    have hne : lam ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hlam.1)
    rw [zpow_neg, zpow_one]
    field_simp [hne]
  rw [integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- The Mellin transfer multiplier `m(ω) = (1/2 - iω) / (1/2 + iω)` of `H_{3/2} C`. -/
def mellinTransfer (ω : ℂ) : ℂ := ((1 / 2 : ℂ) - I * ω) / ((1 / 2 : ℂ) + I * ω)

/-- The inner Blaschke factor `B(ω) = (ω - i/2) / (ω + i/2)` in `H^∞(ℂ₊)`. -/
def blaschke (ω : ℂ) : ℂ := (ω - (1 / 2 : ℂ) * I) / (ω + (1 / 2 : ℂ) * I)

theorem blaschke_at_half_I : blaschke ((1 / 2 : ℂ) * I) = 0 := by
  unfold blaschke
  simp

theorem blaschke_at_three_halves_I : blaschke ((3 / 2 : ℂ) * I) = (1 / 2 : ℂ) := by
  unfold blaschke
  have hne : (3 / 2 : ℂ) * I + (1 / 2 : ℂ) * I ≠ 0 := by
    have : (3 / 2 : ℂ) * I + (1 / 2 : ℂ) * I = 2 * I := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero I_ne_zero
  rw [div_eq_iff hne]
  ring

/-- `B(ω)` is inner: `‖B(ω)‖ = 1` for every real frequency `ω ∈ ℝ`. -/
theorem blaschke_norm_on_real (ω : ℝ) : ‖blaschke (ω : ℂ)‖ = 1 := by
  unfold blaschke
  rw [norm_div]
  have hconj : starRingEnd ℂ ((ω : ℂ) + (1 / 2 : ℂ) * I) = (ω : ℂ) - (1 / 2 : ℂ) * I := by
    simp [sub_eq_add_neg, map_ofNat]
  have hnorm_eq : ‖(ω : ℂ) - (1 / 2 : ℂ) * I‖ = ‖(ω : ℂ) + (1 / 2 : ℂ) * I‖ := by
    rw [← hconj, Complex.norm_conj]
  have hne : ‖(ω : ℂ) + (1 / 2 : ℂ) * I‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h0
    have him := congr_arg Complex.im h0
    simp at him
  rw [hnorm_eq, div_self hne]

/-- `B(ω)` is bounded by `1` throughout the closed upper half-plane `Im(ω) ≥ 0`. -/
theorem blaschke_norm_le_one_of_im_nonneg {ω : ℂ} (hω : 0 ≤ ω.im) :
    ‖blaschke ω‖ ≤ 1 := by
  unfold blaschke
  have hden_ne : ω + (1 / 2 : ℂ) * I ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp at him
    linarith
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

/-- Exact pole cancellation: `mellinTransfer(ω) * blaschke(ω) = -1` away from `ω = ±i/2`. -/
theorem mellinTransfer_mul_blaschke {ω : ℂ}
    (h1 : (1 / 2 : ℂ) + I * ω ≠ 0) (h2 : ω + (1 / 2 : ℂ) * I ≠ 0) :
    mellinTransfer ω * blaschke ω = -1 := by
  unfold mellinTransfer blaschke
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h1 h2)]
  have hI2 : I ^ 2 = -1 := I_sq
  linear_combination ((1 / 2 : ℂ) * ω + (1 / 2 : ℂ) * ω) * hI2

/-- At imaginary points `ω = i u`, `blaschke (I * u) = (u - 1/2) / (u + 1/2)`. -/
theorem blaschke_I_mul (u : ℂ) (hu : u + 1 / 2 ≠ 0) :
    blaschke (I * u) = (u - 1 / 2) / (u + 1 / 2) := by
  unfold blaschke
  have hden : I * u + (1 / 2 : ℂ) * I ≠ 0 := by
    have : I * u + (1 / 2 : ℂ) * I = I * (u + 1 / 2) := by ring
    rw [this]
    exact mul_ne_zero I_ne_zero hu
  rw [div_eq_div_iff hden hu]
  ring

/-- Univariate Schwarz–Pick bound from the `(V1)` identity `⟨M_jz(3i/2), d_l⟩ = 0`:
    any Blaschke-factored `g(ω) = ((ω - 3i/2)/(ω + 3i/2)) h(ω)` with `‖h(i/2)‖ ≤ M`
    satisfies `‖g(i/2)‖ ≤ (1/2) M`. -/
theorem schwarz_pick_half_bound {M : ℝ}
    {g h : ℂ → ℂ}
    (hfac : ∀ ω, ω + (3 / 2 : ℂ) * I ≠ 0 → g ω = ((ω - (3 / 2 : ℂ) * I) / (ω + (3 / 2 : ℂ) * I)) * h ω)
    (hh : ‖h ((1 / 2 : ℂ) * I)‖ ≤ M) :
    ‖g ((1 / 2 : ℂ) * I)‖ ≤ (1 / 2) * M := by
  have hne : (1 / 2 : ℂ) * I + (3 / 2 : ℂ) * I ≠ 0 := by
    have : (1 / 2 : ℂ) * I + (3 / 2 : ℂ) * I = 2 * I := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero I_ne_zero
  rw [hfac _ hne, norm_mul]
  have hratio : ((1 / 2 : ℂ) * I - (3 / 2 : ℂ) * I) / ((1 / 2 : ℂ) * I + (3 / 2 : ℂ) * I) = (-1 / 2 : ℂ) := by
    rw [div_eq_iff hne]
    ring
  rw [hratio]
  have hnorm_half : ‖(-1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    have : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hnorm_half]
  nlinarith

/-- Coupled 3-channel ball-valued Schwarz–Pick bound under `(H4)` mutual orthogonality,
    `d_{jz} = -d_l`, `d_{sz} = -d_l / 2`, and `⟨M_{jz}(3i/2), d_l⟩ = 0`:
    if `F₂(ω) = ((ω - 3i/2)/(ω + 3i/2)) h₂(ω)` and the ball-valued bound
    `‖F₁(i/2)‖² + ‖h₂(i/2)‖² + ‖F₃(i/2)‖² ≤ 1` holds with
    `‖F₁(i/2)‖ = d / L`, `‖F₂(i/2)‖ = d / J`, `‖F₃(i/2)‖ = d / (2 S)` (`L, J, S > 0`),
    then `d² * (4 / J² + 1 / L² + 1 / (4 S²)) ≤ 1`, and in particular the univariate
    bound `d ≤ J / 2` is strictly unattained whenever `d > 0`. -/
theorem schwarz_pick_coupled_bound {d L J S : ℝ}
    (hd : 0 ≤ d) (hL : 0 < L) (hJ : 0 < J) (hS : 0 < S)
    {F₁ F₂ h₂ F₃ : ℂ → ℂ}
    (hfac : ∀ ω, ω + (3 / 2 : ℂ) * I ≠ 0 →
      F₂ ω = ((ω - (3 / 2 : ℂ) * I) / (ω + (3 / 2 : ℂ) * I)) * h₂ ω)
    (hball : ‖F₁ ((1 / 2 : ℂ) * I)‖ ^ 2 + ‖h₂ ((1 / 2 : ℂ) * I)‖ ^ 2 + ‖F₃ ((1 / 2 : ℂ) * I)‖ ^ 2 ≤ 1)
    (hv1 : ‖F₁ ((1 / 2 : ℂ) * I)‖ = d / L)
    (hv2 : ‖F₂ ((1 / 2 : ℂ) * I)‖ = d / J)
    (hv3 : ‖F₃ ((1 / 2 : ℂ) * I)‖ = d / (2 * S)) :
    d ^ 2 * (4 / J ^ 2 + 1 / L ^ 2 + 1 / (4 * S ^ 2)) ≤ 1 ∧
    (0 < d → d < J / 2) := by
  have hne : (1 / 2 : ℂ) * I + (3 / 2 : ℂ) * I ≠ 0 := by
    have : (1 / 2 : ℂ) * I + (3 / 2 : ℂ) * I = 2 * I := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero I_ne_zero
  have hratio : ((1 / 2 : ℂ) * I - (3 / 2 : ℂ) * I) / ((1 / 2 : ℂ) * I + (3 / 2 : ℂ) * I) = (-1 / 2 : ℂ) := by
    rw [div_eq_iff hne]
    ring
  have hnorm_half : ‖(-1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    have : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hh2 : ‖h₂ ((1 / 2 : ℂ) * I)‖ = 2 * (d / J) := by
    have h1 := congr_arg norm (hfac ((1 / 2 : ℂ) * I) hne)
    rw [norm_mul, hratio, hnorm_half, hv2] at h1
    linarith
  have hcoupled : d ^ 2 * (4 / J ^ 2 + 1 / L ^ 2 + 1 / (4 * S ^ 2)) ≤ 1 := by
    rw [hv1, hh2, hv3] at hball
    have hrew : (d / L) ^ 2 + (2 * (d / J)) ^ 2 + (d / (2 * S)) ^ 2 =
        d ^ 2 * (4 / J ^ 2 + 1 / L ^ 2 + 1 / (4 * S ^ 2)) := by
      have hL0 : L ≠ 0 := ne_of_gt hL
      have hJ0 : J ≠ 0 := ne_of_gt hJ
      have hS0 : S ≠ 0 := ne_of_gt hS
      field_simp [hL0, hJ0, hS0]
      ring
    linarith
  refine ⟨hcoupled, fun hd_pos => ?_⟩
  have hpos_extra : 0 < d ^ 2 * (1 / L ^ 2 + 1 / (4 * S ^ 2)) := by positivity
  have hstrict : d ^ 2 * (4 / J ^ 2) < 1 := by nlinarith
  have hsq_lt : d ^ 2 < (J / 2) ^ 2 := by
    have hJ2 : (0 : ℝ) < J ^ 2 := sq_pos_of_pos hJ
    have h1 : 4 * d ^ 2 < J ^ 2 := by
      have := (mul_lt_mul_iff_left₀ hJ2).mpr hstrict
      have hJ0 : J ≠ 0 := ne_of_gt hJ
      have heq : d ^ 2 * (4 / J ^ 2) * J ^ 2 = 4 * d ^ 2 := by field_simp [hJ0]
      linarith
    nlinarith
  nlinarith

/-! ### Generalized Inner Blaschke Basis `ϕ₀, ϕ₁, ϕ₂, ϕ₃` in `H^∞(ℂ₊)` -/

/-- Generalized inner Blaschke factor `B_α(ω) = (ω - iα) / (ω + iα)` for `α > 0`. -/
def blaschkeN (α : ℝ) (ω : ℂ) : ℂ := (ω - (α : ℂ) * I) / (ω + (α : ℂ) * I)

theorem blaschkeN_half_eq (ω : ℂ) : blaschkeN (1 / 2) ω = blaschke ω := by
  unfold blaschkeN blaschke
  push_cast
  rfl

theorem blaschkeN_at_alpha_I (α : ℝ) : blaschkeN α ((α : ℂ) * I) = 0 := by
  unfold blaschkeN
  simp

theorem blaschkeN_den_ne_zero_on_real {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    (ω : ℂ) + (α : ℂ) * I ≠ 0 := by
  intro h0
  have him := congr_arg Complex.im h0
  simp at him
  linarith

theorem blaschkeN_den_ne_zero_of_im_nonneg {α : ℝ} (hα : 0 < α) {ω : ℂ} (hω : 0 ≤ ω.im) :
    ω + (α : ℂ) * I ≠ 0 := by
  intro h0
  have him := congr_arg Complex.im h0
  simp at him
  linarith

/-- `B_α(ω)` is inner: `‖B_α(ω)‖ = 1` for every `ω ∈ ℝ` and `α > 0`. -/
theorem blaschkeN_norm_on_real {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    ‖blaschkeN α (ω : ℂ)‖ = 1 := by
  unfold blaschkeN
  rw [norm_div]
  have hconj : starRingEnd ℂ ((ω : ℂ) + (α : ℂ) * I) = (ω : ℂ) - (α : ℂ) * I := by
    simp [sub_eq_add_neg]
  have hnorm_eq : ‖(ω : ℂ) - (α : ℂ) * I‖ = ‖(ω : ℂ) + (α : ℂ) * I‖ := by
    rw [← hconj, Complex.norm_conj]
  have hne : ‖(ω : ℂ) + (α : ℂ) * I‖ ≠ 0 := norm_ne_zero_iff.mpr (blaschkeN_den_ne_zero_on_real hα ω)
  rw [hnorm_eq, div_self hne]

/-- `B_α(ω)` obeys `‖B_α(ω)‖ ≤ 1` throughout the closed upper half-plane `Im(ω) ≥ 0`. -/
theorem blaschkeN_norm_le_one_of_im_nonneg {α : ℝ} (hα : 0 < α) {ω : ℂ} (hω : 0 ≤ ω.im) :
    ‖blaschkeN α ω‖ ≤ 1 := by
  unfold blaschkeN
  have hden_ne : ω + (α : ℂ) * I ≠ 0 := blaschkeN_den_ne_zero_of_im_nonneg hα hω
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

/-- On `ℝ`, `star (B_α(ω)) = (ω + iα) / (ω - iα)`. -/
theorem blaschkeN_conj_on_real (α ω : ℝ) :
    starRingEnd ℂ (blaschkeN α (ω : ℂ)) = ((ω : ℂ) + (α : ℂ) * I) / ((ω : ℂ) - (α : ℂ) * I) := by
  unfold blaschkeN
  simp [sub_eq_add_neg]

/-- On `ℝ`, `star (B_α(ω)) * B_α(ω) = 1`. -/
theorem blaschkeN_conj_mul_self_on_real {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    starRingEnd ℂ (blaschkeN α (ω : ℂ)) * blaschkeN α (ω : ℂ) = 1 := by
  rw [blaschkeN_conj_on_real]
  unfold blaschkeN
  have hp : (ω : ℂ) + (α : ℂ) * I ≠ 0 := blaschkeN_den_ne_zero_on_real hα ω
  have hm : (ω : ℂ) - (α : ℂ) * I ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp at him
    linarith
  field_simp [hp, hm]

/-- At imaginary points `ω = i u`, `B_α(i u) = (u - α) / (u + α)`. -/
theorem blaschkeN_I_mul (α : ℝ) (u : ℂ) (hu : u + (α : ℂ) ≠ 0) :
    blaschkeN α (I * u) = (u - (α : ℂ)) / (u + (α : ℂ)) := by
  unfold blaschkeN
  have hden : I * u + (α : ℂ) * I ≠ 0 := by
    have : I * u + (α : ℂ) * I = I * (u + (α : ℂ)) := by ring
    rw [this]
    exact mul_ne_zero I_ne_zero hu
  rw [div_eq_div_iff hden hu]
  ring

/-- The inner Blaschke basis `ϕ₀ = 1`, `ϕ₁ = B_{1/2}`, `ϕ₂ = B_{1/2} B_{3/2}`, `ϕ₃ = B_{1/2} B_{3/2} B_{5/2}`. -/
def phi0 (_ : ℂ) : ℂ := 1
def phi1 (ω : ℂ) : ℂ := blaschkeN (1 / 2) ω
def phi2 (ω : ℂ) : ℂ := blaschkeN (1 / 2) ω * blaschkeN (3 / 2) ω
def phi3 (ω : ℂ) : ℂ := blaschkeN (1 / 2) ω * blaschkeN (3 / 2) ω * blaschkeN (5 / 2) ω

theorem phi1_at_half_I : phi1 ((1 / 2 : ℂ) * I) = 0 := by
  unfold phi1
  simpa using blaschkeN_at_alpha_I (1 / 2)

theorem phi2_at_half_I : phi2 ((1 / 2 : ℂ) * I) = 0 := by
  unfold phi2
  rw [show blaschkeN (1 / 2) ((1 / 2 : ℂ) * I) = 0 from phi1_at_half_I, zero_mul]

theorem phi3_at_half_I : phi3 ((1 / 2 : ℂ) * I) = 0 := by
  unfold phi3
  rw [show blaschkeN (1 / 2) ((1 / 2 : ℂ) * I) = 0 from phi1_at_half_I, zero_mul, zero_mul]

theorem phi_norm_le_one_of_im_nonneg {ω : ℂ} (hω : 0 ≤ ω.im) :
    ‖phi0 ω‖ ≤ 1 ∧ ‖phi1 ω‖ ≤ 1 ∧ ‖phi2 ω‖ ≤ 1 ∧ ‖phi3 ω‖ ≤ 1 := by
  have h1 : ‖blaschkeN (1 / 2) ω‖ ≤ 1 := blaschkeN_norm_le_one_of_im_nonneg (by norm_num) hω
  have h2 : ‖blaschkeN (3 / 2) ω‖ ≤ 1 := blaschkeN_norm_le_one_of_im_nonneg (by norm_num) hω
  have h3 : ‖blaschkeN (5 / 2) ω‖ ≤ 1 := blaschkeN_norm_le_one_of_im_nonneg (by norm_num) hω
  refine ⟨by simp [phi0], h1, ?_, ?_⟩
  · unfold phi2; rw [norm_mul]
    calc ‖blaschkeN (1 / 2) ω‖ * ‖blaschkeN (3 / 2) ω‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · unfold phi3; rw [norm_mul, norm_mul]
    have h12 : ‖blaschkeN (1 / 2) ω‖ * ‖blaschkeN (3 / 2) ω‖ ≤ 1 := by
      calc ‖blaschkeN (1 / 2) ω‖ * ‖blaschkeN (3 / 2) ω‖ ≤ 1 * 1 :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖blaschkeN (1 / 2) ω‖ * ‖blaschkeN (3 / 2) ω‖ * ‖blaschkeN (5 / 2) ω‖ ≤ 1 * 1 :=
          mul_le_mul h12 h3 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

end PC12940
