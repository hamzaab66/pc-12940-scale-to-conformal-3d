import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Complex.Basic

/-!
# Downstream 2+1D Obstructions in Sections 2, 5, 6, and 7

We formalize the four independent downstream breakdowns that occur in 2+1D (`d = 3`)
even if the Section 4 scalar tail `d_l = 0` were supplied by an external argument:

1. **Section 2 & Section 5 (`C:canonical-Pi`) — Parity-odd 2+1D two-point obstruction**
2. **Section 5 (`C:low-energy`) — Degradation of the universal low-energy bound**
3. **Section 6 (`E:accessible-scalar`) — 2+1D continuous-spin massless little group**
4. **Section 7 (`P:interpolation`) — Length-four (`q = 4`) interpolation step unavailable in 2+1D**
   (four vectors in `ℝ^{1,2}` are never independent, and a universal `4 × 4` determinant syzygy holds on all of `ℝ³`)
-/

noncomputable section

open Real Complex Matrix BigOperators Finset intervalIntegral

namespace PC12940

/-! ### 1. Parity-Odd 2+1D Two-Point Function Obstruction (Sections 2 & 5) -/

/-- 3D Levi-Civita symbol `ε_{ijk}` on `Fin 3`. -/
def eps3 (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

/-- Parity-odd momentum-space two-point tensor `W^odd_{μν}(p) = i c̃ ∑_ρ ε_{μνρ} p_ρ`. -/
def W_odd (c_tilde : ℝ) (p : Fin 3 → ℝ) (μ ν : Fin 3) : ℂ :=
  Complex.I * (c_tilde : ℂ) * ∑ ρ : Fin 3, ((eps3 μ ν ρ * p ρ : ℝ) : ℂ)

/-- Exact conservation `∑_μ p_μ W^odd_{μν}(p) = 0` for all `p ∈ ℝ³` and `ν : Fin 3`. -/
theorem W_odd_conserved (c_tilde : ℝ) (p : Fin 3 → ℝ) (ν : Fin 3) :
    ∑ μ : Fin 3, (p μ : ℂ) * W_odd c_tilde p μ ν = 0 := by
  fin_cases ν <;>
    simp [W_odd, eps3, Fin.sum_univ_three] <;> ring

/-- Exact Wightman positivity at rest `p = (M, 0, 0)` (`M ≥ 0`) for the combined
    spatial 2×2 block `[[c_J M, i c̃ M], [-i c̃ M, c_J M]]` whenever `|c̃| ≤ c_J`. -/
theorem W_rest_spatial_posSemidef {c_J c_tilde M : ℝ} (hM : 0 ≤ M) (hbound : |c_tilde| ≤ c_J)
    (x₁ x₂ : ℂ) :
    0 ≤ (starRingEnd ℂ x₁ * ((c_J * M : ℝ) : ℂ) * x₁ +
         starRingEnd ℂ x₁ * (Complex.I * ((c_tilde * M : ℝ) : ℂ)) * x₂ +
         starRingEnd ℂ x₂ * (-Complex.I * ((c_tilde * M : ℝ) : ℂ)) * x₁ +
         starRingEnd ℂ x₂ * ((c_J * M : ℝ) : ℂ) * x₂).re := by
  have h1 : -c_J ≤ c_tilde := neg_le_of_abs_le hbound
  have h2 : c_tilde ≤ c_J := le_of_abs_le hbound
  have hsq1 : 0 ≤ (x₁.re - x₂.im) ^ 2 + (x₁.im + x₂.re) ^ 2 := by positivity
  have hsq2 : 0 ≤ (x₁.re + x₂.im) ^ 2 + (x₁.im - x₂.re) ^ 2 := by positivity
  have hcomb :
      0 ≤ M * (((c_J + c_tilde) / 2) * ((x₁.re - x₂.im) ^ 2 + (x₁.im + x₂.re) ^ 2) +
               ((c_J - c_tilde) / 2) * ((x₁.re + x₂.im) ^ 2 + (x₁.im - x₂.re) ^ 2)) := by
    apply mul_nonneg hM
    apply add_nonneg
    · exact mul_nonneg (by linarith) hsq1
    · exact mul_nonneg (by linarith) hsq2
  have heq :
      (starRingEnd ℂ x₁ * ((c_J * M : ℝ) : ℂ) * x₁ +
       starRingEnd ℂ x₁ * (Complex.I * ((c_tilde * M : ℝ) : ℂ)) * x₂ +
       starRingEnd ℂ x₂ * (-Complex.I * ((c_tilde * M : ℝ) : ℂ)) * x₁ +
       starRingEnd ℂ x₂ * ((c_J * M : ℝ) : ℂ) * x₂).re =
      M * (((c_J + c_tilde) / 2) * ((x₁.re - x₂.im) ^ 2 + (x₁.im + x₂.re) ^ 2) +
           ((c_J - c_tilde) / 2) * ((x₁.re + x₂.im) ^ 2 + (x₁.im - x₂.re) ^ 2)) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im]
    ring
  rw [heq]
  exact hcomb

/-- Position-space Euclidean two-point kernels for a `Δ = 2` vector in `ℝ³`:
    conformal `F_even(x)_{ij} = (δ_{ij} - 2 x_i x_j / r²) / r⁴` vs
    parity-odd `F_odd(x)_{ij} = (∑_k ε_{ijk} x_k) / r⁵`. -/
def F_even (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  let r2 := ∑ k : Fin 3, (x k) ^ 2
  ((if i = j then (1 : ℝ) else 0) - 2 * x i * x j / r2) / r2 ^ 2

def F_odd (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  let r2 := ∑ k : Fin 3, (x k) ^ 2
  (∑ k : Fin 3, eps3 i j k * x k) / (r2 ^ 2 * Real.sqrt r2)

/-- Exact finite SCT transformation at witness `x = (1, 0, 0)`, `a = (0, 1, 0)`:
    `Ω = 2`, `y = (1/2, 1/2, 0)`, `R = [[0, -1, 0], [1, 0, 0], [0, 0, 1]] ∈ SO(3)`. -/
def sct_R : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
def sct_x : Fin 3 → ℝ := ![1, 0, 0]
def sct_y : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

theorem sct_R_orthogonal : sct_R.transpose * sct_R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sct_R, Matrix.mul_apply, Fin.sum_univ_three]

theorem sct_R_det : sct_R.det = 1 := by
  simp [sct_R, Matrix.det_fin_three]

theorem F_even_sct_covariant (i j : Fin 3) :
    F_even sct_y i j = (2 : ℝ) ^ 2 * ∑ k : Fin 3, sct_R i k * F_even sct_x k j := by
  fin_cases i <;> fin_cases j <;>
    simp [F_even, sct_R, sct_x, sct_y, Fin.sum_univ_three] <;> norm_num

theorem F_odd_sct_violated :
    F_odd sct_y 2 0 ≠ (2 : ℝ) ^ 2 * ∑ k : Fin 3, sct_R 2 k * F_odd sct_x k 0 := by
  have hrhs : (2 : ℝ) ^ 2 * ∑ k : Fin 3, sct_R 2 k * F_odd sct_x k 0 = 0 := by
    simp [F_odd, eps3, sct_R, sct_x, Fin.sum_univ_three]
  rw [hrhs]
  have hlhs : F_odd sct_y 2 0 = (1 / 2 : ℝ) / ((1 / 2 : ℝ) ^ 2 * Real.sqrt (1 / 2)) := by
    simp [F_odd, eps3, sct_y, Fin.sum_univ_three]
    norm_num
  rw [hlhs]
  apply div_ne_zero
  · norm_num
  · positivity

/-- Exact boundary-term obstruction in Section 5 (`C:canonical-Pi`):
    for `u(M) = (1 - M²)²` (`u'(0) = 0`, Neumann) and `v(M) = M(1 - M)²` (`v(0) = 0`, Dirichlet),
    `∫₀¹ (u (-v'') - (-u'') v) dM = u(0) v'(0) = 1 ≠ 0`. -/
theorem canonical_K_boundary_obstruction :
    let u : ℝ → ℝ := fun M => (1 - M ^ 2) ^ 2
    let u'' : ℝ → ℝ := fun M => 12 * M ^ 2 - 4
    let v : ℝ → ℝ := fun M => M * (1 - M) ^ 2
    let v'' : ℝ → ℝ := fun M => 6 * M - 4
    (∫ M in (0 : ℝ)..1, (u M * (-v'' M) - (-u'' M) * v M)) = 1 := by
  intro u u'' v v''
  -- Expand the exact Wronskian antiderivative F(M) = u'(M)v(M) - u(M)v'(M) explicitly as a polynomial:
  -- u'(M)v(M) = 4M(M²-1) * M(1-M)² = 4M⁶ - 8M⁵ + 8M³ - 4M²
  -- u(M)v'(M) = (1-2M²+M⁴)(3M²-4M+1) = 3M⁶ - 4M⁵ - 5M⁴ + 8M³ + M² - 4M + 1
  -- F(M) = M⁶ - 4M⁵ + 5M⁴ - 5M² + 4M - 1
  let F : ℝ → ℝ := fun M => M ^ 6 - 4 * M ^ 5 + 5 * M ^ 4 - 5 * M ^ 2 + 4 * M - 1
  have hderiv : ∀ M ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (u M * (-v'' M) - (-u'' M) * v M) M := by
    intro M _
    have h6 := hasDerivAt_pow 6 M
    have h5 := (hasDerivAt_pow 5 M).const_mul (4 : ℝ)
    have h4 := (hasDerivAt_pow 4 M).const_mul (5 : ℝ)
    have h2 := (hasDerivAt_pow 2 M).const_mul (5 : ℝ)
    have h1 := (hasDerivAt_id M).const_mul (4 : ℝ)
    have h0 := hasDerivAt_const M (1 : ℝ)
    have hF := ((((h6.sub h5).add h4).sub h2).add h1).sub h0
    convert hF using 1
    simp only [u, u'', v, v'']
    ring
  have hcont : Continuous (fun M : ℝ => u M * (-v'' M) - (-u'' M) * v M) := by
    simp only [u, u'', v, v'']; fun_prop
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  norm_num [F]

/-! ### 2. Section 5 (`C:low-energy`) Breakdown in 2+1D -/

theorem low_energy_radial_4d {Λ : ℝ} :
    ∫ r in (0 : ℝ)..Λ, r = (1 / 2) * Λ ^ 2 := by
  have h := integral_id (a := (0 : ℝ)) (b := Λ)
  rw [h]
  ring

theorem low_energy_radial_3d {Λ : ℝ} :
    ∫ _r in (0 : ℝ)..Λ, (1 : ℝ) = Λ := by
  simp

theorem low_energy_3d_diverges {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    R * Real.sqrt (N / R) = Real.sqrt (N * R) := by
  rw [Real.sqrt_div (le_of_lt hN), Real.sqrt_mul (le_of_lt hN)]
  have hsR : Real.sqrt R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hR)
  field_simp [hsR]
  rw [Real.sq_sqrt (le_of_lt hR)]

/-- For any 2+1D scalar primary of dimension `Δ < 1` (e.g., 3D free scalar `Δ = 1/2`
    or 3D Ising spin `σ` with `Δ ≈ 0.518`), `R · R^{-Δ} = R^{1-Δ} > 1` for `R > 1`. -/
theorem scalar_sublinear_rpow_grows {Δ R : ℝ} (hR : 1 < R) (hΔ : Δ < 1) :
    1 < R * R ^ (-Δ) := by
  have hRpos : 0 < R := lt_trans zero_lt_one hR
  have h1 : R * R ^ (-Δ) = R ^ (1 - Δ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one R]
    rw [← Real.rpow_add hRpos, sub_eq_add_neg]
  rw [h1]
  exact Real.one_lt_rpow hR (by linarith)

/-! ### 3. Section 6 (`E:accessible-scalar`) — 2+1D Massless Little Group `ℝ` -/

def eta3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
def K1_gen : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
def K2_gen : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
def J_gen  : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def W_gen  : Matrix (Fin 3) (Fin 3) ℝ := J_gen - K2_gen

theorem K1_in_so12 : K1_gen.transpose * eta3 + eta3 * K1_gen = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [K1_gen, eta3, Matrix.mul_apply, Fin.sum_univ_three]

theorem W_in_so12 : W_gen.transpose * eta3 + eta3 * W_gen = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W_gen, J_gen, K2_gen, eta3, Matrix.mul_apply, Fin.sum_univ_three]

theorem W_ne_zero : W_gen ≠ 0 := by
  intro h
  have h02 := congr_fun (congr_fun h 0) 2
  simp [W_gen, J_gen, K2_gen] at h02

/-- `W = J - K₂` stabilizes the null momentum `p = (1, 1, 0)`. -/
theorem W_stabilizes_null_momentum :
    W_gen.mulVec ![1, 1, 0] = 0 := by
  ext i; fin_cases i <;>
    simp [W_gen, J_gen, K2_gen, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Longitudinal boost `K₁` rescales `W`: `[K₁, W] = +W` (continuous-spin scaling algebra). -/
theorem K1_comm_W :
    K1_gen * W_gen - W_gen * K1_gen = W_gen := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [K1_gen, W_gen, J_gen, K2_gen]

/-! ### 4. Section 7 (`P:interpolation`) — Universal `q = 4` Determinant Syzygy in `ℝ³` -/

/-- Minkowski inner product on `ℝ³`: `⟨u, v⟩ = u₀ v₀ - u₁ v₁ - u₂ v₂`. -/
def mink3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 - u 1 * v 1 - u 2 * v 2

def syzU (e : Fin 4 → Fin 3 → ℝ) (j : Fin 4) : Fin 4 → ℝ :=
  ![0, 4 * e j 0, -4 * e j 1, -4 * e j 2]

def syzV (y : Fin 4 → Fin 3 → ℝ) (j : Fin 4) : Fin 4 → ℝ :=
  ![1, 2 * y j 0, -2 * y j 1, -2 * y j 2]

def syzCoeff (e y : Fin 4 → Fin 3 → ℝ) (I : Finset (Fin 4)) : ℝ :=
  ((-1 : ℝ) ^ I.card) * (Matrix.of fun j : Fin 4 => if j ∈ I then syzV y j else syzU e j).det

theorem syzCoeff_empty (e y : Fin 4 → Fin 3 → ℝ) :
    syzCoeff e y ∅ = 0 := by
  unfold syzCoeff
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty, ↓reduceIte]
  apply Matrix.det_eq_zero_of_column_eq_zero (0 : Fin 4)
  intro j
  simp [syzU]

def interpFactor (e y : Fin 4 → Fin 3 → ℝ) (j : Fin 4) (b : Fin 3 → ℝ) : ℝ :=
  (4 * mink3 b (e j)) / (1 + 2 * mink3 b (y j))

/-- Multilinearity expansion of `det(row j = u_j - g_j v_j)` over all 16 subsets `I ⊆ Fin 4`. -/
theorem det_sub_expansion (u v : Fin 4 → Fin 4 → ℝ) (g : Fin 4 → ℝ) :
    (Matrix.of fun j : Fin 4 => u j - g j • v j).det =
      ∑ I : Finset (Fin 4),
        ((-1 : ℝ) ^ I.card) *
        (Matrix.of fun j : Fin 4 => if j ∈ I then v j else u j).det *
        ∏ j ∈ I, g j := by
  have hdet_eq : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ),
      A.det = ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin 4, A j (σ j) := by
    intro A
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  rw [hdet_eq]
  simp only [Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hprod : ∀ σ : Equiv.Perm (Fin 4),
      (∏ j : Fin 4, (u j (σ j) - g j * v j (σ j))) =
      ∑ I : Finset (Fin 4),
        ((-1 : ℝ) ^ I.card) * (∏ j ∈ I, g j) *
        (∏ j : Fin 4, if j ∈ I then v j (σ j) else u j (σ j)) := by
    intro σ
    have h1 : ∀ j : Fin 4, u j (σ j) - g j * v j (σ j) = (-g j * v j (σ j)) + u j (σ j) := by
      intro j; ring
    simp_rw [h1, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro I _
    have hsplit : (∏ j : Fin 4, if j ∈ I then v j (σ j) else u j (σ j)) =
        (∏ j ∈ I, v j (σ j)) * (∏ j ∈ Finset.univ \ I, u j (σ j)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
      congr 1
      · apply Finset.prod_congr
        · ext j; simp
        · intro j hj; simp [hj]
      · apply Finset.prod_congr
        · ext j; simp
        · intro j hj
          have hnot : j ∉ I := (Finset.mem_sdiff.mp hj).2
          rw [if_neg hnot]
    rw [hsplit]
    have hneg : (∏ j ∈ I, (-g j * v j (σ j))) =
        ((-1 : ℝ) ^ I.card) * (∏ j ∈ I, g j) * (∏ j ∈ I, v j (σ j)) := by
      have : ∀ j ∈ I, -g j * v j (σ j) = (-1 : ℝ) * (g j * v j (σ j)) := fun _ _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_mul_distrib, mul_assoc]
    rw [hneg]
    ring
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [hdet_eq]
  simp only [Matrix.of_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  have hite : (∏ x : Fin 4, (if x ∈ I then v x else u x) (σ x)) =
      ∏ j : Fin 4, if j ∈ I then v j (σ j) else u j (σ j) :=
    Finset.prod_congr rfl fun j _ => by split_ifs <;> rfl
  rw [hite]
  ring

/-- **Theorem 8 (Universal `q = 4` determinant syzygy on all of `ℝ³`):**
    For ANY `e₁,…,e₄, y₁,…,y₄ ∈ ℝ³` and ANY `b ∈ ℝ³` where denominators are nonzero,
    `∑_{I ⊆ Fin 4} syzCoeff e y I * ∏_{j ∈ I} interpFactor e y j b = 0`. -/
theorem null_interpolation_q4_3d_syzygy
    (e y : Fin 4 → Fin 3 → ℝ) (b : Fin 3 → ℝ)
    (hden : ∀ j : Fin 4, 1 + 2 * mink3 b (y j) ≠ 0) :
    ∑ I : Finset (Fin 4),
      syzCoeff e y I * (∏ j ∈ I, interpFactor e y j b) = 0 := by
  let g : Fin 4 → ℝ := fun j => interpFactor e y j b
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j => syzU e j - g j • syzV y j
  have hM_eq : M.det = ∑ I : Finset (Fin 4), syzCoeff e y I * (∏ j ∈ I, g j) := by
    simpa [M, syzCoeff] using det_sub_expansion (syzU e) (syzV y) g
  rw [← hM_eq]
  let bt : Fin 4 → ℝ := ![1, b 0, b 1, b 2]
  have hbt_ne : bt ≠ 0 := by
    intro h0
    have h := congr_fun h0 0
    simp [bt] at h
  have hmul : M.mulVec bt = 0 := by
    ext j
    have hj := hden j
    have hg : g j * (1 + 2 * mink3 b (y j)) = 4 * mink3 b (e j) := div_mul_cancel₀ _ hj
    simp only [mink3] at hg
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four, syzU, syzV, bt]
    linarith
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨bt, hbt_ne, hmul⟩

/-- Non-triviality of the syzygy: for the non-coplanar standard simplex
    `y = ((0,0,0), (1,0,0), (0,1,0), (0,0,1))`, the top coefficient `c_{univ} = 8 ≠ 0`. -/
theorem syzCoeff_univ_ne_zero_simplex (e : Fin 4 → Fin 3 → ℝ) :
    let y : Fin 4 → Fin 3 → ℝ := ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
    syzCoeff e y Finset.univ = 8 := by
  intro y
  unfold syzCoeff
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  rw [hcard]
  let T : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 1, 2, 0, 0; 1, 0, -2, 0; 1, 0, 0, -2]
  have hmat : (Matrix.of fun j : Fin 4 => if j ∈ (Finset.univ : Finset (Fin 4)) then syzV y j else syzU e j) = T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [syzV, y, T]
  rw [hmat, ← Matrix.det_transpose]
  have hut : T.transpose.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [T]
  have hdet : T.transpose.det = 8 := by
    rw [Matrix.det_of_upperTriangular hut]
    simp [Fin.prod_univ_four, T]
    norm_num
  rw [hdet]
  norm_num

end PC12940
