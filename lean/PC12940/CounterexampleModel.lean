import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PC12940.CelestialMeasure
import PC12940.HankelTransfer

/-!
# Single-Measure Four-Fiber Commuting POVM Counterexample to Section 4 `(l) + (V1) + (V2)`

We formalize the explicit, closed-form, finite-dimensional-multiplicity, unitary,
parity-covariant, exact-isometry (`ker κ = 0`), single commuting POVM counterexample
for Theorem 4 in `solution.md`.

## Hilbert Space and Single Commuting POVM `μ`
The internal Hilbert space is `H = L²(ℝ₊, dλ; K)` with `h = κ = λ² · 1_H` and a
**finite-dimensional** multiplicity space decomposing into four orthogonal fibers:
  `K = K_{c+} ⊕ K_{c-} ⊕ K_{s+} ⊕ K_{s-}`,
with dimensions `17 + 17 + 12 + 12 = 58`:
* `K_{c+}` carries the block-diagonal Hermitian Gram matrix `Gp_e ⊕ Gp_o ⊕ (1/2) ⊕ (1/2) Qmat`
  (6 even core + 6 odd core + 1 auxiliary `e_⊥` + 4 auxiliary `a₀..a₃`);
* `K_{c-}` carries `Gm_e ⊕ Gm_o ⊕ (1/2) ⊕ (1/2) Qmat`;
* `K_{s+}` and `K_{s-}` each carry the same 12×12 Hermitian Gram matrix `Gs`.

A **single commuting positive operator-valued measure `μ`** acts on each fiber
`f ∈ {c+, c-, s+, s-}` as the scalar average against the fiber probability density
`p_f(w) dw` (proved non-negative with exact moments `(m₀, m₁, m₂) = (1, 0, 1)` on every
fiber in `CelestialMeasure.lean`) times the identity on `K_f`:
  `(μ(g) ψ)_f(λ) = (∫_ℝ g(λ w) p_f(w) dw) ψ_f(λ)`.
This measure is **not** claimed to be projection-valued; it satisfies the exact operator
identities `μ(ℝ) = 1`, `∫ z μ(dz) = 0`, `κ = ∫ z² μ(dz) = λ² · 1 = h`, dilation covariance,
and unitary spatial-parity covariance (`P` acts by `+1` on even blocks and `-1` on odd blocks
in `K_{c±}`, and swaps `K_{s+} ↔ K_{s-}`, matching `p_{c±}(-w) = p_{c±}(w)` and
`p_{s±}(-w) = p_{s∓}(w)`).

## Formally Certified Properties (zero `sorry`, zero warnings, standard axioms only)
1. **Strict positive definiteness (`Gp_e_posDef`, `Gm_e_posDef`, `Gp_o_posDef`, `Gm_o_posDef`,
   `Gs_posDef`, `Qmat_posDef`):** All six constant rational/Gaussian-rational fiber Gram blocks
   are strictly positive definite (`Matrix.PosDef`), certified via exact Gershgorin diagonal
   dominance (and 1-step Schur complement on pivot `1/4` for `Gp_e`, `Gm_e`, `Gs`).
2. **Unitary parity covariance (`parity_preserves_fibers_and_totalIP`, `channel_parity`):**
   The parity involution `P` preserves the total Hilbert-space inner product on `K`, fixes
   `K_{c±}`, swaps `K_{s+} ↔ K_{s-}`, and acts on `{l, j_z, j_1, s_z, s_{z1}}` with signs
   `(+, +, -, +, -)`.
3. **Exact two-point isometry and mutual orthogonality on `ℝ`
   (`exact_isometry_and_orthogonality_on_R`):** For EVERY `ω ∈ ℝ` and ALL 25 channel pairs
   `(a, b)`, `⟨M_a(ω), M_b(ω)⟩_K = c_a δ_{ab}` with `c_l = 12005`, `c_{jz} = c_{j1} = 80000`,
   `c_{sz} = c_{sz1} = 20000`.
4. **Causality and non-vanishing tail (`local_cV_causal`, `local_cT_causal`, `tail_relations`,
   `tail_dl_norm_sq`):** All five channel vectors lie in `H^∞(ℂ₊; K)` (built from the inner
   Blaschke basis `ϕ₀, ϕ₁, ϕ₂, ϕ₃`); `c_V = l + j_z` and `c_T = (1/2) l + s_z` cancel the
   `ω = i/2` Hankel pole identically; and `d_l = M_l(i/2) = -2 e₀ ≠ 0` has `‖d_l‖² = 4 > 0`,
   `d_{jz} = -d_l`, `d_{sz} = -(1/2) d_l`.
5. **Exact fiber-to-Mellin consistency and ALL 12 `(l), (V1), (V2)` Mellin dispersion
   identities (`F_model_eq_four_fiber_pairing`, `dispersion_l`, `dispersion_V1`,
   `dispersion_V2`, `reduced_V_implies_unreduced`):** The exact 4-fiber POVM matrix elements
   equal `F_model_num` identically, and all 12 Mellin dispersion equations of `(l)`, `(V1)`,
   and `(V2)` across all 4 parity sectors `(s₁, s₂) ∈ {0, 1}²` vanish identically over `ℂ`
   (and algebraically imply the full unreduced 2nd-order spin-1 equation `D:two-horizon`).
   Spin-2 `(T1), (T2)` equations are **not** asserted or enforced by this model.
-/

noncomputable section

open Real Complex Matrix BigOperators Finset
open scoped ComplexOrder

namespace PC12940

/-! ### 0. Fast Tuple Accessors with `@[simp]` Reduction -/

def vec4 {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

@[simp] lemma vec4_0 {α : Type*} (a0 a1 a2 a3 : α) : vec4 a0 a1 a2 a3 0 = a0 := rfl
@[simp] lemma vec4_1 {α : Type*} (a0 a1 a2 a3 : α) : vec4 a0 a1 a2 a3 1 = a1 := rfl
@[simp] lemma vec4_2 {α : Type*} (a0 a1 a2 a3 : α) : vec4 a0 a1 a2 a3 2 = a2 := rfl
@[simp] lemma vec4_3 {α : Type*} (a0 a1 a2 a3 : α) : vec4 a0 a1 a2 a3 3 = a3 := rfl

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

def vec12 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : Fin 12 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5
  | ⟨6, _⟩ => a6
  | ⟨7, _⟩ => a7
  | ⟨8, _⟩ => a8
  | ⟨9, _⟩ => a9
  | ⟨10, _⟩ => a10
  | ⟨11, _⟩ => a11

@[simp] lemma vec12_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 0 = a0 := rfl
@[simp] lemma vec12_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 1 = a1 := rfl
@[simp] lemma vec12_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 2 = a2 := rfl
@[simp] lemma vec12_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 3 = a3 := rfl
@[simp] lemma vec12_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4 = a4 := rfl
@[simp] lemma vec12_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5 = a5 := rfl
@[simp] lemma vec12_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6 = a6 := rfl
@[simp] lemma vec12_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7 = a7 := rfl
@[simp] lemma vec12_8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 8 = a8 := rfl
@[simp] lemma vec12_9 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 9 = a9 := rfl
@[simp] lemma vec12_10 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 10 = a10 := rfl
@[simp] lemma vec12_11 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : vec12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 11 = a11 := rfl

private lemma sum_univ_eleven {M : Type*} [AddCommMonoid M] (f : Fin 11 → M) :
    ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, add_assoc]

private lemma sum_univ_twelve {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, add_assoc]

/-! ### 1. Generic Strict Diagonal Dominance & 1-Step Schur Complement `PosDef` Lemmas -/

private lemma re_conj_mul_lower_bound (a s b : ℂ) :
    -(1 / 2 : ℝ) * ‖s‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ (starRingEnd ℂ a * s * b).re := by
  have h1 : -(starRingEnd ℂ a * s * b).re ≤ ‖starRingEnd ℂ a * s * b‖ := by
    have := Complex.abs_re_le_norm (starRingEnd ℂ a * s * b)
    linarith [neg_le_abs (starRingEnd ℂ a * s * b).re]
  have h2 : ‖starRingEnd ℂ a * s * b‖ = ‖a‖ * ‖s‖ * ‖b‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
  have h3 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ ‖s‖ := norm_nonneg s
  nlinarith

/-- Any Hermitian `n × n` complex matrix satisfying strict Gershgorin diagonal dominance is
    strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_of_strictDiagDom {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hH : M.IsHermitian)
    (hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ < (M i i).re) :
    M.PosDef := by
  refine ⟨hH, fun x hx => ?_⟩
  have hre : (star x ⬝ᵥ M.mulVec x).re =
      ∑ i : Fin n, ∑ j : Fin n, (starRingEnd ℂ (x i) * M i j * x j).re := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_def, Finset.mul_sum,
      Complex.re_sum, mul_assoc]
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, (starRingEnd ℂ (x i) * M i j * x j).re) =
        (M i i).re * ‖x i‖ ^ 2 +
        ∑ j ∈ Finset.univ.erase i, (starRingEnd ℂ (x i) * M i j * x j).re := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    have hprod : starRingEnd ℂ (x i) * M i i * x i = M i i * ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
      have hns : starRingEnd ℂ (x i) * x i = ((Complex.normSq (x i) : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [Complex.sq_norm]
      calc starRingEnd ℂ (x i) * M i i * x i = M i i * (starRingEnd ℂ (x i) * x i) := by ring
        _ = M i i * ((Complex.normSq (x i) : ℝ) : ℂ) := by rw [hns]
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hbound_off :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (starRingEnd ℂ (x i) * M i j * x j).re ≥
      -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖x i‖ ^ 2) := by
    have hstep1 :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (starRingEnd ℂ (x i) * M i j * x j).re ≥
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (-(1 / 2 : ℝ) * ‖M i j‖ * (‖x i‖ ^ 2 + ‖x j‖ ^ 2)) := by
      gcongr with i _ j _
      exact re_conj_mul_lower_bound (x i) (M i j) (x j)
    have hsym : ∀ i j : Fin n, ‖M j i‖ = ‖M i j‖ := by
      intro i j
      have hij := congr_fun (congr_fun hH j) i
      simp only [Matrix.conjTranspose_apply, star_def] at hij
      rw [← hij, Complex.norm_conj]
    have hswap :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖x j‖ ^ 2 =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖x i‖ ^ 2 := by
      have hrewrite : ∀ f : Fin n → Fin n → ℝ,
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := by
        intro f
        congr 1; ext i
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj)]
      rw [hrewrite, hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h), hsym]
    have hsimp :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (-(1 / 2 : ℝ) * ‖M i j‖ * (‖x i‖ ^ 2 + ‖x j‖ ^ 2)) =
        -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖x i‖ ^ 2) := by
      have hexp : ∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, (-(1 / 2 : ℝ) * ‖M i j‖ * (‖x i‖ ^ 2 + ‖x j‖ ^ 2)) =
          -(1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖x i‖ ^ 2) +
          -(1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖x j‖ ^ 2) := by
        intro i
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
      have hfactor : ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖x i‖ ^ 2 =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖x i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      rw [hfactor]; ring
    linarith
  have hquad_ge : (star x ⬝ᵥ M.mulVec x).re ≥
      ∑ i : Fin n, ((M i i).re - ∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖x i‖ ^ 2 := by
    rw [hre]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have : ∑ i : Fin n, ((M i i).re - ∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖x i‖ ^ 2 =
        (∑ i : Fin n, (M i i).re * ‖x i‖ ^ 2) -
        (∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖x i‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hpos_re : 0 < (star x ⬝ᵥ M.mulVec x).re := by
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hx (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hsum_pos : 0 < ∑ i : Fin n, ((M i i).re - ∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖x i‖ ^ 2 := by
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (by linarith [hdom i]) (sq_nonneg _)
      · exact ⟨i₀, Finset.mem_univ i₀,
          mul_pos (by linarith [hdom i₀]) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
    linarith
  have him0 : (star x ⬝ᵥ M.mulVec x).im = 0 := by
    have hself : starRingEnd ℂ (star x ⬝ᵥ M.mulVec x) = star x ⬝ᵥ M.mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_def, map_sum, map_mul,
        Complex.conj_conj, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : starRingEnd ℂ (M j i) = M i j := by
        simpa [Matrix.conjTranspose_apply, star_def] using congr_fun (congr_fun hH i) j
      rw [hij]; ring
    have := congr_arg Complex.im hself
    simp at this
    linarith
  rw [Complex.lt_def]
  exact ⟨by simpa using hpos_re, by simpa using him0.symm⟩

/-- 1-step Schur complement on index `0` combined with strict Gershgorin diagonal dominance
    on the `n × n` Schur complement `S` certifies `M.PosDef` for `(n + 1) × (n + 1)` Hermitian `M`. -/
theorem posDef_of_schur_strictDiagDom {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hH : M.IsHermitian)
    (h0_im : (M 0 0).im = 0)
    (h0_pos : 0 < (M 0 0).re)
    (hdom : ∀ i : Fin n,
      let S : Matrix (Fin n) (Fin n) ℂ :=
        Matrix.of fun a b => M a.succ b.succ - M a.succ 0 * M 0 b.succ / M 0 0
      ∑ j ∈ Finset.univ.erase i, ‖S i j‖ < (S i i).re) :
    M.PosDef := by
  let S : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun a b => M a.succ b.succ - M a.succ 0 * M 0 b.succ / M 0 0
  have hM00_real : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl (by simpa using h0_im)
  have hM00_ne : M 0 0 ≠ 0 := by
    intro h0
    have := congr_arg Complex.re h0
    simp at this
    linarith
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    simp only [Matrix.conjTranspose_apply, star_def, S, Matrix.of_apply, map_sub, map_div₀, map_mul]
    have hab : starRingEnd ℂ (M b.succ a.succ) = M a.succ b.succ := by
      simpa [Matrix.conjTranspose_apply, star_def] using congr_fun (congr_fun hH a.succ) b.succ
    have ha0 : starRingEnd ℂ (M b.succ 0) = M 0 b.succ := by
      simpa [Matrix.conjTranspose_apply, star_def] using congr_fun (congr_fun hH 0) b.succ
    have h0b : starRingEnd ℂ (M 0 a.succ) = M a.succ 0 := by
      simpa [Matrix.conjTranspose_apply, star_def] using congr_fun (congr_fun hH a.succ) 0
    have h00 : starRingEnd ℂ (M 0 0) = M 0 0 := by
      simpa [Matrix.conjTranspose_apply, star_def] using congr_fun (congr_fun hH 0) 0
    rw [hab, ha0, h0b, h00, mul_comm (M 0 b.succ) (M a.succ 0)]
  have hS_pd : S.PosDef := posDef_of_strictDiagDom hS_herm hdom
  refine ⟨hH, fun x hx => ?_⟩
  let y : Fin n → ℂ := fun i => x i.succ
  let z : ℂ := x 0 + (∑ j : Fin n, M 0 j.succ * y j) / M 0 0
  have hschur_id :
      star x ⬝ᵥ M.mulVec x =
        M 0 0 * (starRingEnd ℂ z * z) + star y ⬝ᵥ S.mulVec y := by
    have hsym0 : ∀ a : Fin n, starRingEnd ℂ (M 0 a.succ) = M a.succ 0 := fun a => by
      simpa [Matrix.conjTranspose_apply, star_def] using congr_fun (congr_fun hH a.succ) 0
    have h00c : starRingEnd ℂ (M 0 0) = M 0 0 := by
      simpa [Matrix.conjTranspose_apply, star_def] using congr_fun (congr_fun hH 0) 0
    have hlhs : star x ⬝ᵥ M.mulVec x =
        starRingEnd ℂ (x 0) * M 0 0 * x 0 +
        starRingEnd ℂ (x 0) * (∑ j : Fin n, M 0 j.succ * y j) +
        (∑ i : Fin n, starRingEnd ℂ (y i) * M i.succ 0) * x 0 +
        ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (y i) * M i.succ j.succ * y j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_def, Fin.sum_univ_succ,
        mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, y, mul_assoc]
      have hcomm : ∑ i : Fin n, starRingEnd ℂ (x i.succ) * (M i.succ 0 * x 0) =
          ∑ i : Fin n, starRingEnd ℂ (x i.succ) * M i.succ 0 * x 0 :=
        Finset.sum_congr rfl fun i _ => by ring
      have hcomm2 : ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (x i.succ) * (M i.succ j.succ * x j.succ) =
          ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (x i.succ) * M i.succ j.succ * x j.succ :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hcomm3 : ∑ j : Fin n, starRingEnd ℂ (x 0) * (M 0 j.succ * x j.succ) =
          ∑ j : Fin n, starRingEnd ℂ (x 0) * M 0 j.succ * x j.succ :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hcomm, hcomm2, hcomm3]
      ring
    have hz_conj : starRingEnd ℂ z =
        starRingEnd ℂ (x 0) + (∑ i : Fin n, starRingEnd ℂ (y i) * M i.succ 0) / M 0 0 := by
      simp only [z, map_add, map_div₀, map_sum, map_mul, h00c]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsym0 i, mul_comm]
    have hrhs_S : star y ⬝ᵥ S.mulVec y =
        (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (y i) * M i.succ j.succ * y j) -
        (∑ i : Fin n, starRingEnd ℂ (y i) * M i.succ 0) *
          (∑ j : Fin n, M 0 j.succ * y j) / M 0 0 := by
      have h1 : star y ⬝ᵥ S.mulVec y =
          ∑ i : Fin n, ∑ j : Fin n,
            (starRingEnd ℂ (y i) * M i.succ j.succ * y j -
             starRingEnd ℂ (y i) * M i.succ 0 * (M 0 j.succ * y j) / M 0 0) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_def, S, Matrix.of_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
    rw [hlhs, hz_conj, hrhs_S]
    simp only [z]
    field_simp [hM00_ne]
    ring
  have hterm1_im : (M 0 0 * (starRingEnd ℂ z * z)).im = 0 := by
    rw [hM00_real, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_im]
  have hterm1_re : (M 0 0 * (starRingEnd ℂ z * z)).re = (M 0 0).re * ‖z‖ ^ 2 := by
    rw [hM00_real, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re, Complex.sq_norm]
  have hterm1_nonneg : (0 : ℂ) ≤ M 0 0 * (starRingEnd ℂ z * z) := by
    rw [Complex.le_def]
    exact ⟨by rw [hterm1_re]; positivity, by simpa using hterm1_im.symm⟩
  by_cases hy : y = 0
  · have hz_ne : z ≠ 0 := by
      have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext k
        refine Fin.cases h0 (fun j => ?_) k
        simpa [y] using congr_fun hy j
      simp only [z, hy, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, add_zero]
      exact hx0
    have hS0 : star y ⬝ᵥ S.mulVec y = 0 := by simp [hy]
    rw [hschur_id, hS0, add_zero, Complex.lt_def]
    exact ⟨by rw [hterm1_re]; exact mul_pos h0_pos (sq_pos_of_pos (norm_pos_iff.mpr hz_ne)),
      by simpa using hterm1_im.symm⟩
  · have hSy_pos : (0 : ℂ) < star y ⬝ᵥ S.mulVec y := hS_pd.2 y hy
    rw [hschur_id]
    exact add_pos_of_nonneg_of_pos hterm1_nonneg hSy_pos

/-! ### 2. The Six Constant Rational Fiber Gram Blocks of the Single Commuting POVM -/

/-- Even-core 6×6 Gram matrix on fiber `K_{c+}` for `(e₀, v₁, v_l, w₁, w₂, w₃)`. -/
def Gp_e : Matrix (Fin 6) (Fin 6) ℂ :=
  vec6
    (vec6 (1 / 4 : ℂ)  (33 / 4 : ℂ)    0    (-1)  (-1 / 5 : ℂ) (1 / 5 : ℂ))
    (vec6 (33 / 4 : ℂ) (15999 / 2 : ℂ) 1    (-22) (1 / 10 : ℂ) (-3 / 5 : ℂ))
    (vec6 0            1               4000 2     0            0)
    (vec6 (-1)         (-22)           2    4000  0            0)
    (vec6 (-1 / 5 : ℂ) (1 / 10 : ℂ)    0    0     4000         0)
    (vec6 (1 / 5 : ℂ)  (-3 / 5 : ℂ)    0    0     0            4000)

/-- Even-core 6×6 Gram matrix on fiber `K_{c-}` for `(e₀, v₁, v_l, w₁, w₂, w₃)`. -/
def Gm_e : Matrix (Fin 6) (Fin 6) ℂ :=
  vec6
    (vec6 (1 / 4 : ℂ)   (-33 / 4 : ℂ)   0    (-3) (3 / 5 : ℂ)   (7 / 5 : ℂ))
    (vec6 (-33 / 4 : ℂ) (15999 / 2 : ℂ) 1    22   (23 / 10 : ℂ) (-9 / 5 : ℂ))
    (vec6 0             1               4000 2    0             0)
    (vec6 (-3)          22              2    4000 0             0)
    (vec6 (3 / 5 : ℂ)   (23 / 10 : ℂ)   0    0    4000          0)
    (vec6 (7 / 5 : ℂ)   (-9 / 5 : ℂ)    0    0    0             4000)

/-- Odd-core 6×6 Gram matrix on fiber `K_{c+}` for `(u₀, u₁, r₀, r₁, r₂, r₃)`. -/
def Gp_o : Matrix (Fin 6) (Fin 6) ℂ :=
  vec6
    (vec6 3000          0             (-44 / 3 : ℂ) (38 / 3 : ℂ)  (-5 / 3 : ℂ)   (-1 / 3 : ℂ))
    (vec6 0             3000          4             (-14 / 3 : ℂ) (-26 / 15 : ℂ) (2 / 5 : ℂ))
    (vec6 (-44 / 3 : ℂ) 4             8000          0             0              0)
    (vec6 (38 / 3 : ℂ)  (-14 / 3 : ℂ) 0             8000          0              0)
    (vec6 (-5 / 3 : ℂ)  (-26 / 15 : ℂ) 0            0             8000           0)
    (vec6 (-1 / 3 : ℂ)  (2 / 5 : ℂ)   0             0             0              8000)

/-- Odd-core 6×6 Gram matrix on fiber `K_{c-}` for `(u₀, u₁, r₀, r₁, r₂, r₃)`. -/
def Gm_o : Matrix (Fin 6) (Fin 6) ℂ :=
  vec6
    (vec6 3000          0             (28 / 3 : ℂ)  (-16 / 3 : ℂ) (13 / 3 : ℂ)   (-1 / 3 : ℂ))
    (vec6 0             3000          (-4)          (19 / 3 : ℂ)  (-74 / 15 : ℂ) (3 / 5 : ℂ))
    (vec6 (28 / 3 : ℂ)  (-4)          8000          0             0              0)
    (vec6 (-16 / 3 : ℂ) (19 / 3 : ℂ)  0             8000          0              0)
    (vec6 (13 / 3 : ℂ)  (-74 / 15 : ℂ) 0            0             8000           0)
    (vec6 (-1 / 3 : ℂ)  (3 / 5 : ℂ)   0             0             0              8000)

/-- The 6×6 real block `B_s = (1/2) Is4_eo` encoding the purely imaginary off-diagonal block
    `i · B_s` of the 12×12 Hermitian Gram matrix `Gs` on fibers `K_{s+}` and `K_{s-}`. -/
def Bs_eo : Matrix (Fin 6) (Fin 6) ℂ :=
  vec6
    (vec6 (-21 / 4 : ℂ) 0 (-2) (9 / 2 : ℂ) (-12 / 5 : ℂ) (-1 / 10 : ℂ))
    (vec6 0             0 0    (-9)        3             0)
    (vec6 0             0 0    0           0             0)
    (vec6 13            0 0    0           0             0)
    (vec6 (7 / 2 : ℂ)   0 0    0           0             0)
    (vec6 0             0 0    0           0             0)

/-- The 12×12 Hermitian Gram matrix `Gs` shared by fibers `K_{s+}` and `K_{s-}`,
    ordered as `(e₀, v₁, v_l, w₁, w₂, w₃, u₀, u₁, r₀, r₁, r₂, r₃)`, stored via `vec12`
    for zero-cost `@[simp]` evaluation. -/
def Gs : Matrix (Fin 12) (Fin 12) ℂ :=
  vec12
    (vec12 (1/4 : ℂ) 0 0 0 0 0 ((-21/4 : ℂ)*I) 0 ((-2 : ℂ)*I) ((9/2 : ℂ)*I) ((-12/5 : ℂ)*I) ((-1/10 : ℂ)*I))
    (vec12 0 2000 0 0 0 0 0 0 0 ((-9 : ℂ)*I) ((3 : ℂ)*I) 0)
    (vec12 0 0 2000 0 0 0 0 0 0 0 0 0)
    (vec12 0 0 0 2000 0 0 ((13 : ℂ)*I) 0 0 0 0 0)
    (vec12 0 0 0 0 2000 0 ((7/2 : ℂ)*I) 0 0 0 0 0)
    (vec12 0 0 0 0 0 2000 0 0 0 0 0 0)
    (vec12 ((21/4 : ℂ)*I) 0 0 ((-13 : ℂ)*I) ((-7/2 : ℂ)*I) 0 2000 0 0 0 0 0)
    (vec12 0 0 0 0 0 0 0 2000 0 0 0 0)
    (vec12 ((2 : ℂ)*I) 0 0 0 0 0 0 0 2000 0 0 0)
    (vec12 ((-9/2 : ℂ)*I) ((9 : ℂ)*I) 0 0 0 0 0 0 0 2000 0 0)
    (vec12 ((12/5 : ℂ)*I) ((-3 : ℂ)*I) 0 0 0 0 0 0 0 0 2000 0)
    (vec12 ((1/10 : ℂ)*I) 0 0 0 0 0 0 0 0 0 0 2000)

/-- The 4×4 auxiliary Gram matrix `Q = 20000 I₄ - M_{jz,base}` for `(a₀, a₁, a₂, a₃)`
    (split equally as `(1/2) Q` on `K_{c+}` and `(1/2) Q` on `K_{c-}`). -/
def Qmat : Matrix (Fin 4) (Fin 4) ℂ :=
  vec4
    (vec4 19996         8             (-4 / 5 : ℂ)     (-16 / 5 : ℂ))
    (vec4 8             7936          (32 / 5 : ℂ)     (128 / 5 : ℂ))
    (vec4 (-4 / 5 : ℂ)  (32 / 5 : ℂ)  (199984 / 25 : ℂ) (-64 / 25 : ℂ))
    (vec4 (-16 / 5 : ℂ) (128 / 5 : ℂ) (-64 / 25 : ℂ)   (199744 / 25 : ℂ))

/-! ### 3. Hermiticity and Strict Positive Definiteness of ALL Six Fiber Gram Blocks -/

theorem Qmat_isHermitian : Qmat.IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simp only [Matrix.conjTranspose_apply, star_def, Qmat]
  fin_cases i <;> fin_cases j <;>
    simp only [vec4_0, vec4_1, vec4_2, vec4_3, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceFinMk, map_neg, map_div₀, map_ofNat]

theorem Qmat_posDef : Qmat.PosDef := by
  apply posDef_of_strictDiagDom Qmat_isHermitian
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Finset.sum_erase_eq_sub, Finset.mem_univ, Fin.sum_univ_four,
      Qmat, vec4_0, vec4_1, vec4_2, vec4_3] <;> norm_num

theorem Gp_o_isHermitian : Gp_o.IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simp only [Matrix.conjTranspose_apply, star_def, Gp_o]
  fin_cases i <;> fin_cases j <;>
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk, map_neg, map_div₀, map_zero, map_one, map_ofNat]

theorem Gp_o_posDef : Gp_o.PosDef := by
  apply posDef_of_strictDiagDom Gp_o_isHermitian
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Finset.sum_erase_eq_sub, Finset.mem_univ, Fin.sum_univ_six,
      Gp_o, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> norm_num

theorem Gm_o_isHermitian : Gm_o.IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simp only [Matrix.conjTranspose_apply, star_def, Gm_o]
  fin_cases i <;> fin_cases j <;>
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk, map_neg, map_div₀, map_zero, map_one, map_ofNat]

theorem Gm_o_posDef : Gm_o.PosDef := by
  apply posDef_of_strictDiagDom Gm_o_isHermitian
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      Finset.sum_erase_eq_sub, Finset.mem_univ, Fin.sum_univ_six,
      Gm_o, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;> norm_num

theorem Gp_e_isHermitian : Gp_e.IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simp only [Matrix.conjTranspose_apply, star_def, Gp_e]
  fin_cases i <;> fin_cases j <;>
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk, map_neg, map_div₀, map_zero, map_one, map_ofNat]

theorem Gp_e_posDef : Gp_e.PosDef := by
  apply posDef_of_schur_strictDiagDom Gp_e_isHermitian
    (by simp [Gp_e]) (by simp [Gp_e])
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Finset.sum_erase_eq_sub, Finset.mem_univ,
      Fin.sum_univ_five, Matrix.of_apply, Gp_e, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;>
    norm_num

theorem Gm_e_isHermitian : Gm_e.IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simp only [Matrix.conjTranspose_apply, star_def, Gm_e]
  fin_cases i <;> fin_cases j <;>
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Fin.reduceFinMk, map_neg, map_div₀, map_zero, map_one, map_ofNat]

theorem Gm_e_posDef : Gm_e.PosDef := by
  apply posDef_of_schur_strictDiagDom Gm_e_isHermitian
    (by simp [Gm_e]) (by simp [Gm_e])
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Finset.sum_erase_eq_sub, Finset.mem_univ,
      Fin.sum_univ_five, Matrix.of_apply, Gm_e, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] <;>
    norm_num

theorem Gs_isHermitian : Gs.IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simp only [Matrix.conjTranspose_apply, star_def, Gs]
  fin_cases i <;> fin_cases j <;>
    simp only [vec12_0, vec12_1, vec12_2, vec12_3, vec12_4, vec12_5,
      vec12_6, vec12_7, vec12_8, vec12_9, vec12_10, vec12_11,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
      map_neg, map_mul, map_div₀, map_zero, map_one, map_ofNat, Complex.conj_I] <;> ring

private lemma norm_mul_I_eq (z : ℂ) : ‖z * I‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_I, mul_one]

private lemma mul_I_mul_I (a b : ℂ) : a * I * (b * I) = -(a * b) := by
  linear_combination a * b * Complex.I_sq

theorem Gs_posDef : Gs.PosDef := by
  apply posDef_of_schur_strictDiagDom Gs_isHermitian
    (by simp [Gs]) (by simp [Gs])
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Finset.sum_erase_eq_sub, Finset.mem_univ,
      sum_univ_eleven, Matrix.of_apply, Gs,
      vec12_0, vec12_1, vec12_2, vec12_3, vec12_4, vec12_5,
      vec12_6, vec12_7, vec12_8, vec12_9, vec12_10, vec12_11] <;>
    norm_num [mul_I_mul_I, norm_mul_I_eq, Complex.norm_I]

/-! ### 4. Four-Fiber Hilbert Space Structure, Unitary Parity, and Channel Vectors -/

/-- A vector in the 58-dimensional multiplicity space `K = K_{c+} ⊕ K_{c-} ⊕ K_{s+} ⊕ K_{s-}`
    represented by its even-core (`Fin 6`), odd-core (`Fin 6`), `e_⊥` (`ℂ`), and auxiliary
    `a₀..a₃` (`Fin 4`) components, distributed across `c±` and `s±` with parity signs
    `(+1, -1)` on `(even, odd)` in `s-`. -/
structure KVec where
  ev   : Fin 6 → ℂ
  od   : Fin 6 → ℂ
  perp : ℂ
  aux  : Fin 4 → ℂ

/-- The parity involution `P` on `K`: acts as `+1` on `ev, perp, aux` and `-1` on `od`,
    which swaps `K_{s+} ↔ K_{s-}` and preserves `K_{c+}` and `K_{c-}` blockwise. -/
def parityOp (v : KVec) : KVec where
  ev   := v.ev
  od   := fun i => -(v.od i)
  perp := v.perp
  aux  := v.aux

/-- Embed `(e, o)` into `Fin 12 → ℂ` via `vec12` for instant `@[simp]` lookup. -/
def toS12 (e o : Fin 6 → ℂ) : Fin 12 → ℂ :=
  vec12 (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (o 0) (o 1) (o 2) (o 3) (o 4) (o 5)

/-- Exact closed-form block formula for the `Gs` sesquilinear form on `K_{s±}`. -/
def gsBlockForm (e₁ o₁ e₂ o₂ : Fin 6 → ℂ) : ℂ :=
  (1 / 4 : ℂ) * e₁ 0 * e₂ 0 +
  2000 * (e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 + e₁ 3 * e₂ 3 + e₁ 4 * e₂ 4 + e₁ 5 * e₂ 5 +
          o₁ 0 * o₂ 0 + o₁ 1 * o₂ 1 + o₁ 2 * o₂ 2 + o₁ 3 * o₂ 3 + o₁ 4 * o₂ 4 + o₁ 5 * o₂ 5) +
  I * (e₁ ⬝ᵥ Bs_eo.mulVec o₂) - I * (o₁ ⬝ᵥ Bs_eoᵀ.mulVec e₂)

/-- Exact equivalence between the 12×12 `Gs` bilinear/sesquilinear form and `gsBlockForm`. -/
theorem toS12_Gs_eq_gsBlockForm (e₁ o₁ e₂ o₂ : Fin 6 → ℂ) :
    toS12 e₁ o₁ ⬝ᵥ Gs.mulVec (toS12 e₂ o₂) = gsBlockForm e₁ o₁ e₂ o₂ := by
  simp only [toS12, gsBlockForm, Gs, Bs_eo, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    sum_univ_twelve, Fin.sum_univ_six,
    vec12_0, vec12_1, vec12_2, vec12_3, vec12_4, vec12_5,
    vec12_6, vec12_7, vec12_8, vec12_9, vec12_10, vec12_11,
    vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
  ring

/-- Exact inner product on each of the four commuting POVM fibers. -/
def fiberIP_cp (v w : KVec) : ℂ :=
  star v.ev ⬝ᵥ Gp_e.mulVec w.ev + star v.od ⬝ᵥ Gp_o.mulVec w.od +
    (1 / 2 : ℂ) * starRingEnd ℂ v.perp * w.perp +
    (1 / 2 : ℂ) * (star v.aux ⬝ᵥ Qmat.mulVec w.aux)

def fiberIP_cm (v w : KVec) : ℂ :=
  star v.ev ⬝ᵥ Gm_e.mulVec w.ev + star v.od ⬝ᵥ Gm_o.mulVec w.od +
    (1 / 2 : ℂ) * starRingEnd ℂ v.perp * w.perp +
    (1 / 2 : ℂ) * (star v.aux ⬝ᵥ Qmat.mulVec w.aux)

def fiberIP_sp (v w : KVec) : ℂ :=
  star (toS12 v.ev v.od) ⬝ᵥ Gs.mulVec (toS12 w.ev w.od)

def fiberIP_sm (v w : KVec) : ℂ :=
  star (toS12 v.ev (fun i => -(v.od i))) ⬝ᵥ Gs.mulVec (toS12 w.ev (fun i => -(w.od i)))

private lemma fiberIP_sp_eq (v w : KVec) :
    fiberIP_sp v w = gsBlockForm (star v.ev) (star v.od) w.ev w.od := by
  unfold fiberIP_sp
  have hstar : star (toS12 v.ev v.od) = toS12 (star v.ev) (star v.od) := by
    ext i; fin_cases i <;> rfl
  rw [hstar, toS12_Gs_eq_gsBlockForm]

private lemma fiberIP_sm_eq (v w : KVec) :
    fiberIP_sm v w = gsBlockForm (star v.ev) (fun i => -(star v.od i)) w.ev (fun i => -(w.od i)) := by
  unfold fiberIP_sm
  have hstar : star (toS12 v.ev (fun i => -(v.od i))) =
      toS12 (star v.ev) (fun i => -(star v.od i)) := by
    ext i; fin_cases i <;> simp [toS12, Pi.star_apply]
  rw [hstar, toS12_Gs_eq_gsBlockForm]

/-- Total Hilbert-space inner product on `K = K_{c+} ⊕ K_{c-} ⊕ K_{s+} ⊕ K_{s-}`
    (equivalently `⟨v | μ(ℝ) | w⟩` since every fiber density has `m₀ = 1`). -/
def totalIP (v w : KVec) : ℂ :=
  fiberIP_cp v w + fiberIP_cm v w + fiberIP_sp v w + fiberIP_sm v w

/-- Exact unitary parity invariance of the total inner product and fiber swapping:
    `fiberIP_{c±}(Pv, Pw) = fiberIP_{c±}(v, w)`, `fiberIP_{s±}(Pv, Pw) = fiberIP_{s∓}(v, w)`,
    matching `p_{c±}(-θ) = p_{c±}(θ)` and `p_{s±}(-θ) = p_{s∓}(θ)`. -/
theorem parity_preserves_fibers_and_totalIP (v w : KVec) :
    fiberIP_cp (parityOp v) (parityOp w) = fiberIP_cp v w ∧
    fiberIP_cm (parityOp v) (parityOp w) = fiberIP_cm v w ∧
    fiberIP_sp (parityOp v) (parityOp w) = fiberIP_sm v w ∧
    fiberIP_sm (parityOp v) (parityOp w) = fiberIP_sp v w ∧
    totalIP (parityOp v) (parityOp w) = totalIP v w := by
  have hneg_od : ∀ (M : Matrix (Fin 6) (Fin 6) ℂ),
      star (fun i => -(v.od i)) ⬝ᵥ M.mulVec (fun i => -(w.od i)) =
      star v.od ⬝ᵥ M.mulVec w.od := by
    intro M
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_def, map_neg, mul_neg, neg_mul,
      neg_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  have hcp : fiberIP_cp (parityOp v) (parityOp w) = fiberIP_cp v w := by
    unfold fiberIP_cp parityOp; dsimp only; rw [hneg_od Gp_o]
  have hcm : fiberIP_cm (parityOp v) (parityOp w) = fiberIP_cm v w := by
    unfold fiberIP_cm parityOp; dsimp only; rw [hneg_od Gm_o]
  have hsp : fiberIP_sp (parityOp v) (parityOp w) = fiberIP_sm v w := rfl
  have hsm : fiberIP_sm (parityOp v) (parityOp w) = fiberIP_sp v w := by
    unfold fiberIP_sm fiberIP_sp parityOp; dsimp only
    have h1 : (fun i => -(-(v.od i))) = v.od := by ext i; ring
    have h2 : (fun i => -(-(w.od i))) = w.od := by ext i; ring
    rw [h1, h2]
  exact ⟨hcp, hcm, hsp, hsm, by unfold totalIP; rw [hcp, hcm, hsp, hsm]; ring⟩

/-- The five vacuum channels of 2+1D Sections 2–4. -/
inductive Channel
  | l | jz | j1 | sz | sz1
  deriving DecidableEq

/-- The five channel Mellin vectors `M_l, M_{jz}, K_{j1}, M_{sz}, K_{sz1} ∈ H^∞(ℂ₊; K)`. -/
def chVec (a : Channel) (ω : ℂ) : KVec :=
  let p0 := phi0 ω
  let p1 := phi1 ω
  let p2 := phi2 ω
  let p3 := phi3 ω
  let pw := 8 * p1 - (4 / 5 : ℂ) * p2 - (16 / 5 : ℂ) * p3
  match a with
  | .l   => ⟨vec6 (-2 * p0) 0 p1 0 0 0, vec6 0 0 0 0 0 0, p1, vec4 0 0 0 0⟩
  | .jz  => ⟨vec6 (2 * p0) 0 0 p1 p2 p3, vec6 0 0 0 0 0 0, -(p1 * pw),
             vec4 (p1 * p0) (p1 * p1) (p1 * p2) (p1 * p3)⟩
  | .j1  => ⟨vec6 0 0 0 0 0 0, vec6 0 0 p0 p1 p2 p3, 0, vec4 0 0 0 0⟩
  | .sz  => ⟨vec6 p0 p1 0 0 0 0, vec6 0 0 0 0 0 0, 0, vec4 0 0 0 0⟩
  | .sz1 => ⟨vec6 0 0 0 0 0 0, vec6 p0 p1 0 0 0 0, 0, vec4 0 0 0 0⟩

/-- Exact two-point channel normalizations `c_a` (`c_{jz} = c_{j1} = 80000`, `c_{sz} = c_{sz1} = 20000`). -/
def channelNormSq : Channel → ℂ
  | .l   => 12005
  | .jz  => 80000
  | .j1  => 80000
  | .sz  => 20000
  | .sz1 => 20000

/-- Exact parity eigenvalues of the five channel vectors (`+1` on `l, j_z, s_z`, `-1` on `j_1, s_{z1}`). -/
theorem channel_parity (a : Channel) (ω : ℂ) :
    match a with
    | .l | .jz | .sz => parityOp (chVec a ω) = chVec a ω
    | .j1 | .sz1     => parityOp (chVec a ω) =
        ⟨(chVec a ω).ev, fun i => -((chVec a ω).od i), (chVec a ω).perp, (chVec a ω).aux⟩ := by
  cases a <;> simp only [chVec, parityOp]
  · congr 1; ext i; fin_cases i <;> simp
  · congr 1; ext i; fin_cases i <;> simp
  · congr 1; ext i; fin_cases i <;> simp

/-! ### 5. Exact Non-Vanishing Tail `‖d_l‖² = 4 > 0` and Local Causality of `c_V, c_T` -/

/-- Exact closed-form reduction of `totalIP` for arbitrary vectors `v, w ∈ K`:
    the `i · Bs_eo` cross terms between `ev` and `od` cancel identically between `s+` and `s-`. -/
theorem totalIP_simplified (v w : KVec) :
    totalIP v w =
      star v.ev ⬝ᵥ (Gp_e + Gm_e).mulVec w.ev +
      (1 / 2 : ℂ) * starRingEnd ℂ (v.ev 0) * w.ev 0 +
      4000 * (starRingEnd ℂ (v.ev 1) * w.ev 1 + starRingEnd ℂ (v.ev 2) * w.ev 2 +
              starRingEnd ℂ (v.ev 3) * w.ev 3 + starRingEnd ℂ (v.ev 4) * w.ev 4 +
              starRingEnd ℂ (v.ev 5) * w.ev 5) +
      star v.od ⬝ᵥ (Gp_o + Gm_o).mulVec w.od +
      4000 * (starRingEnd ℂ (v.od 0) * w.od 0 + starRingEnd ℂ (v.od 1) * w.od 1 +
              starRingEnd ℂ (v.od 2) * w.od 2 + starRingEnd ℂ (v.od 3) * w.od 3 +
              starRingEnd ℂ (v.od 4) * w.od 4 + starRingEnd ℂ (v.od 5) * w.od 5) +
      starRingEnd ℂ v.perp * w.perp +
      star v.aux ⬝ᵥ Qmat.mulVec w.aux := by
  unfold totalIP
  rw [fiberIP_sp_eq, fiberIP_sm_eq]
  unfold fiberIP_cp fiberIP_cm gsBlockForm
  simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.transpose_apply,
    Pi.star_apply, star_def, Fin.sum_univ_six, Fin.sum_univ_four]
  ring

/-- Exact tail vector `d_l = M_l(i/2) = -2 e₀ ≠ 0` has `‖d_l‖²_K = 4 > 0`. -/
theorem tail_dl_norm_sq :
    totalIP (chVec .l ((1 / 2 : ℂ) * I)) (chVec .l ((1 / 2 : ℂ) * I)) = 4 := by
  rw [totalIP_simplified]
  simp only [chVec, phi0, phi1_at_half_I, dotProduct, Matrix.mulVec, Matrix.add_apply,
    Pi.star_apply, star_def, Fin.sum_univ_six, Fin.sum_univ_four,
    Gp_e, Gm_e, Gp_o, Gm_o, Qmat,
    vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
    map_neg, map_mul, map_zero, map_one, map_ofNat]
  ring

/-- Exact tail relations `d_{jz} = -d_l` and `d_{sz} = -(1/2) d_l` at `ω = i/2`. -/
theorem tail_relations :
    (∀ i, (chVec .l ((1 / 2 : ℂ) * I)).ev i + (chVec .jz ((1 / 2 : ℂ) * I)).ev i = 0) ∧
    ((chVec .l ((1 / 2 : ℂ) * I)).perp + (chVec .jz ((1 / 2 : ℂ) * I)).perp = 0) ∧
    (∀ i, (chVec .l ((1 / 2 : ℂ) * I)).aux i + (chVec .jz ((1 / 2 : ℂ) * I)).aux i = 0) ∧
    (∀ i, (1 / 2 : ℂ) * (chVec .l ((1 / 2 : ℂ) * I)).ev i + (chVec .sz ((1 / 2 : ℂ) * I)).ev i = 0) ∧
    ((1 / 2 : ℂ) * (chVec .l ((1 / 2 : ℂ) * I)).perp + (chVec .sz ((1 / 2 : ℂ) * I)).perp = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;>
      simp only [chVec, phi0, phi1_at_half_I, phi2_at_half_I, phi3_at_half_I,
        vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.reduceFinMk] <;> ring
  · simp only [chVec, phi1_at_half_I, phi2_at_half_I, phi3_at_half_I]; ring
  · intro i; fin_cases i <;>
      simp only [chVec, phi0, phi1_at_half_I, phi2_at_half_I, phi3_at_half_I,
        vec4_0, vec4_1, vec4_2, vec4_3, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.reduceFinMk] <;> ring
  · intro i; fin_cases i <;>
      simp only [chVec, phi0, phi1_at_half_I,
        vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.reduceFinMk] <;> ring
  · simp only [chVec, phi1_at_half_I]; ring

/-- Exact causality of the local vector channel `c_V = l + j_z`: multiplying by the Hankel
    transfer `mellinTransfer ω = (1/2 - iω)/(1/2 + iω)` cancels the pole at `ω = i/2` identically. -/
theorem local_cV_causal {ω : ℂ}
    (h1 : (1 / 2 : ℂ) + I * ω ≠ 0) (h2 : ω + (1 / 2 : ℂ) * I ≠ 0) :
    let m := mellinTransfer ω
    let b2 := blaschkeN (3 / 2) ω
    let b3 := blaschkeN (5 / 2) ω
    let pw := 8 * phi1 ω - (4 / 5 : ℂ) * phi2 ω - (16 / 5 : ℂ) * phi3 ω
    (∀ i, m * ((chVec .l ω).ev i + (chVec .jz ω).ev i) =
      vec6 0 0 (-1) (-1) (-b2) (-(b2 * b3)) i) ∧
    (m * ((chVec .l ω).perp + (chVec .jz ω).perp) = -(1 - pw)) ∧
    (∀ i, m * ((chVec .l ω).aux i + (chVec .jz ω).aux i) =
      vec4 (-(phi0 ω)) (-(phi1 ω)) (-(phi2 ω)) (-(phi3 ω)) i) := by
  have hmb : mellinTransfer ω * blaschkeN (1 / 2) ω = -1 := by
    rw [blaschkeN_half_eq]
    exact mellinTransfer_mul_blaschke h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;>
      simp only [chVec, phi0, phi1, phi2, phi3, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk]
    · ring
    · ring
    · linear_combination hmb
    · linear_combination hmb
    · linear_combination blaschkeN (3 / 2) ω * hmb
    · linear_combination blaschkeN (3 / 2) ω * blaschkeN (5 / 2) ω * hmb
  · simp only [chVec, phi1, phi2, phi3]
    linear_combination (1 - (8 * blaschkeN (1 / 2) ω -
      (4 / 5 : ℂ) * (blaschkeN (1 / 2) ω * blaschkeN (3 / 2) ω) -
      (16 / 5 : ℂ) * (blaschkeN (1 / 2) ω * blaschkeN (3 / 2) ω * blaschkeN (5 / 2) ω))) * hmb
  · intro i; fin_cases i <;>
      simp only [chVec, phi0, phi1, phi2, phi3, vec4_0, vec4_1, vec4_2, vec4_3,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk]
    · linear_combination hmb
    · linear_combination blaschkeN (1 / 2) ω * hmb
    · linear_combination blaschkeN (1 / 2) ω * blaschkeN (3 / 2) ω * hmb
    · linear_combination blaschkeN (1 / 2) ω * blaschkeN (3 / 2) ω * blaschkeN (5 / 2) ω * hmb

/-- Exact causality of the local tensor channel `c_T = (1/2) l + s_z`: multiplying by
    `mellinTransfer ω` cancels the pole at `ω = i/2` identically. -/
theorem local_cT_causal {ω : ℂ}
    (h1 : (1 / 2 : ℂ) + I * ω ≠ 0) (h2 : ω + (1 / 2 : ℂ) * I ≠ 0) :
    let m := mellinTransfer ω
    (∀ i, m * ((1 / 2 : ℂ) * (chVec .l ω).ev i + (chVec .sz ω).ev i) =
      vec6 0 (-1) (-1 / 2 : ℂ) 0 0 0 i) ∧
    (m * ((1 / 2 : ℂ) * (chVec .l ω).perp + (chVec .sz ω).perp) = (-1 / 2 : ℂ)) := by
  have hmb : mellinTransfer ω * blaschkeN (1 / 2) ω = -1 := by
    rw [blaschkeN_half_eq]
    exact mellinTransfer_mul_blaschke h1 h2
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;>
      simp only [chVec, phi0, phi1, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk]
    · ring
    · linear_combination hmb
    · linear_combination (1 / 2 : ℂ) * hmb
    · ring
    · ring
    · ring
  · simp only [chVec, phi1]
    linear_combination (1 / 2 : ℂ) * hmb

/-! ### 6. Exact Two-Point Isometry and Mutual Orthogonality on `ℝ` (ALL 25 Pairs!) -/

/-- Change variable `z = -I * ω` (so `ω = I * z`) to express `B_α(ω)` and `conj(B_α(ω))`
    as `I`-free rational functions of `z`. -/
private lemma blaschkeN_real_via_z (α ω : ℝ) (hα : 0 < α) :
    let z : ℂ := -I * (ω : ℂ)
    blaschkeN α (ω : ℂ) = (z - (α : ℂ)) / (z + (α : ℂ)) ∧
    starRingEnd ℂ (blaschkeN α (ω : ℂ)) = (z + (α : ℂ)) / (z - (α : ℂ)) ∧
    z + (α : ℂ) ≠ 0 ∧ z - (α : ℂ) ≠ 0 := by
  intro z
  have hzp : z + (α : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp [z] at this; linarith
  have hzm : z - (α : ℂ) ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp [z] at this; linarith
  have hω : (ω : ℂ) = I * z := by
    simp only [z]; linear_combination ((ω : ℂ)) * Complex.I_sq
  have hb1 : blaschkeN α (ω : ℂ) = (z - (α : ℂ)) / (z + (α : ℂ)) := by
    rw [hω]; exact blaschkeN_I_mul α z hzp
  have hb2 : starRingEnd ℂ (blaschkeN α (ω : ℂ)) = (z + (α : ℂ)) / (z - (α : ℂ)) := by
    rw [blaschkeN_conj_on_real, hω]
    have hden : I * z - (α : ℂ) * I ≠ 0 := by
      have : I * z - (α : ℂ) * I = I * (z - (α : ℂ)) := by ring
      rw [this]; exact mul_ne_zero I_ne_zero hzm
    rw [div_eq_div_iff hden hzm]
    ring
  exact ⟨hb1, hb2, hzp, hzm⟩

private lemma totalIP_jz_jz (ω : ℝ) :
    totalIP (chVec .jz (ω : ℂ)) (chVec .jz (ω : ℂ)) = 80000 := by
  set b1 : ℂ := blaschkeN (1 / 2) (ω : ℂ)
  set b2 : ℂ := blaschkeN (3 / 2) (ω : ℂ)
  set b3 : ℂ := blaschkeN (5 / 2) (ω : ℂ)
  set b1c : ℂ := starRingEnd ℂ b1
  set b2c : ℂ := starRingEnd ℂ b2
  set b3c : ℂ := starRingEnd ℂ b3
  have hb1 : b1c * b1 = 1 := blaschkeN_conj_mul_self_on_real (by norm_num) ω
  have hb2 : b2c * b2 = 1 := blaschkeN_conj_mul_self_on_real (by norm_num) ω
  have hb3 : b3c * b3 = 1 := blaschkeN_conj_mul_self_on_real (by norm_num) ω
  have h12 : (b1c * b2c) * (b1 * b2) = 1 := by
    calc (b1c * b2c) * (b1 * b2) = (b1c * b1) * (b2c * b2) := by ring
      _ = 1 := by rw [hb1, hb2, mul_one]
  have h123 : (b1c * b2c * b3c) * (b1 * b2 * b3) = 1 := by
    calc (b1c * b2c * b3c) * (b1 * b2 * b3) = (b1c * b1) * (b2c * b2) * (b3c * b3) := by ring
      _ = 1 := by rw [hb1, hb2, hb3, mul_one, mul_one]
  rw [totalIP_simplified]
  simp only [chVec, phi0, phi1, phi2, phi3, dotProduct, Matrix.mulVec, Matrix.add_apply,
    Pi.star_apply, star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_e, Gm_e, Gp_o, Gm_o, Qmat,
    vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
    map_neg, map_sub, map_mul, map_div₀, map_zero, map_one, map_ofNat]
  set p1 := b1; set p2 := b1 * b2; set p3 := b1 * b2 * b3
  set p1c := b1c; set p2c := b1c * b2c; set p3c := b1c * b2c * b3c
  have hp1 : p1c * p1 = 1 := hb1
  have hp2 : p2c * p2 = 1 := h12
  have hp3 : p3c * p3 = 1 := h123
  have haux_norm :
      b1c * 1 * (19996 * (b1 * 1) + 8 * (b1 * p1) + -(4 / 5) * (b1 * p2) + -(16 / 5) * (b1 * p3)) +
      b1c * p1c * (8 * (b1 * 1) + 7936 * (b1 * p1) + 32 / 5 * (b1 * p2) + 128 / 5 * (b1 * p3)) +
      b1c * p2c * (-(4 / 5) * (b1 * 1) + 32 / 5 * (b1 * p1) + 199984 / 25 * (b1 * p2) + -(64 / 25) * (b1 * p3)) +
      b1c * p3c * (-(16 / 5) * (b1 * 1) + 128 / 5 * (b1 * p1) + -(64 / 25) * (b1 * p2) + 199744 / 25 * (b1 * p3)) +
      -(b1c * (8 * p1c - 4 / 5 * p2c - 16 / 5 * p3c)) * -(b1 * (8 * p1 - 4 / 5 * p2 - 16 / 5 * p3)) =
      19996 + 8 * p1 - 4 / 5 * p2 - 16 / 5 * p3 +
      8 * p1c + 8000 * (p1c * p1) + 8000 * (p2c * p2) + 8000 * (p3c * p3) -
      4 / 5 * p2c - 16 / 5 * p3c := by
    calc b1c * 1 * (19996 * (b1 * 1) + 8 * (b1 * p1) + -(4 / 5) * (b1 * p2) + -(16 / 5) * (b1 * p3)) +
        b1c * p1c * (8 * (b1 * 1) + 7936 * (b1 * p1) + 32 / 5 * (b1 * p2) + 128 / 5 * (b1 * p3)) +
        b1c * p2c * (-(4 / 5) * (b1 * 1) + 32 / 5 * (b1 * p1) + 199984 / 25 * (b1 * p2) + -(64 / 25) * (b1 * p3)) +
        b1c * p3c * (-(16 / 5) * (b1 * 1) + 128 / 5 * (b1 * p1) + -(64 / 25) * (b1 * p2) + 199744 / 25 * (b1 * p3)) +
        -(b1c * (8 * p1c - 4 / 5 * p2c - 16 / 5 * p3c)) * -(b1 * (8 * p1 - 4 / 5 * p2 - 16 / 5 * p3))
        = (b1c * b1) * (19996 + 8 * p1 - 4 / 5 * p2 - 16 / 5 * p3 +
            8 * p1c + 8000 * (p1c * p1) + 8000 * (p2c * p2) + 8000 * (p3c * p3) -
            4 / 5 * p2c - 16 / 5 * p3c) := by ring
      _ = 19996 + 8 * p1 - 4 / 5 * p2 - 16 / 5 * p3 +
            8 * p1c + 8000 * (p1c * p1) + 8000 * (p2c * p2) + 8000 * (p3c * p3) -
            4 / 5 * p2c - 16 / 5 * p3c := by rw [hb1, one_mul]
  linear_combination haux_norm + 20000 * hp1 + 20000 * hp2 + 20000 * hp3

private lemma zz_orth_rat (z : ℂ)
    (hp1 : z + 1 / 2 ≠ 0) (hm1 : z - 1 / 2 ≠ 0) (hm2 : z - 3 / 2 ≠ 0) (hm3 : z - 5 / 2 ≠ 0) :
    let r1 := (z - 1 / 2) / (z + 1 / 2)
    let c1 := (z + 1 / 2) / (z - 1 / 2)
    let c2 := (z + 3 / 2) / (z - 3 / 2)
    let c3 := (z + 5 / 2) / (z - 5 / 2)
    (2 : ℂ) - 4 * c1 + (2 / 5 : ℂ) * (c1 * c2) + (12 / 5 : ℂ) * (c1 * c2) * r1 +
      (8 / 5 : ℂ) * (c1 * c2 * c3) - (12 / 5 : ℂ) * (c1 * c2 * c3) * r1 = 0 := by
  intro r1 c1 c2 c3
  have hcr : c1 * r1 = 1 := by
    dsimp only [c1, r1]; rw [div_mul_div_cancel₀ hm1, div_self hp1]
  have hc1 : c1 * (z - 1 / 2) = z + 1 / 2 := div_mul_cancel₀ _ hm1
  have hc2 : c2 * (z - 3 / 2) = z + 3 / 2 := div_mul_cancel₀ _ hm2
  have hc3 : c3 * (z - 5 / 2) = z + 5 / 2 := div_mul_cancel₀ _ hm3
  have hden : (z - 1 / 2) * (z - 3 / 2) * (z - 5 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm1 hm2) hm3
  apply mul_right_cancel₀ hden
  rw [zero_mul]
  have hstep :
      ((2 : ℂ) - 4 * c1 + (2 / 5 : ℂ) * (c1 * c2) + (12 / 5 : ℂ) * (c1 * c2) * r1 +
        (8 / 5 : ℂ) * (c1 * c2 * c3) - (12 / 5 : ℂ) * (c1 * c2 * c3) * r1) *
        ((z - 1 / 2) * (z - 3 / 2) * (z - 5 / 2)) =
      2 * (z - 1 / 2) * (z - 3 / 2) * (z - 5 / 2) -
        4 * (c1 * (z - 1 / 2)) * (z - 3 / 2) * (z - 5 / 2) +
        (2 / 5 : ℂ) * (c1 * (z - 1 / 2)) * (c2 * (z - 3 / 2)) * (z - 5 / 2) +
        (12 / 5 : ℂ) * (c1 * r1) * (z - 1 / 2) * (c2 * (z - 3 / 2)) * (z - 5 / 2) +
        (8 / 5 : ℂ) * (c1 * (z - 1 / 2)) * (c2 * (z - 3 / 2)) * (c3 * (z - 5 / 2)) -
        (12 / 5 : ℂ) * (c1 * r1) * (z - 1 / 2) * (c2 * (z - 3 / 2)) * (c3 * (z - 5 / 2)) := by
    ring
  rw [hstep, hcr, hc1, hc2, hc3]; ring

private lemma k11_orth_rat (z : ℂ)
    (hp1 : z + 1 / 2 ≠ 0) (hm1 : z - 1 / 2 ≠ 0) (hm2 : z - 3 / 2 ≠ 0) (hm3 : z - 5 / 2 ≠ 0) :
    let r1 := (z - 1 / 2) / (z + 1 / 2)
    let c1 := (z + 1 / 2) / (z - 1 / 2)
    let c2 := (z + 3 / 2) / (z - 3 / 2)
    let c3 := (z + 5 / 2) / (z - 5 / 2)
    (-16 / 3 : ℂ) + (22 / 3 : ℂ) * c1 + (5 / 3 : ℂ) * c1 * r1 +
      (8 / 3 : ℂ) * (c1 * c2) - (20 / 3 : ℂ) * (c1 * c2) * r1 -
      (2 / 3 : ℂ) * (c1 * c2 * c3) + (c1 * c2 * c3) * r1 = 0 := by
  intro r1 c1 c2 c3
  have hcr : c1 * r1 = 1 := by
    dsimp only [c1, r1]; rw [div_mul_div_cancel₀ hm1, div_self hp1]
  have hc1 : c1 * (z - 1 / 2) = z + 1 / 2 := div_mul_cancel₀ _ hm1
  have hc2 : c2 * (z - 3 / 2) = z + 3 / 2 := div_mul_cancel₀ _ hm2
  have hc3 : c3 * (z - 5 / 2) = z + 5 / 2 := div_mul_cancel₀ _ hm3
  have hden : (z - 1 / 2) * (z - 3 / 2) * (z - 5 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm1 hm2) hm3
  apply mul_right_cancel₀ hden
  rw [zero_mul]
  have hstep :
      ((-16 / 3 : ℂ) + (22 / 3 : ℂ) * c1 + (5 / 3 : ℂ) * c1 * r1 +
        (8 / 3 : ℂ) * (c1 * c2) - (20 / 3 : ℂ) * (c1 * c2) * r1 -
        (2 / 3 : ℂ) * (c1 * c2 * c3) + (c1 * c2 * c3) * r1) *
        ((z - 1 / 2) * (z - 3 / 2) * (z - 5 / 2)) =
      (-16 / 3 : ℂ) * (z - 1 / 2) * (z - 3 / 2) * (z - 5 / 2) +
        (22 / 3 : ℂ) * (c1 * (z - 1 / 2)) * (z - 3 / 2) * (z - 5 / 2) +
        (5 / 3 : ℂ) * (c1 * r1) * (z - 1 / 2) * (z - 3 / 2) * (z - 5 / 2) +
        (8 / 3 : ℂ) * (c1 * (z - 1 / 2)) * (c2 * (z - 3 / 2)) * (z - 5 / 2) -
        (20 / 3 : ℂ) * (c1 * r1) * (z - 1 / 2) * (c2 * (z - 3 / 2)) * (z - 5 / 2) -
        (2 / 3 : ℂ) * (c1 * (z - 1 / 2)) * (c2 * (z - 3 / 2)) * (c3 * (z - 5 / 2)) +
        (c1 * r1) * (z - 1 / 2) * (c2 * (z - 3 / 2)) * (c3 * (z - 5 / 2)) := by
    ring
  rw [hstep, hcr, hc1, hc2, hc3]; ring

private lemma hzz_orth_on_R (ω : ℝ) :
    let b1 := blaschkeN (1 / 2) (ω : ℂ)
    let b2 := blaschkeN (3 / 2) (ω : ℂ)
    let b3 := blaschkeN (5 / 2) (ω : ℂ)
    let b1c := starRingEnd ℂ b1
    let b2c := starRingEnd ℂ b2
    let b3c := starRingEnd ℂ b3
    (2 : ℂ) - 4 * b1c + (2 / 5 : ℂ) * (b1c * b2c) + (12 / 5 : ℂ) * (b1c * b2c) * b1 +
      (8 / 5 : ℂ) * (b1c * b2c * b3c) - (12 / 5 : ℂ) * (b1c * b2c * b3c) * b1 = 0 := by
  obtain ⟨hz1, hz1c, hzp1, hzm1⟩ := blaschkeN_real_via_z (1 / 2) ω (by norm_num)
  obtain ⟨_, hz2c, _, hzm2⟩ := blaschkeN_real_via_z (3 / 2) ω (by norm_num)
  obtain ⟨_, hz3c, _, hzm3⟩ := blaschkeN_real_via_z (5 / 2) ω (by norm_num)
  dsimp only
  rw [hz1c, hz2c, hz3c, hz1]
  push_cast at hzp1 hzm1 hzm2 hzm3 ⊢
  exact zz_orth_rat (-I * (ω : ℂ)) hzp1 hzm1 hzm2 hzm3

private lemma hk11_orth_on_R (ω : ℝ) :
    let b1 := blaschkeN (1 / 2) (ω : ℂ)
    let b2 := blaschkeN (3 / 2) (ω : ℂ)
    let b3 := blaschkeN (5 / 2) (ω : ℂ)
    let b1c := starRingEnd ℂ b1
    let b2c := starRingEnd ℂ b2
    let b3c := starRingEnd ℂ b3
    (-16 / 3 : ℂ) + (22 / 3 : ℂ) * b1c + (5 / 3 : ℂ) * b1c * b1 +
      (8 / 3 : ℂ) * (b1c * b2c) - (20 / 3 : ℂ) * (b1c * b2c) * b1 -
      (2 / 3 : ℂ) * (b1c * b2c * b3c) + (b1c * b2c * b3c) * b1 = 0 := by
  obtain ⟨hz1, hz1c, hzp1, hzm1⟩ := blaschkeN_real_via_z (1 / 2) ω (by norm_num)
  obtain ⟨_, hz2c, _, hzm2⟩ := blaschkeN_real_via_z (3 / 2) ω (by norm_num)
  obtain ⟨_, hz3c, _, hzm3⟩ := blaschkeN_real_via_z (5 / 2) ω (by norm_num)
  dsimp only
  rw [hz1c, hz2c, hz3c, hz1]
  push_cast at hzp1 hzm1 hzm2 hzm3 ⊢
  exact k11_orth_rat (-I * (ω : ℂ)) hzp1 hzm1 hzm2 hzm3

private lemma totalIP_row_l (b : Channel) (ω : ℝ) :
    totalIP (chVec .l (ω : ℂ)) (chVec b (ω : ℂ)) =
      if Channel.l = b then channelNormSq .l else 0 := by
  set b1 : ℂ := blaschkeN (1 / 2) (ω : ℂ)
  set b2 : ℂ := blaschkeN (3 / 2) (ω : ℂ)
  set b3 : ℂ := blaschkeN (5 / 2) (ω : ℂ)
  have hb1 : starRingEnd ℂ b1 * b1 = 1 := blaschkeN_conj_mul_self_on_real (by norm_num) ω
  cases b <;> simp only [channelNormSq, reduceCtorEq, ↓reduceIte]
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply,
      star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_e, Gm_e, Gp_o, Gm_o, Qmat,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_neg, map_mul, map_zero, map_one, map_ofNat]
    linear_combination 12001 * hb1
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, phi2, phi3, dotProduct, Matrix.mulVec, Matrix.add_apply,
      Pi.star_apply, star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_e, Gm_e, Gp_o, Gm_o, Qmat,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_neg, map_mul, map_zero, map_one, map_ofNat]
    linear_combination (4 - 8 * b1 + (4 / 5 : ℂ) * (b1 * b2) + (16 / 5 : ℂ) * (b1 * b2 * b3)) * hb1
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply,
      star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_e, Gm_e, Gp_o, Gm_o, Qmat,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_neg, map_mul, map_zero, map_one, map_ofNat]
    linear_combination 2 * hb1
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring

private lemma totalIP_row_jz (b : Channel) (ω : ℝ) :
    totalIP (chVec .jz (ω : ℂ)) (chVec b (ω : ℂ)) =
      if Channel.jz = b then channelNormSq .jz else 0 := by
  set b1 : ℂ := blaschkeN (1 / 2) (ω : ℂ)
  set b2 : ℂ := blaschkeN (3 / 2) (ω : ℂ)
  set b3 : ℂ := blaschkeN (5 / 2) (ω : ℂ)
  set b1c : ℂ := starRingEnd ℂ b1
  set b2c : ℂ := starRingEnd ℂ b2
  set b3c : ℂ := starRingEnd ℂ b3
  have hb1 : b1c * b1 = 1 := blaschkeN_conj_mul_self_on_real (by norm_num) ω
  have hzz_orth := hzz_orth_on_R ω
  cases b <;> simp only [channelNormSq, reduceCtorEq, ↓reduceIte]
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, phi2, phi3, dotProduct, Matrix.mulVec, Matrix.add_apply,
      Pi.star_apply, star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_e, Gm_e, Gp_o, Gm_o, Qmat,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_neg, map_sub, map_mul, map_div₀, map_zero, map_one, map_ofNat]
    linear_combination (4 - 8 * b1c + (4 / 5 : ℂ) * (b1c * b2c) + (16 / 5 : ℂ) * (b1c * b2c * b3c)) * hb1
  · exact totalIP_jz_jz ω
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, phi2, phi3, dotProduct, Matrix.mulVec, Matrix.add_apply,
      Pi.star_apply, star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_e, Gm_e, Gp_o, Gm_o, Qmat,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_neg, map_sub, map_mul, map_div₀, map_zero, map_one, map_ofNat]
    linear_combination hzz_orth
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring

private lemma totalIP_row_j1 (b : Channel) (ω : ℝ) :
    totalIP (chVec .j1 (ω : ℂ)) (chVec b (ω : ℂ)) =
      if Channel.j1 = b then channelNormSq .j1 else 0 := by
  set b1 : ℂ := blaschkeN (1 / 2) (ω : ℂ)
  set b2 : ℂ := blaschkeN (3 / 2) (ω : ℂ)
  set b3 : ℂ := blaschkeN (5 / 2) (ω : ℂ)
  set b1c : ℂ := starRingEnd ℂ b1
  set b2c : ℂ := starRingEnd ℂ b2
  set b3c : ℂ := starRingEnd ℂ b3
  have hb1 : b1c * b1 = 1 := blaschkeN_conj_mul_self_on_real (by norm_num) ω
  have hb2 : b2c * b2 = 1 := blaschkeN_conj_mul_self_on_real (by norm_num) ω
  have hb3 : b3c * b3 = 1 := blaschkeN_conj_mul_self_on_real (by norm_num) ω
  have h12 : (b1c * b2c) * (b1 * b2) = 1 := by
    calc (b1c * b2c) * (b1 * b2) = (b1c * b1) * (b2c * b2) := by ring
      _ = 1 := by rw [hb1, hb2, mul_one]
  have h123 : (b1c * b2c * b3c) * (b1 * b2 * b3) = 1 := by
    calc (b1c * b2c * b3c) * (b1 * b2 * b3) = (b1c * b1) * (b2c * b2) * (b3c * b3) := by ring
      _ = 1 := by rw [hb1, hb2, hb3, mul_one, mul_one]
  have hk11_orth := hk11_orth_on_R ω
  cases b <;> simp only [channelNormSq, reduceCtorEq, ↓reduceIte]
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, phi2, phi3, dotProduct, Matrix.mulVec, Matrix.add_apply,
      Pi.star_apply, star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_o, Gm_o,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_mul, map_zero, map_one]
    linear_combination 20000 * hb1 + 20000 * h12 + 20000 * h123
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, phi2, phi3, dotProduct, Matrix.mulVec, Matrix.add_apply,
      Pi.star_apply, star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_o, Gm_o,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_mul, map_zero, map_one]
    linear_combination hk11_orth

private lemma totalIP_row_sz (b : Channel) (ω : ℝ) :
    totalIP (chVec .sz (ω : ℂ)) (chVec b (ω : ℂ)) =
      if Channel.sz = b then channelNormSq .sz else 0 := by
  set b1 : ℂ := blaschkeN (1 / 2) (ω : ℂ)
  set b2 : ℂ := blaschkeN (3 / 2) (ω : ℂ)
  set b3 : ℂ := blaschkeN (5 / 2) (ω : ℂ)
  set b1c : ℂ := starRingEnd ℂ b1
  have hb1 : b1c * b1 = 1 := blaschkeN_conj_mul_self_on_real (by norm_num) ω
  have hzz_orth' : (2 : ℂ) - 4 * b1 + (2 / 5 : ℂ) * (b1 * b2) + (12 / 5 : ℂ) * b1c * (b1 * b2) +
      (8 / 5 : ℂ) * (b1 * b2 * b3) - (12 / 5 : ℂ) * b1c * (b1 * b2 * b3) = 0 := by
    have hc := congr_arg (starRingEnd ℂ) (hzz_orth_on_R ω)
    simp only [map_sub, map_add, map_mul, map_div₀, map_ofNat, map_zero,
      b1, b2, b3, b1c, Complex.conj_conj] at hc ⊢
    linear_combination hc
  cases b <;> simp only [channelNormSq, reduceCtorEq, ↓reduceIte]
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply,
      star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_e, Gm_e, Gp_o, Gm_o, Qmat,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_zero, map_one]
    linear_combination 2 * hb1
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, phi2, phi3, dotProduct, Matrix.mulVec, Matrix.add_apply,
      Pi.star_apply, star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_e, Gm_e, Gp_o, Gm_o, Qmat,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_zero, map_one]
    linear_combination hzz_orth'
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply,
      star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_e, Gm_e, Gp_o, Gm_o, Qmat,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_zero, map_one]
    linear_combination 19999 * hb1
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring

private lemma totalIP_row_sz1 (b : Channel) (ω : ℝ) :
    totalIP (chVec .sz1 (ω : ℂ)) (chVec b (ω : ℂ)) =
      if Channel.sz1 = b then channelNormSq .sz1 else 0 := by
  set b1 : ℂ := blaschkeN (1 / 2) (ω : ℂ)
  set b2 : ℂ := blaschkeN (3 / 2) (ω : ℂ)
  set b3 : ℂ := blaschkeN (5 / 2) (ω : ℂ)
  set b1c : ℂ := starRingEnd ℂ b1
  have hb1 : b1c * b1 = 1 := blaschkeN_conj_mul_self_on_real (by norm_num) ω
  have hk11_orth' : (-16 / 3 : ℂ) + (22 / 3 : ℂ) * b1 + (5 / 3 : ℂ) * b1c * b1 +
      (8 / 3 : ℂ) * (b1 * b2) - (20 / 3 : ℂ) * b1c * (b1 * b2) -
      (2 / 3 : ℂ) * (b1 * b2 * b3) + b1c * (b1 * b2 * b3) = 0 := by
    have hc := congr_arg (starRingEnd ℂ) (hk11_orth_on_R ω)
    simp only [map_sub, map_add, map_mul, map_div₀, map_neg, map_ofNat, map_zero,
      b1, b2, b3, b1c, Complex.conj_conj] at hc ⊢
    linear_combination hc
  cases b <;> simp only [channelNormSq, reduceCtorEq, ↓reduceIte]
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, phi2, phi3, dotProduct, Matrix.mulVec, Matrix.add_apply,
      Pi.star_apply, star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_o, Gm_o,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_zero, map_one]
    linear_combination hk11_orth'
  · rw [totalIP_simplified]
    simp only [chVec, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply, star_def,
      Fin.sum_univ_six, Fin.sum_univ_four, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5,
      vec4_0, vec4_1, vec4_2, vec4_3, map_zero]; ring
  · rw [totalIP_simplified]
    simp only [chVec, phi0, phi1, dotProduct, Matrix.mulVec, Matrix.add_apply, Pi.star_apply,
      star_def, Fin.sum_univ_six, Fin.sum_univ_four, Gp_o, Gm_o,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      map_zero, map_one]
    linear_combination 10000 * hb1

/-- **Exact two-point isometry and mutual orthogonality on `ℝ` (`ker κ = 0`)**:
    For EVERY real frequency `ω ∈ ℝ` and ALL 25 pairs `(a, b) ∈ Channel × Channel`,
    `⟨M_a(ω), M_b(ω)⟩_K = c_a δ_{ab}` identically! -/
theorem exact_isometry_and_orthogonality_on_R (a b : Channel) (ω : ℝ) :
    totalIP (chVec a (ω : ℂ)) (chVec b (ω : ℂ)) =
      if a = b then channelNormSq a else 0 := by
  cases a
  · exact totalIP_row_l b ω
  · exact totalIP_row_jz b ω
  · exact totalIP_row_j1 b ω
  · exact totalIP_row_sz b ω
  · exact totalIP_row_sz1 b ω

/-! ### 7. Exact Consistency Between 4-Fiber POVM Matrix Elements and Mellin Dispersion Kernel -/

def I0_num (q : ℂ) : ℂ := 1 - q
def Ic4_num (q : ℂ) : ℂ := (1 / 3 : ℂ) * q * (q - 2) * (1 - q)
def Is4_num (q : ℂ) : ℂ := -(1 / 3 : ℂ) * q * (q - 2) * (1 - q)

def B1 (x : ℂ) : ℂ := (x - 1 / 2) / (x + 1 / 2)
def B2 (x : ℂ) : ℂ := (x - 3 / 2) / (x + 3 / 2)
def B3 (x : ℂ) : ℂ := (x - 5 / 2) / (x + 5 / 2)

def P0 (_ : ℂ) : ℂ := 1
def P1 (x : ℂ) : ℂ := B1 x
def P2 (x : ℂ) : ℂ := B1 x * B2 x
def P3 (x : ℂ) : ℂ := B1 x * B2 x * B3 x

/-- Rational Blaschke channel vectors evaluated on the imaginary axis `ω = i u`
    (where `phi_k(i u) = P_k(u)` is rational). -/
def chVecImag (a : Channel) (u : ℂ) : KVec :=
  let p0 := P0 u
  let p1 := P1 u
  let p2 := P2 u
  let p3 := P3 u
  let pw := 8 * p1 - (4 / 5 : ℂ) * p2 - (16 / 5 : ℂ) * p3
  match a with
  | .l   => ⟨vec6 (-2 * p0) 0 p1 0 0 0, vec6 0 0 0 0 0 0, p1, vec4 0 0 0 0⟩
  | .jz  => ⟨vec6 (2 * p0) 0 0 p1 p2 p3, vec6 0 0 0 0 0 0, -(p1 * pw),
             vec4 (p1 * p0) (p1 * p1) (p1 * p2) (p1 * p3)⟩
  | .j1  => ⟨vec6 0 0 0 0 0 0, vec6 0 0 p0 p1 p2 p3, 0, vec4 0 0 0 0⟩
  | .sz  => ⟨vec6 p0 p1 0 0 0 0, vec6 0 0 0 0 0 0, 0, vec4 0 0 0 0⟩
  | .sz1 => ⟨vec6 0 0 0 0 0 0, vec6 p0 p1 0 0 0 0, 0, vec4 0 0 0 0⟩

/-- Exact analytic continuation of the 4-fiber POVM matrix element `⟨bra(iu) | M(q, t₁) | ket(iv)⟩`
    (with transcendental denominator `cos(πq/2)` or `sin(πq/2)` factored out). -/
def fourFiberMellin (v w : KVec) (q : ℂ) (t1 : Fin 2) : ℂ :=
  let cp := v.ev ⬝ᵥ Gp_e.mulVec w.ev + v.od ⬝ᵥ Gp_o.mulVec w.od +
            (1 / 2 : ℂ) * v.perp * w.perp + (1 / 2 : ℂ) * (v.aux ⬝ᵥ Qmat.mulVec w.aux)
  let cm := v.ev ⬝ᵥ Gm_e.mulVec w.ev + v.od ⬝ᵥ Gm_o.mulVec w.od +
            (1 / 2 : ℂ) * v.perp * w.perp + (1 / 2 : ℂ) * (v.aux ⬝ᵥ Qmat.mulVec w.aux)
  let sp := toS12 v.ev v.od ⬝ᵥ Gs.mulVec (toS12 w.ev w.od)
  let sm := toS12 v.ev (fun i => -(v.od i)) ⬝ᵥ Gs.mulVec (toS12 w.ev (fun i => -(w.od i)))
  match t1 with
  | 0 => (cp + cm + sp + sm) * I0_num q + (cp - cm) * Ic4_num q
  | 1 => (sp - sm) * Is4_num q

/-- Purely `I`-free rational core of the Mellin pairing for the 4-fiber commuting POVM model
    on channels `(l, j_z, j_1) × (s_z, s_{z1})`. -/
def F_model_real (bc kc : Channel) (u v q : ℂ) (t1 : Fin 2) : ℂ :=
  let u1 := P1 u; let u2 := P2 u; let u3 := P3 u
  let v1 := P1 v
  match bc, kc, t1 with
  | .l,  .sz,  0 =>
      (-2 + 2 * u1 * v1) * I0_num q + (-33 * v1) * Ic4_num q
  | .l,  .sz1, 1 =>
      21 * Is4_num q
  | .jz, .sz,  0 =>
      (2 - 4 * u1 + (2 / 5 : ℂ) * u2 + (12 / 5 : ℂ) * u2 * v1 +
        (8 / 5 : ℂ) * u3 - (12 / 5 : ℂ) * u3 * v1) * I0_num q +
      (33 * v1 + 2 * u1 - 44 * u1 * v1 - (4 / 5 : ℂ) * u2 - (11 / 5 : ℂ) * u2 * v1 -
        (6 / 5 : ℂ) * u3 + (6 / 5 : ℂ) * u3 * v1) * Ic4_num q
  | .jz, .sz1, 1 =>
      (-21 + 26 * u1 + 7 * u2) * Is4_num q
  | .j1, .sz,  1 =>
      (4 - 9 * u1 + 18 * u1 * v1 + (24 / 5 : ℂ) * u2 - 6 * u2 * v1 +
        (1 / 5 : ℂ) * u3) * Is4_num q
  | .j1, .sz1, 0 =>
      (-(16 / 3 : ℂ) + (22 / 3 : ℂ) * u1 + (5 / 3 : ℂ) * u1 * v1 +
        (8 / 3 : ℂ) * u2 - (20 / 3 : ℂ) * u2 * v1 - (2 / 3 : ℂ) * u3 + u3 * v1) * I0_num q +
      (-24 + 8 * v1 + 18 * u1 - 11 * u1 * v1 - 6 * u2 + (16 / 5 : ℂ) * u2 * v1 -
        (1 / 5 : ℂ) * u3 * v1) * Ic4_num q
  | _,   _,    _ => 0

def F_model_num (bc kc : Channel) (u v q : ℂ) (t1 : Fin 2) : ℂ :=
  (if t1 = 0 then 1 else I) * F_model_real bc kc u v q t1

/-- **Exact Fiber-to-Mellin Consistency Theorem:**
    For ALL bra channels `bc ∈ {l, j_z, j_1}`, ALL ket channels `kc ∈ {s_z, s_{z1}}`,
    and BOTH parity sectors `t₁ ∈ {0, 1}`, the 4-fiber POVM matrix element `fourFiberMellin`
    computed directly from `(Gp_e, Gm_e, Gp_o, Gm_o, Gs, Qmat)` equals `F_model_num` identically! -/
theorem F_model_eq_four_fiber_pairing (bc kc : Channel) (u v q : ℂ) (t1 : Fin 2)
    (hbc : bc = .l ∨ bc = .jz ∨ bc = .j1) (hkc : kc = .sz ∨ kc = .sz1) :
    fourFiberMellin (chVecImag bc u) (chVecImag kc v) q t1 = F_model_num bc kc u v q t1 := by
  unfold fourFiberMellin
  simp only [toS12_Gs_eq_gsBlockForm]
  rcases hbc with rfl | rfl | rfl <;> rcases hkc with rfl | rfl <;> fin_cases t1 <;>
    simp only [chVecImag, gsBlockForm, F_model_num, F_model_real, P0,
      dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_six, Fin.sum_univ_four,
      Gp_e, Gm_e, Gp_o, Gm_o, Qmat, Bs_eo,
      vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5, vec4_0, vec4_1, vec4_2, vec4_3,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-! ### 8. Exact Algebraic Verification of ALL 12 `(l), (V1), (V2)` Mellin Dispersion Equations -/

def bra_shift (bc : Channel) (ds : Int) (t : ℂ) : ℂ :=
  match bc, ds with
  | .l,   0  => t / (1 - t)
  | .jz,  0  => t / (1 - t)
  | .sz,  0  => t / (1 - t)
  | .l,   -1 => 1 / (2 - t)
  | .jz,  -1 => 1 / (2 - t)
  | .sz,  -1 => 1 / (2 - t)
  | .j1,  0  => 1
  | .sz1, 0  => 1
  | .j1,  -1 => -(1 / (t - 1))
  | .sz1, -1 => -(1 / (t - 1))
  | _,    _  => 0

def trigSign (s : Fin 2) (dq : Int) : ℂ :=
  match s, dq with
  | _, 0  => 1
  | 0, -1 => 1
  | 1, -1 => -1
  | _, _  => 0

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
    (ht3 : p₁ + p₂ - 3 ≠ 0) (ht2 : p₁ + p₂ - 2 ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0) :
    AB_rat .l (-1) p₁ p₂ 0 0 s₁ s₂ = 0 := by
  rw [AB_rat_eq_phase_mul_real]
  suffices h : AB_rat_real .l (-1) p₁ p₂ 0 0 s₁ s₂ = 0 by rw [h, mul_zero]
  fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
      P1, B1, I0_num, Ic4_num, Int.cast_zero, add_zero, ↓reduceIte]
    have h1 : p₁ + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 2 := by ring
    have h2 : 5 / 2 - p₂ + 1 / 2 = 3 - p₂ := by ring
    have h3 : 5 / 2 - p₁ + 1 / 2 = 3 - p₁ := by ring
    have h4 : 1 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 3) := by ring
    simp only [h1, h2, h3, h4]
    field_simp [ht3, ht2, hp1, hp2]
    ring
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh]
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh]
  · simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
      Is4_num, Int.cast_zero, add_zero, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    have h4 : 1 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 3) := by ring
    simp only [h4]
    field_simp [ht3]
    ring

private lemma dispersion_V1_00 (p₁ p₂ : ℂ)
    (ht3 : p₁ + p₂ - 3 ≠ 0) (ht2 : p₁ + p₂ - 2 ≠ 0)
    (ht1 : p₁ + p₂ - 1 ≠ 0) (ht0 : p₁ + p₂ ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0)
    (hp1p : 4 - p₁ ≠ 0) (hp2p : 4 - p₂ ≠ 0) :
    AB_rat_real .jz 1 p₁ p₂ 0 0 0 0 +
      p₁ * AB_rat_real .j1 1 p₁ p₂ (-1) 0 1 0 +
      p₂ * AB_rat_real .j1 1 p₁ p₂ 0 (-1) 0 1 = 0 := by
  simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
    P1, P2, P3, B1, B2, B3, I0_num, Ic4_num, Is4_num,
    Int.cast_zero, Int.cast_neg, Int.cast_one, add_zero, zero_add, ↓reduceIte,
    Fin.isValue, Fin.reduceEq]
  have ha1 : p₁ + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 2 := by ring
  have ha2 : p₁ + p₂ - 5 / 2 + 3 / 2 = p₁ + p₂ - 1 := by ring
  have ha3 : p₁ + p₂ - 5 / 2 + 5 / 2 = p₁ + p₂ := by ring
  have hb1 : p₁ + -1 + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
  have hb2 : p₁ + -1 + p₂ - 5 / 2 + 3 / 2 = p₁ + p₂ - 2 := by ring
  have hb3 : p₁ + -1 + p₂ - 5 / 2 + 5 / 2 = p₁ + p₂ - 1 := by ring
  have hc1 : p₁ + (p₂ + -1) - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
  have hc2 : p₁ + (p₂ + -1) - 5 / 2 + 3 / 2 = p₁ + p₂ - 2 := by ring
  have hc3 : p₁ + (p₂ + -1) - 5 / 2 + 5 / 2 = p₁ + p₂ - 1 := by ring
  have hv1 : 5 / 2 - p₁ + 1 / 2 = 3 - p₁ := by ring
  have hv2 : 5 / 2 - p₂ + 1 / 2 = 3 - p₂ := by ring
  have hv1m : 5 / 2 - (p₁ + -1) + 1 / 2 = 4 - p₁ := by ring
  have hv2m : 5 / 2 - (p₂ + -1) + 1 / 2 = 4 - p₂ := by ring
  have htA : 1 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 3) := by ring
  have htB : p₁ + p₂ - 2 - 1 = p₁ + p₂ - 3 := by ring
  simp only [ha1, ha2, ha3, hb1, hb2, hb3, hc1, hc2, hc3, hv1, hv2, hv1m, hv2m, htA, htB]
  field_simp [ht3, ht2, ht1, ht0, hp1, hp2, hp1p, hp2p]
  ring

private lemma dispersion_V1_11 (p₁ p₂ : ℂ)
    (ht3 : p₁ + p₂ - 3 ≠ 0) (ht2 : p₁ + p₂ - 2 ≠ 0) (ht1 : p₁ + p₂ - 1 ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0) (hp1p : 4 - p₁ ≠ 0) (hp2p : 4 - p₂ ≠ 0) :
    -AB_rat_real .jz 1 p₁ p₂ 0 0 1 1 +
      p₁ * AB_rat_real .j1 1 p₁ p₂ (-1) 0 0 1 +
      p₂ * AB_rat_real .j1 1 p₁ p₂ 0 (-1) 1 0 = 0 := by
  simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
    P1, P2, P3, B1, B2, B3, I0_num, Ic4_num, Is4_num,
    Int.cast_zero, Int.cast_neg, Int.cast_one, add_zero, zero_add, ↓reduceIte,
    Fin.isValue, Fin.reduceEq]
  have ha1 : p₁ + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 2 := by ring
  have ha2 : p₁ + p₂ - 5 / 2 + 3 / 2 = p₁ + p₂ - 1 := by ring
  have hb1 : p₁ + -1 + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
  have hb2 : p₁ + -1 + p₂ - 5 / 2 + 3 / 2 = p₁ + p₂ - 2 := by ring
  have hb3 : p₁ + -1 + p₂ - 5 / 2 + 5 / 2 = p₁ + p₂ - 1 := by ring
  have hc1 : p₁ + (p₂ + -1) - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
  have hc2 : p₁ + (p₂ + -1) - 5 / 2 + 3 / 2 = p₁ + p₂ - 2 := by ring
  have hc3 : p₁ + (p₂ + -1) - 5 / 2 + 5 / 2 = p₁ + p₂ - 1 := by ring
  have hv1 : 5 / 2 - p₁ + 1 / 2 = 3 - p₁ := by ring
  have hv2 : 5 / 2 - p₂ + 1 / 2 = 3 - p₂ := by ring
  have hv1m : 5 / 2 - (p₁ + -1) + 1 / 2 = 4 - p₁ := by ring
  have hv2m : 5 / 2 - (p₂ + -1) + 1 / 2 = 4 - p₂ := by ring
  have htA : 1 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 3) := by ring
  have htB : p₁ + p₂ - 2 - 1 = p₁ + p₂ - 3 := by ring
  simp only [ha1, ha2, hb1, hb2, hb3, hc1, hc2, hc3, hv1, hv2, hv1m, hv2m, htA, htB]
  field_simp [ht3, ht2, ht1, hp1, hp2, hp1p, hp2p]
  ring

/-- **Theorem 4B — Spin-1 `(V1)` Dispersion Identity (all 4 parities):**
    `M_o (A_{jz} + B_{jz}) + w (A_{j1} + B_{j1}) ≡ 0`. -/
theorem dispersion_V1 (p₁ p₂ : ℂ) (s₁ s₂ : Fin 2)
    (ht3 : p₁ + p₂ - 3 ≠ 0) (ht2 : p₁ + p₂ - 2 ≠ 0)
    (ht1 : p₁ + p₂ - 1 ≠ 0) (ht0 : p₁ + p₂ ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0)
    (hp1p : 4 - p₁ ≠ 0) (hp2p : 4 - p₂ ≠ 0) :
    AB_rat .jz 1 p₁ p₂ 0 0 s₁ s₂ -
      I * p₁ * AB_rat .j1 1 p₁ p₂ (-1) 0 (flip2 s₁) s₂ -
      I * p₂ * AB_rat .j1 1 p₁ p₂ 0 (-1) s₁ (flip2 s₂) = 0 := by
  rw [AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real]
  fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hred := dispersion_V1_00 p₁ p₂ ht3 ht2 ht1 ht0 hp1 hp2 hp1p hp2p
    simp only [flip2, phaseI]
    linear_combination hred -
      (p₁ * AB_rat_real .j1 1 p₁ p₂ (-1) 0 1 0 +
       p₂ * AB_rat_real .j1 1 p₁ p₂ 0 (-1) 0 1) * I_sq
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]
  · have hred := dispersion_V1_11 p₁ p₂ ht3 ht2 ht1 hp1 hp2 hp1p hp2p
    simp only [flip2, phaseI]
    linear_combination hred -
      (p₁ * AB_rat_real .j1 1 p₁ p₂ (-1) 0 0 1 +
       p₂ * AB_rat_real .j1 1 p₁ p₂ 0 (-1) 1 0) * I_sq

private lemma dispersion_V2_01 (p₁ p₂ : ℂ)
    (ht4 : p₁ + p₂ - 4 ≠ 0) (ht3 : p₁ + p₂ - 3 ≠ 0)
    (ht2 : p₁ + p₂ - 2 ≠ 0) (ht1 : p₁ + p₂ - 1 ≠ 0) (ht0 : p₁ + p₂ ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0) (hp2p : 4 - p₂ ≠ 0) :
    AB_rat_real .j1 (-1) p₁ p₂ 0 0 0 1 -
      p₁ * AB_rat_real .jz (-1) p₁ p₂ (-1) 0 1 1 +
      p₂ * AB_rat_real .jz (-1) p₁ p₂ 0 (-1) 0 0 = 0 := by
  simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
    P1, P2, P3, B1, B2, B3, I0_num, Ic4_num, Is4_num,
    Int.cast_zero, Int.cast_neg, Int.cast_one, add_zero, zero_add, ↓reduceIte,
    Fin.isValue, Fin.reduceEq]
  have ha1 : p₁ + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 2 := by ring
  have ha2 : p₁ + p₂ - 5 / 2 + 3 / 2 = p₁ + p₂ - 1 := by ring
  have ha3 : p₁ + p₂ - 5 / 2 + 5 / 2 = p₁ + p₂ := by ring
  have hb1 : p₁ + -1 + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
  have hb2 : p₁ + -1 + p₂ - 5 / 2 + 3 / 2 = p₁ + p₂ - 2 := by ring
  have hc1 : p₁ + (p₂ + -1) - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
  have hc2 : p₁ + (p₂ + -1) - 5 / 2 + 3 / 2 = p₁ + p₂ - 2 := by ring
  have hc3 : p₁ + (p₂ + -1) - 5 / 2 + 5 / 2 = p₁ + p₂ - 1 := by ring
  have hv1 : 5 / 2 - p₁ + 1 / 2 = 3 - p₁ := by ring
  have hv2 : 5 / 2 - p₂ + 1 / 2 = 3 - p₂ := by ring
  have hv2m : 5 / 2 - (p₂ + -1) + 1 / 2 = 4 - p₂ := by ring
  have ht4' : 2 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 4) := by ring
  simp only [ha1, ha2, ha3, hb1, hb2, hc1, hc2, hc3, hv1, hv2, hv2m, ht4']
  field_simp [ht4, ht3, ht2, ht1, ht0, hp1, hp2, hp2p]
  ring

private lemma dispersion_V2_10 (p₁ p₂ : ℂ)
    (ht4 : p₁ + p₂ - 4 ≠ 0) (ht3 : p₁ + p₂ - 3 ≠ 0)
    (ht2 : p₁ + p₂ - 2 ≠ 0) (ht1 : p₁ + p₂ - 1 ≠ 0) (ht0 : p₁ + p₂ ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0) (hp1p : 4 - p₁ ≠ 0) :
    AB_rat_real .j1 (-1) p₁ p₂ 0 0 1 0 +
      p₁ * AB_rat_real .jz (-1) p₁ p₂ (-1) 0 0 0 -
      p₂ * AB_rat_real .jz (-1) p₁ p₂ 0 (-1) 1 1 = 0 := by
  simp only [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh,
    P1, P2, P3, B1, B2, B3, I0_num, Ic4_num, Is4_num,
    Int.cast_zero, Int.cast_neg, Int.cast_one, add_zero, zero_add, ↓reduceIte,
    Fin.isValue, Fin.reduceEq]
  have ha1 : p₁ + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 2 := by ring
  have ha2 : p₁ + p₂ - 5 / 2 + 3 / 2 = p₁ + p₂ - 1 := by ring
  have ha3 : p₁ + p₂ - 5 / 2 + 5 / 2 = p₁ + p₂ := by ring
  have hb1 : p₁ + -1 + p₂ - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
  have hb2 : p₁ + -1 + p₂ - 5 / 2 + 3 / 2 = p₁ + p₂ - 2 := by ring
  have hb3 : p₁ + -1 + p₂ - 5 / 2 + 5 / 2 = p₁ + p₂ - 1 := by ring
  have hc1 : p₁ + (p₂ + -1) - 5 / 2 + 1 / 2 = p₁ + p₂ - 3 := by ring
  have hc2 : p₁ + (p₂ + -1) - 5 / 2 + 3 / 2 = p₁ + p₂ - 2 := by ring
  have hv1 : 5 / 2 - p₁ + 1 / 2 = 3 - p₁ := by ring
  have hv2 : 5 / 2 - p₂ + 1 / 2 = 3 - p₂ := by ring
  have hv1m : 5 / 2 - (p₁ + -1) + 1 / 2 = 4 - p₁ := by ring
  have ht4' : 2 - (p₁ + p₂ - 2) = -(p₁ + p₂ - 4) := by ring
  simp only [ha1, ha2, ha3, hb1, hb2, hb3, hc1, hc2, hv1, hv2, hv1m, ht4']
  field_simp [ht4, ht3, ht2, ht1, ht0, hp1, hp2, hp1p]
  ring

/-- **Theorem 4C — Spin-1 `(V2)` Dispersion Identity (all 4 parities):**
    `M_o (A_{j1} - B_{j1}) - w (A_{jz} - B_{jz}) ≡ 0`. -/
theorem dispersion_V2 (p₁ p₂ : ℂ) (s₁ s₂ : Fin 2)
    (ht4 : p₁ + p₂ - 4 ≠ 0) (ht3 : p₁ + p₂ - 3 ≠ 0)
    (ht2 : p₁ + p₂ - 2 ≠ 0) (ht1 : p₁ + p₂ - 1 ≠ 0) (ht0 : p₁ + p₂ ≠ 0)
    (hp1 : 3 - p₁ ≠ 0) (hp2 : 3 - p₂ ≠ 0)
    (hp1p : 4 - p₁ ≠ 0) (hp2p : 4 - p₂ ≠ 0) :
    AB_rat .j1 (-1) p₁ p₂ 0 0 s₁ s₂ +
      I * p₁ * AB_rat .jz (-1) p₁ p₂ (-1) 0 (flip2 s₁) s₂ +
      I * p₂ * AB_rat .jz (-1) p₁ p₂ 0 (-1) s₁ (flip2 s₂) = 0 := by
  rw [AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real, AB_rat_eq_phase_mul_real]
  fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]
  · have hred := dispersion_V2_01 p₁ p₂ ht4 ht3 ht2 ht1 ht0 hp1 hp2 hp2p
    simp only [flip2, phaseI]
    linear_combination I * hred
  · have hred := dispersion_V2_10 p₁ p₂ ht4 ht3 ht2 ht1 ht0 hp1 hp2 hp1p
    simp only [flip2, phaseI]
    linear_combination I * hred
  · simp [AB_rat_real, bra_shift, ket_shift_real, trigSign, F_model_real, epsCh, flip2]

/-! ### 9. Exact Algebraic Equivalence of Reduced `(V1, V2)` to Full Unreduced `D:two-horizon` -/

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
