module

public import ProjectiveTwistorEinsteinGerms.Analysis.FullSpinRecordCompatibility
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FullSpinBoundedParameters

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup FullTensorSlotHilbertBound
open ActualGroupedAnalyticRecordSpace FiniteSpinRecordAction FullSpinRecordCompatibility

def adjugateTwo (A : SpinMatrix) : SpinMatrix := fun i j =>
  if i = 0 then (if j = 0 then A 1 1 else -A 0 1)
    else (if j = 0 then -A 1 0 else A 0 0)

/-- Exact GROUP inverse coordinates,using the original determinant-one spin factor. -/
theorem factor_inverse_formula (g : Factor) :
    ((g⁻¹ : Factor) : SpinMatrix) = adjugateTwo (g : SpinMatrix) := by
  have hleft : ((g⁻¹ : Factor) : SpinMatrix) * (g : SpinMatrix) = 1 := by
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using
      congrArg (fun q : Factor => (q : SpinMatrix)) (inv_mul_cancel g)
  have hright : (g : SpinMatrix) * adjugateTwo (g : SpinMatrix) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [adjugateTwo, Matrix.mul_apply, Fin.sum_univ_two] using!
        FullSpinGroup.determinant_one g
    · simp [adjugateTwo, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [adjugateTwo, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simpa [adjugateTwo, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, mul_comm, add_comm] using!
        FullSpinGroup.determinant_one g
  have he : adjugateTwo (g : SpinMatrix) = ((g⁻¹ : Factor) : SpinMatrix) := by
    calc
      _ = 1 * adjugateTwo (g : SpinMatrix) := (Matrix.one_mul _).symm
      _ = (((g⁻¹ : Factor) : SpinMatrix) * (g : SpinMatrix)) * adjugateTwo (g : SpinMatrix) := by
        rw [hleft]
      _ = ((g⁻¹ : Factor) : SpinMatrix) * ((g : SpinMatrix) * adjugateTwo (g : SpinMatrix)) :=
        Matrix.mul_assoc _ _ _
      _ = _ := by rw [hright, Matrix.mul_one]
  exact he.symm

theorem factor_inverse_entry_bound (g : Factor) (B : ℝ)
    (h : ∀ i j : SpinIndex, ‖g i j‖ ≤ B) (i j : SpinIndex) :
    ‖(((g⁻¹ : Factor) : SpinMatrix) i j)‖ ≤ B := by
  rw [factor_inverse_formula]
  fin_cases i <;> fin_cases j
  · change ‖g 1 1‖ ≤ B
    exact h 1 1
  · change ‖-g 0 1‖ ≤ B
    rw [norm_neg]
    exact h 0 1
  · change ‖-g 1 0‖ ≤ B
    rw [norm_neg]
    exact h 1 0
  · change ‖g 0 0‖ ≤ B
    exact h 0 0

/-- Entry bounds control the TRUE Euclidean transpose CLM norm;the tensor/Record norm is unchanged. -/
theorem positiveOperator_norm_le_entries (A : SpinMatrix) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i j : SpinIndex, ‖A i j‖ ≤ B) : ‖positiveOperator A‖ ≤ 2*B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hB)
  intro x
  have hr (i : SpinIndex) : ‖positiveOperator A x i‖ ≤ B*(‖x 0‖+‖x 1‖) := by
    rw [positiveOperator_apply, Fin.sum_univ_two]
    calc
      _ ≤ ‖A 0 i * x 0‖ + ‖A 1 i * x 1‖ := norm_add_le _ _
      _ = ‖A 0 i‖*‖x 0‖ + ‖A 1 i‖*‖x 1‖ := by rw [norm_mul, norm_mul]
      _ ≤ B*‖x 0‖ + B*‖x 1‖ := add_le_add
        (mul_le_mul_of_nonneg_right (h 0 i) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (h 1 i) (norm_nonneg _))
      _ = _ := by ring
  have hs : (‖x 0‖+‖x 1‖)^2 ≤ 2*(‖x 0‖^2+‖x 1‖^2) := by
    nlinarith [sq_nonneg (‖x 0‖-‖x 1‖)]
  have hx : ‖x‖^2 = ‖x 0‖^2+‖x 1‖^2 := by
    simpa only [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq x
  have hc : 0 ≤ B*(‖x 0‖+‖x 1‖) := mul_nonneg hB (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h0 := (sq_le_sq₀ (norm_nonneg _) hc).mpr (hr 0)
  have h1 := (sq_le_sq₀ (norm_nonneg _) hc).mpr (hr 1)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hB) (norm_nonneg _))).mp
  calc
    _ = ‖positiveOperator A x 0‖^2+‖positiveOperator A x 1‖^2 := by
      simpa only [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq (positiveOperator A x)
    _ ≤ (B*(‖x 0‖+‖x 1‖))^2+(B*(‖x 0‖+‖x 1‖))^2 := add_le_add h0 h1
    _ = 2*B^2*(‖x 0‖+‖x 1‖)^2 := by ring
    _ ≤ 2*B^2*(2*(‖x 0‖^2+‖x 1‖^2)) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) (sq_nonneg B))
    _ = _ := by rw [mul_pow, mul_pow, hx]; ring

theorem factor_dual_norm_bound (g : Factor) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i j : SpinIndex, ‖g i j‖ ≤ B) :
    ‖positiveOperator ((g⁻¹ : Factor) : SpinMatrix)‖ ≤ 2*B :=
  positiveOperator_norm_le_entries _ B hB (factor_inverse_entry_bound g B h)

/-- Native finite-dimensional matrix-entry parent for BOTH genuine spin factors. -/
def EntriesBound (g : Spin) (B : ℝ) : Prop :=
  ∀ i j : SpinIndex, ‖g.1 i j‖ ≤ B ∧ ‖g.2 i j‖ ≤ B

theorem entriesBound_inverse (g : Spin) (B : ℝ) (h : EntriesBound g B) : EntriesBound g⁻¹ B := by
  intro i j
  exact ⟨factor_inverse_entry_bound g.1 B (fun a b => (h a b).1) i j,
    factor_inverse_entry_bound g.2 B (fun a b => (h a b).2) i j⟩

/-- One positive radius and ONE K for an ENTIRE bounded parent,before g or X.
Active and original changed-frame labels are both admissible on that same parent. -/
theorem uniform_admissible_parent (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ t K : ℝ, 0 < t ∧ t < R ∧ 1 ≤ K ∧
      ∀ g : Spin, EntriesBound g B → Admissible g R t K ∧ Admissible g⁻¹ R t K := by
  let K : ℝ := max 1 (2*B)
  have hK : 1 ≤ K := le_max_left _ _
  have hKB : 2*B ≤ K := le_max_right _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
  have hden : 0 < 2*K^2 := mul_pos (by norm_num) (sq_pos_of_pos hKpos)
  let t := R/(2*K^2)
  have ht : 0 < t := div_pos hR hden
  have htR : t < R := by
    apply (div_lt_iff₀ hden).mpr
    calc
      R = R*1 := (mul_one R).symm
      _ < R*(2*K^2) := mul_lt_mul_of_pos_left (by nlinarith [hK2]) hR
  have he : t*K^2 = R/2 := by
    dsimp [t]
    field_simp [ne_of_gt hKpos]
  have hsmall : t*K^2 ≤ R := by rw [he]; linarith
  have make (q : Spin) (hq : EntriesBound q B) : Admissible q R t K :=
    ⟨hR,ht,hK,hsmall,
      (factor_dual_norm_bound q.1 B hB (fun i j => (hq i j).1)).trans hKB,
      (factor_dual_norm_bound q.2 B hB (fun i j => (hq i j).2)).trans hKB⟩
  refine ⟨t,K,ht,htR,hK,?_⟩
  intro g hg
  exact ⟨make g hg,make g⁻¹ (entriesBound_inverse g B hg)⟩

/-- Actual constructed Record maps on one bounded Spin parent,uniform before ALL g and X. -/
theorem uniform_bounded_spin_record_maps (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ t K : ℝ, ∃ a : ∀ g : Spin, EntriesBound g B → Admissible g R t K,
      0 < t ∧ t < R ∧ 1 ≤ K ∧ ∀ (g : Spin) (hg : EntriesBound g B),
        ‖transport g R t K (a g hg)‖ ≤ K^4 ∧
          ∀ X : Record R, toFamily t (transport g R t K (a g hg) X) = familyAction g (toFamily R X) := by
  obtain ⟨t,K,ht,htR,hK,hall⟩ := uniform_admissible_parent B R hB hR
  let a : ∀ g : Spin, EntriesBound g B → Admissible g R t K := fun g hg => (hall g hg).1
  refine ⟨t,K,a,ht,htR,hK,?_⟩
  intro g hg
  exact ⟨transport_norm_bound g R t K (a g hg),transport_toFamily g R t K (a g hg)⟩

/-- Finite inverse coordinates of an ACTUAL holomorphic Spin-factor family are holomorphic.
This does not yet assert holomorphy of the infinite Record-valued action. -/
theorem analytic_factor_inverse_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E → Factor) (x : E) (h : ∀ i j : SpinIndex, AnalyticAt ℂ (fun p => g p i j) x)
    (i j : SpinIndex) : AnalyticAt ℂ (fun p => (((g p)⁻¹ : Factor) : SpinMatrix) i j) x := by
  simp_rw [factor_inverse_formula]
  fin_cases i <;> fin_cases j
  · change AnalyticAt ℂ (fun p => g p 1 1) x
    exact h 1 1
  · change AnalyticAt ℂ (-(fun p => g p 0 1)) x
    exact (h 0 1).neg
  · change AnalyticAt ℂ (-(fun p => g p 1 0)) x
    exact (h 1 0).neg
  · change AnalyticAt ℂ (fun p => g p 0 0) x
    exact h 0 0

end ProjectiveTwistorEinsteinGerms.FullSpinBoundedParameters
