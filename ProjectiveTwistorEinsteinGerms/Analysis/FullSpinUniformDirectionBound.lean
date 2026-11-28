module

public import ProjectiveTwistorEinsteinGerms.Analysis.FullSpinBoundedParameters
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalSpinLeadingRecordCovariance

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FullSpinUniformDirectionBound

open FixedTangent Spinor FullSpinGroup FullSpinBoundedParameters
open OriginalSpinLeadingRecordCovariance
open scoped BigOperators

theorem directionAction_apply (g : Spin) (a : EuclideanSpace ℂ Index) (i : Index) :
    directionAction g a i = ∑ j : Index, g.1 i.1 j.1 * g.2 i.2 j.2 * a j := rfl

/-- Bound the ACTUAL four-dimensional vector action using BOTH original Spin factors. -/
theorem directionAction_entry_bound (g : Spin) (B : ℝ) (hB : 0 ≤ B)
    (hg : EntriesBound g B) (a : EuclideanSpace ℂ Index) (i : Index) :
    ‖directionAction g a i‖ ≤ B^2 * ∑ j : Index, ‖a j‖ := by
  rw [directionAction_apply]
  calc
    _ ≤ ∑ j : Index, ‖g.1 i.1 j.1 * g.2 i.2 j.2 * a j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Index, B^2 * ‖a j‖ := by
      apply Finset.sum_le_sum
      intro j _hj
      rw [norm_mul,norm_mul]
      have h : ‖g.1 i.1 j.1‖ * ‖g.2 i.2 j.2‖ ≤ B^2 := by
        simpa only [pow_two] using
          mul_le_mul (hg i.1 j.1).1 (hg i.2 j.2).2 (norm_nonneg _) hB
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Cauchy--Schwarz in the SAME original four-component Euclidean direction norm. -/
theorem sum_norm_sq_bound (a : EuclideanSpace ℂ Index) :
    (∑ j : Index, ‖a j‖)^2 ≤ 4 * ‖a‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Index)
    (fun _ : Index => (1 : ℝ)) (fun j => ‖a j‖)
  have hs : (∑ j : Index, ‖a j‖)^2 ≤ 4 * ∑ j : Index, ‖a j‖^2 := by
    simpa using h
  rw [← EuclideanSpace.norm_sq_eq a] at hs
  exact hs

/-- Uniform TRUE direction opnorm;no complex Spin isometry or changed Record norm. -/
theorem directionCLM_norm_le_entries (g : Spin) (B : ℝ) (hB : 0 ≤ B)
    (hg : EntriesBound g B) : ‖directionCLM g‖ ≤ 4*B^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (sq_nonneg B))
  intro a
  let S : ℝ := ∑ j : Index, ‖a j‖
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hC : 0 ≤ B^2*S := mul_nonneg (sq_nonneg B) hS
  have hsum : (∑ i : Index, ‖directionAction g a i‖^2) ≤
      ∑ _i : Index, (B^2*S)^2 := by
    apply Finset.sum_le_sum
    intro i _hi
    exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (directionAction_entry_bound g B hB hg a i)
  have hsq : ‖directionCLM g a‖^2 ≤ (4*B^2*‖a‖)^2 := by
    calc
      _ = ∑ i : Index, ‖directionAction g a i‖^2 := EuclideanSpace.norm_sq_eq _
      _ ≤ 4*(B^2*S)^2 := by simpa using hsum
      _ = (4*(B^2)^2)*S^2 := by ring
      _ ≤ (4*(B^2)^2)*(4*‖a‖^2) :=
        mul_le_mul_of_nonneg_left (sum_norm_sq_bound a)
          (mul_nonneg (by norm_num) (sq_nonneg (B^2)))
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) (norm_nonneg a))).mp hsq

theorem inverse_directionCLM_norm_le_entries (g : Spin) (B : ℝ) (hB : 0 ≤ B)
    (hg : EntriesBound g B) : ‖directionCLM g⁻¹‖ ≤ 4*B^2 :=
  directionCLM_norm_le_entries g⁻¹ B hB (entriesBound_inverse g B hg)

theorem directionAction_uniform (g : Spin) (B A : ℝ) (hB : 0 ≤ B)
    (hg : EntriesBound g B) (a : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ A) :
    ‖directionAction g a‖ ≤ (4*B^2)*A := by
  calc
    _ ≤ ‖directionCLM g‖ * ‖a‖ := directionAction_norm_le g a
    _ ≤ (4*B^2)*‖a‖ :=
      mul_le_mul_of_nonneg_right (directionCLM_norm_le_entries g B hB hg) (norm_nonneg a)
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (mul_nonneg (by norm_num) (sq_nonneg B))

/-- The SAME finite direction budget is chosen BEFORE g and a,including zero A/data. -/
theorem uniform_direction_budget (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    0 ≤ (4*B^2)*A ∧ ∀ g : Spin, EntriesBound g B →
      ∀ a : EuclideanSpace ℂ Index, ‖a‖ ≤ A →
        ‖directionAction g a‖ ≤ (4*B^2)*A ∧
        ‖directionAction g⁻¹ a‖ ≤ (4*B^2)*A := by
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) hA,?_⟩
  intro g hg a ha
  exact ⟨directionAction_uniform g B A hB hg a ha,
    directionAction_uniform g⁻¹ B A hB (entriesBound_inverse g B hg) a ha⟩

end ProjectiveTwistorEinsteinGerms.FullSpinUniformDirectionBound
