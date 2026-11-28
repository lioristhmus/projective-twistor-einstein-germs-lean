module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticVolterraPath

/-!
Quantitative bounds for the EXISTING Volterra operator and its actual inverse
solution, in the original path/operator norm. No ODE solution is assumed.
The common time is selected before every bounded continuous coefficient path.
Joint analytic parameter domains still require their actual coefficient bridge.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualVolterraUniformBounds

open AnalyticRadialLift AnalyticVolterraPath

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem norm_of_add_operator (K : F →L[ℂ] F) (u v : F)
    (hK : ‖K‖ ≤ (1 / 2 : ℝ)) (he : u + K u = v) : ‖u‖ ≤ 2 * ‖v‖ := by
  have hu : u = v - K u := eq_sub_iff_add_eq.mpr he
  have hn : ‖u‖ ≤ ‖v‖ + ‖K‖ * ‖u‖ := by
    calc
      _ = ‖v - K u‖ := congrArg norm hu
      _ ≤ ‖v‖ + ‖K u‖ := norm_sub_le _ _
      _ ≤ ‖v‖ + ‖K‖ * ‖u‖ := add_le_add le_rfl (K.le_opNorm u)
  nlinarith [norm_nonneg u]

variable [NormedSpace ℝ F] [SMulCommClass ℝ ℂ F] [CompleteSpace F]

theorem operator_norm_le (A : C(Segment, F →L[ℂ] F)) (z : ℂ) :
    ‖operator A z‖ ≤ ‖z‖ * ‖A‖ := by
  unfold operator
  apply (ContinuousLinearMap.opNorm_smul_le z _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
  calc
    _ ≤ ‖(VolterraPrimitive.primitiveCLM : Path F →L[ℂ] Path F)‖ *
        ‖ContinuousPathOperator.coefficientCLM A‖ := norm_mul_le _ _
    _ ≤ 1 * ‖A‖ := mul_le_mul VolterraPrimitive.norm_primitiveCLM_le
      (by simpa only [ContinuousPathOperator.coefficientCLM_apply] using
        ContinuousPathOperator.norm_pathOperator_le A)
      (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem inverse_norm_le_two (A : C(Segment, F →L[ℂ] F)) (z : ℂ)
    (hK : ‖operator A z‖ ≤ (1 / 2 : ℝ)) :
    ‖Ring.inverse (1 + operator A z)‖ ≤ 2 := by
  have hunit := isUnit_one_add_operator A z (by linarith)
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 2)
  intro f
  have he := congrArg (fun L : Path F →L[ℂ] Path F => L f)
    (Ring.mul_inverse_cancel (1 + operator A z) hunit)
  change Ring.inverse (1 + operator A z) f +
    operator A z (Ring.inverse (1 + operator A z) f) = f at he
  exact norm_of_add_operator (operator A z) _ f hK he

theorem solution_norm_le_two (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F)
    (hK : ‖operator A z‖ ≤ (1 / 2 : ℝ)) : ‖solution A z v‖ ≤ 2 * ‖v‖ := by
  have hc : ‖ContinuousMap.const Segment v‖ ≤ ‖v‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg v)).mpr (fun _ => le_rfl)
  exact (norm_of_add_operator (operator A z) _ _ hK
    (solution_add_operator A z v (by linarith))).trans (mul_le_mul_of_nonneg_left hc (by norm_num))

theorem solution_sub_initial_norm_le (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F)
    (hK : ‖operator A z‖ ≤ (1 / 2 : ℝ)) :
    ‖solution A z v - ContinuousMap.const Segment v‖ ≤ 2 * ‖operator A z‖ * ‖v‖ := by
  have he : solution A z v - ContinuousMap.const Segment v =
      -(operator A z (solution A z v)) := by
    rw [← solution_add_operator A z v (by linarith)]
    abel
  rw [he, norm_neg]
  calc
    _ ≤ ‖operator A z‖ * ‖solution A z v‖ := (operator A z).le_opNorm _
    _ ≤ ‖operator A z‖ * (2 * ‖v‖) := mul_le_mul_of_nonneg_left
      (solution_norm_le_two A z v hK) (ContinuousLinearMap.opNorm_nonneg _)
    _ = _ := by ring

def commonTime (K : ℝ) : ℝ := 1 / (2 * (K + 1))

theorem commonTime_pos (K : ℝ) (hK : 0 ≤ K) : 0 < commonTime K := by
  exact one_div_pos.mpr (by linarith)

theorem commonTime_product (K : ℝ) (hK : 0 ≤ K) (z : ℂ)
    (hz : ‖z‖ ≤ commonTime K) : ‖z‖ * K ≤ (1 / 2 : ℝ) := by
  have hp : 0 < 2 * (K + 1) := by linarith
  calc
    _ ≤ commonTime K * K := mul_le_mul_of_nonneg_right hz hK
    _ = K / (2 * (K + 1)) := by unfold commonTime; ring
    _ ≤ (1 / 2 : ℝ) := (div_le_iff₀ hp).mpr (by nlinarith)

/-- One genuine inverse/solution bound precedes all bounded coefficient paths. -/
theorem uniform_path_bounds (K : ℝ) (hK : 0 ≤ K)
    (A : C(Segment, F →L[ℂ] F)) (hA : ‖A‖ ≤ K)
    (z : ℂ) (hz : ‖z‖ ≤ commonTime K) (v : F) :
    ‖operator A z‖ ≤ (1 / 2 : ℝ) ∧
    ‖Ring.inverse (1 + operator A z)‖ ≤ 2 ∧
    ‖solution A z v‖ ≤ 2 * ‖v‖ ∧
    ‖solution A z v - ContinuousMap.const Segment v‖ ≤ 2 * ‖z‖ * K * ‖v‖ := by
  have hq : ‖operator A z‖ ≤ ‖z‖ * K :=
    (operator_norm_le A z).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg z))
  have hhalf := hq.trans (commonTime_product K hK z hz)
  refine ⟨hhalf, inverse_norm_le_two A z hhalf, solution_norm_le_two A z v hhalf, ?_⟩
  exact (solution_sub_initial_norm_le A z v hhalf).trans (by
    nlinarith [norm_nonneg v])

end ProjectiveTwistorEinsteinGerms.ActualVolterraUniformBounds
