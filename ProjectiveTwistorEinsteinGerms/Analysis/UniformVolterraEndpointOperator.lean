module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformVolterraSolutionDomain

/-!
The genuine endpoint fundamental operator is the fixed bounded linear
projection T -> eval_1 o T o constantPathCLM, applied to the SAME inverse.
It is linear in the initial vector, jointly holomorphic wherever the actual
Volterra operator is small, and quantitatively bounded in the original norm.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UniformVolterraEndpointOperator

open AnalyticRadialLift AnalyticVolterraPath UniformVolterraSolutionDomain
open ActualVolterraUniformBounds OriginalCoefficientOperatorNorms
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

def oneSegment : Segment := ⟨1, zero_le_one, le_rfl⟩

def endpointLinear : NormedOperator (Path F) (Path F) →ₗ[ℂ] NormedOperator F F where
  toFun T := (ContinuousMap.evalCLM ℂ oneSegment).comp (T.comp constantPathCLM)
  map_add' T S := by ext v; rfl
  map_smul' c T := by ext v; rfl

theorem endpointLinear_norm_le (T : Path F →L[ℂ] Path F) : ‖endpointLinear T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro v
  have hc : ‖ContinuousMap.const Segment v‖ ≤ ‖v‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg v)).mpr (fun _ => le_rfl)
  exact ((T (ContinuousMap.const Segment v)).norm_coe_le_norm oneSegment).trans
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg T)))

def endpointCLM : NormedOperator (NormedOperator (Path F) (Path F)) (NormedOperator F F) := by
  let L : (Path F →L[ℂ] Path F) →ₗ[ℂ] (F →L[ℂ] F) := endpointLinear
  have hb : ∀ T : Path F →L[ℂ] Path F, ‖L T‖ ≤ 1 * ‖T‖ := by
    intro T
    simpa only [one_mul] using! endpointLinear_norm_le T
  exact LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ)
    (E := Path F →L[ℂ] Path F) (F := F →L[ℂ] F) (σ := RingHom.id ℂ) L 1 hb

theorem endpointCLM_apply (T : Path F →L[ℂ] Path F) (v : F) :
    endpointCLM T v = T (ContinuousMap.const Segment v) oneSegment := rfl

variable [NormedSpace ℝ F] [SMulCommClass ℝ ℂ F] [CompleteSpace F]

def endpointOperator (A : C(Segment, F →L[ℂ] F)) (z : ℂ) : NormedOperator F F :=
  endpointCLM (Ring.inverse (1 + operator A z))

theorem endpointOperator_apply (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F) :
    endpointOperator A z v = solution A z v oneSegment := rfl

theorem endpointOperator_zero (A : C(Segment, F →L[ℂ] F)) :
    endpointOperator A 0 = ContinuousLinearMap.id ℂ F := by
  ext v
  change Ring.inverse (1 + operator A 0) (ContinuousMap.const Segment v) oneSegment = v
  rw [operator_zero, add_zero, Ring.inverse_one]
  rfl

theorem endpointOperator_norm_le_two (A : C(Segment, F →L[ℂ] F)) (z : ℂ)
    (hk : ‖operator A z‖ ≤ (1 / 2 : ℝ)) : ‖endpointOperator A z‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 2)
  intro v
  exact ((solution A z v).norm_coe_le_norm oneSegment).trans (solution_norm_le_two A z v hk)

theorem endpointOperator_sub_id_norm_le (A : C(Segment, F →L[ℂ] F)) (z : ℂ)
    (hk : ‖operator A z‖ ≤ (1 / 2 : ℝ)) :
    ‖endpointOperator A z - ContinuousLinearMap.id ℂ F‖ ≤ 2 * ‖operator A z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (show (0 : ℝ) ≤ 2 * ‖operator A z‖ from
      mul_nonneg (by norm_num) (ContinuousLinearMap.opNorm_nonneg (operator A z)))
  intro v
  change ‖(solution A z v - ContinuousMap.const Segment v) oneSegment‖ ≤ _
  exact ((solution A z v - ContinuousMap.const Segment v).norm_coe_le_norm oneSegment).trans
    (solution_sub_initial_norm_le A z v hk)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem analyticAt_endpointOperator
    (A : G → C(Segment, F →L[ℂ] F)) (z : G → ℂ) (x : G)
    (hA : AnalyticAt ℂ A x) (hz : AnalyticAt ℂ z x)
    (hk : ‖operator (A x) (z x)‖ < 1) :
    AnalyticAt ℂ (fun y => endpointOperator (A y) (z y)) x := by
  exact (endpointCLM.analyticAt (Ring.inverse (1 + operator (A x) (z x)))).comp
    (f := fun y => Ring.inverse (1 + operator (A y) (z y)))
    (analyticAt_inverse_operator A z x hA hz hk)

theorem analyticAt_variable_endpoint
    (A : G → C(Segment, F →L[ℂ] F)) (z : G → ℂ) (v : G → F) (x : G)
    (hA : AnalyticAt ℂ A x) (hz : AnalyticAt ℂ z x) (hv : AnalyticAt ℂ v x)
    (hk : ‖operator (A x) (z x)‖ < 1) :
    AnalyticAt ℂ (fun y => endpointOperator (A y) (z y) (v y)) x := by
  exact ((ContinuousLinearMap.id ℂ (F →L[ℂ] F)).analyticAt_bilinear _).comp₂
    (analyticAt_endpointOperator A z x hA hz hk) hv

end ProjectiveTwistorEinsteinGerms.UniformVolterraEndpointOperator
