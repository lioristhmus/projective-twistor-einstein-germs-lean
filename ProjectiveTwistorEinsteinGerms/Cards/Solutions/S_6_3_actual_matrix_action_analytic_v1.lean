module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_matrix_action_analytic
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter

open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)

open GenericAnalyticGeodesic (inverseField)

open scoped Topology

/-- Analytic matrix action before taking the amplitude jet. -/
private theorem actualMatrixAction_analytic
    (E : ℂ → Matrix Index Index ℂ) (v : ℂ → Point)
    (hE : ∀ i j, AnalyticAt ℂ (fun ε => E ε i j) 0) (hv : AnalyticAt ℂ v 0) :
    AnalyticAt ℂ (fun ε => (E ε).mulVec (v ε)) 0 := by
  apply AnalyticAt.pi
  intro i
  change AnalyticAt ℂ (fun ε => ∑ j, E ε i j * v ε j) 0
  exact Finset.univ.analyticAt_fun_sum fun j _ => (hE i j).fun_mul (analyticAt_pi_iff.mp hv j)

/-- The card `T_6_3_actual_matrix_action_analytic`. -/
theorem S_6_3_actual_matrix_action_analytic_v1 :
    T_6_3_actual_matrix_action_analytic := by
  unfold T_6_3_actual_matrix_action_analytic
  intro E v hE hv
  exact @actualMatrixAction_analytic E v hE hv

end ProjectiveTwistorEinsteinGerms.Cards
