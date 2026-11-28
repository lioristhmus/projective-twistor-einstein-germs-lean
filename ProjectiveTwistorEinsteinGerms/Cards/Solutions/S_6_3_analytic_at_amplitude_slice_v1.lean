module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter

open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)

open GenericAnalyticGeodesic (inverseField)

open scoped Topology

private theorem analyticAt_amplitude_slice {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℂ × E → V} {ε : ℂ} {x : E}
    (h : AnalyticAt ℂ f (ε, x)) : AnalyticAt ℂ (fun δ => f (δ, x)) ε :=
  AnalyticAt.comp_of_eq (g := f) (f := fun δ => (δ, x)) h
    (analyticAt_id.prod analyticAt_const) rfl

/-- The card `T_6_3_analytic_at_amplitude_slice`. -/
theorem S_6_3_analytic_at_amplitude_slice_v1 :
    T_6_3_analytic_at_amplitude_slice := by
  unfold T_6_3_analytic_at_amplitude_slice
  intro E V x_3 x_4 x_5 x_6 f ε x h
  exact @analyticAt_amplitude_slice E V x_3 x_4 x_5 x_6 f ε x h

end ProjectiveTwistorEinsteinGerms.Cards
