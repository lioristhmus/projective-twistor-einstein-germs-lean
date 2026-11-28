module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open GenericAnalyticGeodesic (inverseField)
open scoped Topology

/-- Statement of `analyticAt_amplitude_slice`. -/
def T_6_3_analytic_at_amplitude_slice : Prop :=
  ∀ {E : Type}, ∀ {V : Type}, ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ [NormedAddCommGroup V], ∀ [NormedSpace ℂ V], ∀ {f : ℂ × E → V}, ∀ {ε : ℂ}, ∀ {x : E}, (AnalyticAt ℂ f (ε, x)) → AnalyticAt ℂ (fun δ => f (δ, x)) ε

end ProjectiveTwistorEinsteinGerms.Cards
