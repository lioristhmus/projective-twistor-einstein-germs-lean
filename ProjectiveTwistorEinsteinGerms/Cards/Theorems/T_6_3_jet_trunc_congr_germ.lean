module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open scoped Topology

/-- Statement of `jetTrunc_congr_germ`. -/
def T_6_3_jet_trunc_congr_germ : Prop :=
  ∀ (N : ℕ), ∀ {f : ℂ → ℂ}, ∀ {g : ℂ → ℂ}, (f =ᶠ[𝓝 (0 : ℂ)] g) → jetTrunc N f = jetTrunc N g

end ProjectiveTwistorEinsteinGerms.Cards
