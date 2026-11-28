module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open scoped Topology

/-- Spatial Taylor series of the actual function at each admissible amplitude. -/
def spatialTaylorSlice (f : ℂ × Point → ℂ) (ε : ℂ) : ActualSpinTaylor.Series := by
  classical
  exact if h : AnalyticAt ℂ (fun x => f (ε, x)) 0 then ActualSpinTaylor.taylor _ h else 0

end ProjectiveTwistorEinsteinGerms.Cards
