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

/-- Amplitude truncation of a finite sum of analytic scalar functions. -/
def T_6_3_jet_trunc_finset_sum : Prop :=
  ∀ (N : ℕ), ∀ {ι : Type}, ∀ (s : Finset ι), ∀ (f : ι → ℂ → ℂ), (∀ i ∈ s, AnalyticAt ℂ (f i) 0) → jetTrunc N (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, jetTrunc N (f i)

end ProjectiveTwistorEinsteinGerms.Cards
