module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open GenericAnalyticGeodesic (State inverseField vectorField)
open scoped Topology

/-- Equality of the retained coefficients of two phases gives equality of
the amplitude jets after an actual linear readout. -/
def T_6_3_phase_readout_jets_eq_of_coeff_difference : Prop :=
  ∀ (N : ℕ), ∀ (f : ℂ → State), ∀ (g : ℂ → State), (AnalyticAt ℂ f 0) → (AnalyticAt ℂ g 0) → (∀ n ≤ N, ampTaylorCoeff (fun ε => f ε - g ε) n = 0) → ∀ (P : State →L[ℂ] ℂ), jetTrunc N (fun ε => P (f ε)) = jetTrunc N (fun ε => P (g ε))

end ProjectiveTwistorEinsteinGerms.Cards
