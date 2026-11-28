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

/-- Scalar coordinate amplitude jets determine every retained coefficient of
the difference of two analytic phases. -/
def T_6_3_equal_phase_coeff_of_scalar_jets : Prop :=
  ∀ (N : ℕ), ∀ (n : ℕ), (n ≤ N) → ∀ (f : ℂ → State), ∀ (g : ℂ → State), (AnalyticAt ℂ f 0) → (AnalyticAt ℂ g 0) → (∀ i, jetTrunc N (fun ε => (f ε).1 i) = jetTrunc N (fun ε => (g ε).1 i)) → (∀ i, jetTrunc N (fun ε => (f ε).2 i) = jetTrunc N (fun ε => (g ε).2 i)) → ampTaylorCoeff (fun ε => f ε - g ε) n = 0

end ProjectiveTwistorEinsteinGerms.Cards
