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

/-- The contractions use the two fixed actual vectors at the same spatial
point. The particular case (v = w) is the acceleration in the hit data. -/
def T_6_3_actual_christoffel_action_jets_eq_of_connection_jets : Prop :=
  ∀ (N : ℕ), ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ (x : Point), ∀ (v : Point), ∀ (w : Point), (∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) (0, x)) → (∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => h u.1 u.2 i j) (0, x)) → ((g 0 x).det ≠ 0) → ((h 0 x).det ≠ 0) → (∀ a b m : Index,
      jetTrunc N (fun ε => connection (g ε) (inverseField g ε) x a b m) =
      jetTrunc N (fun ε => connection (h ε) (inverseField h ε) x a b m)) → ∀ (m : Index), jetTrunc N (fun ε => christoffelAction (g ε) x v w m) =
      jetTrunc N (fun ε => christoffelAction (h ε) x v w m)

end ProjectiveTwistorEinsteinGerms.Cards
