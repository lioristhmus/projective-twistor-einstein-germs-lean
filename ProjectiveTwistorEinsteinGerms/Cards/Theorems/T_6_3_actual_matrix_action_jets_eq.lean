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

/-- Truncation respects the action of the ordinary moving matrix on the
ordinary moving vector. -/
def T_6_3_actual_matrix_action_jets_eq : Prop :=
  ∀ (N : ℕ), ∀ (E : ℂ → Matrix Index Index ℂ), ∀ (F : ℂ → Matrix Index Index ℂ), ∀ (v : ℂ → Point), ∀ (w : ℂ → Point), (∀ i j, AnalyticAt ℂ (fun ε => E ε i j) 0) → (∀ i j, AnalyticAt ℂ (fun ε => F ε i j) 0) → (AnalyticAt ℂ v 0) → (AnalyticAt ℂ w 0) → (∀ i j, jetTrunc N (fun ε => E ε i j) = jetTrunc N (fun ε => F ε i j)) → (jetTruncVec N v = jetTruncVec N w) → jetTruncVec N (fun ε => (E ε).mulVec (v ε)) =
      jetTruncVec N (fun ε => (F ε).mulVec (w ε))

end ProjectiveTwistorEinsteinGerms.Cards
