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

/-- Equal truncated entries of analytic matrices give equal truncated
entries of their ordinary inverses. -/
def T_6_3_actual_matrix_inverse_jets_eq : Prop :=
  ∀ (N : ℕ), ∀ (g : ℂ → Matrix Index Index ℂ), ∀ (h : ℂ → Matrix Index Index ℂ), (∀ i j, AnalyticAt ℂ (fun ε => g ε i j) 0) → (∀ i j, AnalyticAt ℂ (fun ε => h ε i j) 0) → ((g 0).det ≠ 0) → ((h 0).det ≠ 0) → (∀ i j, jetTrunc N (fun ε => g ε i j) = jetTrunc N (fun ε => h ε i j)) → ∀ i j, jetTrunc N (fun ε => (g ε)⁻¹ i j) = jetTrunc N (fun ε => (h ε)⁻¹ i j)

end ProjectiveTwistorEinsteinGerms.Cards
