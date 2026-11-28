module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- Read both overlap multiplier entries of the actual finite output from
the matching normalized point germs and the two contact pullback laws. -/
def T_6_3_finite_stored_interchart_multiplier_jets_of_contact : Prop :=
  ∀ (N : ℕ), ∀ (D : GenerationDomains), ∀ (E : GenerationDomains), ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (Z : ℂ → StoredRayTuple ℂ), ∀ (X : StoredRayTuple (JetAlgebra N)), ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (StoredInterchartMultiplierRead D Y i j z) → (StoredInterchartMultiplierRead E Z i j z) → (∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x)) → (∀ q : Fin 5, X (.contact i j q) =ᶠ[𝓝 z] fun x =>
      jetTrunc N (fun ε => Z ε (.contact i j q) x)) → ∀ inv : Bool, X (.multiplier i j inv) =ᶠ[𝓝 z] fun x =>
      jetTrunc N (fun ε => Z ε (.multiplier i j inv) x)

end ProjectiveTwistorEinsteinGerms.Cards
