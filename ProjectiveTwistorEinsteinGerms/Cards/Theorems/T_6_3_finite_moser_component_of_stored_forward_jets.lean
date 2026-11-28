module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter
open scoped Topology

/-- Read the finite stored coefficient on its own chart into the exact scalar
component used by the all-orders comparison. -/
def T_6_3_finite_moser_component_of_stored_forward_jets : Prop :=
  ∀ (N : ℕ), ∀ (i : K5Chart), ∀ (D : GenerationDomains), (HasCommonSkyBuffer D) → ∀ (X : StoredRayTuple (JetAlgebra N)), ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (Z : ℂ → StoredRayTuple ℂ), (∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x)) → ∀ (j : Fin 5), ∀ (z : P9Pt), (CompactModelSky z) → (∀ᶠ x in 𝓝 z, jetTruncVec N (fun ε => storedMoser (Y ε) i false x) =
      jetTruncVec N (fun ε => storedMoser (Z ε) i false x)) → X (.moser i false j) =ᶠ[𝓝 z] fun x => jetTrunc N (fun ε => Z ε (.moser i false j) x)

end ProjectiveTwistorEinsteinGerms.Cards
