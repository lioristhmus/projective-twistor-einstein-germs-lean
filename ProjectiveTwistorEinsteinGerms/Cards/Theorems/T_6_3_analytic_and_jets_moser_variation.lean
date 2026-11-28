module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology BigOperators

/-- Statement of `analyticAndJets_moserVariation`. -/
def T_6_3_analytic_and_jets_moser_variation : Prop :=
  ∀ (N : ℕ), ∀ (z : P9Pt), ∀ (v : P9Pt), ∀ (M : ℂ × P9Pt → P9Pt), ∀ (H : ℂ × P9Pt → P9Pt), (AnalyticAt ℂ M (0,z)) → (AnalyticAt ℂ H (0,z)) → (∀ᶠ w in 𝓝 z, jetTruncVec N (fun ε => M (ε,w)) = jetTruncVec N (fun ε => H (ε,w))) → (let dM := fun ε => fderiv ℂ (fun w => M (ε,w)) z v
    let dH := fun ε => fderiv ℂ (fun w => H (ε,w)) z v
    AnalyticAt ℂ dM 0 ∧ AnalyticAt ℂ dH 0 ∧ jetTruncVec N dM = jetTruncVec N dH)

end ProjectiveTwistorEinsteinGerms.Cards
