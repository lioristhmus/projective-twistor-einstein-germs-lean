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
open PrescribedMoserField

/-- At every retained model-sky point (including its angular boundary)
the actual two Moser vector fields have identical amplitude jets on a
neighborhood in complex homotopy time and model position. The analytic
metric/frame data and their jets are required only near the physical mark. -/
def T_6_3_actual_moser_field_jets_near_compact_sky : Prop :=
  ∀ (N : ℕ), ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (i : K5Chart), ∀ (t : ℂ), ∀ (z : P9Pt), (CompactModelSky z) → ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (G : ℂ → Point → Matrix Index Index ℂ), ∀ {Λ : ℂ}, ∀ {ρ : ℝ}, ∀ {R : ℝ}, (IsMarkedNormalEinsteinOn Λ (g 0) ρ) → (0 < R) → (IsRadialFrameOn (g 0) R (F 0)) → (∀ j l, AnalyticAt ℂ (fun q : ℂ × Point => g q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => h q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => F q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => G q.1 q.2 j l) (0,0)) → (∀ᶠ x in 𝓝 (0:Point), ∀ j l, jetTrunc N (fun ε => g ε x j l) = jetTrunc N (fun ε => h ε x j l) ∧
      jetTrunc N (fun ε => F ε x j l) = jetTrunc N (fun ε => G ε x j l)) → ∀ᶠ q : ℂ × P9Pt in 𝓝 (t,z),
      jetTruncVec N (fun ε => actualGenerationMoserField P i g F (ε,q)) =
        jetTruncVec N (fun ε => actualGenerationMoserField P i h G (ε,q))

end ProjectiveTwistorEinsteinGerms.Cards
