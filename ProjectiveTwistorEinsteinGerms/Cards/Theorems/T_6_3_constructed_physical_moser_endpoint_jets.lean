module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Topology.ContinuousMap.Compact
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter Set
open scoped Topology

/-- Starting with the actual metric and frame germs, construct both initialized
Moser trajectories and compare the amplitude jets of their physical time-one maps.
Only the residue of each metric is required to be marked normal Einstein. -/
def T_6_3_constructed_physical_moser_endpoint_jets : Prop :=
  ∀ (N : ℕ), ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (i : K5Chart), ∀ (z : P9Pt), (CompactModelSky z) → ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (G : ℂ → Point → Matrix Index Index ℂ), ∀ {l : ℂ}, ∀ {l' : ℂ}, ∀ {ρ : ℝ}, ∀ {σ : ℝ}, ∀ {R : ℝ}, ∀ {S : ℝ}, (IsMarkedNormalEinsteinOn l (g 0) ρ) → (IsMarkedNormalEinsteinOn l' (h 0) σ) → (0 < R) → (IsRadialFrameOn (g 0) R (F 0)) → (0 < S) → (IsRadialFrameOn (h 0) S (G 0)) → (∀ j l, AnalyticAt ℂ (fun q : ℂ × Point => g q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => h q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => F q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => G q.1 q.2 j l) (0,0)) → (∀ᶠ x in 𝓝 (0:Point), ∀ j l, jetTrunc N (fun ε => g ε x j l) = jetTrunc N (fun ε => h ε x j l) ∧
      jetTrunc N (fun ε => F ε x j l) = jetTrunc N (fun ε => G ε x j l)) → ∃ (Φ Ψ : ℂ × P9Pt → C(Segment,P9Pt)) (m n : ℂ × P9Pt → ℂ),
      (∀ᶠ q in 𝓝 ((0:ℂ),z), ActualMoserPathData P i g F q (Φ q) (m q) ∧
        ActualMoserPathData P i h G q (Ψ q) (n q)) ∧
      ∀ᶠ x in 𝓝 z, jetTruncVec N (fun ε => P.toPhysical i (Φ (ε,x) moserFinalTime)) =
        jetTruncVec N (fun ε => P.toPhysical i (Ψ (ε,x) moserFinalTime))

end ProjectiveTwistorEinsteinGerms.Cards
