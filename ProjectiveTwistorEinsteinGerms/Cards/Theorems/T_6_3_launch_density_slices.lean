module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback
open scoped Topology

/-- Group 4 of the slice hypothesis of Theorem 6.3, on the successor normalizations. -/
def T_6_3_launch_density_slices : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {W : CartanGenerationWitness k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {B : AnalyticGenerationNormalization k}, (IsGenerationPresentation P) → (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → (∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graphBeforeEvaluation i) →
      F.X N p (.graphBeforeEvaluation i) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) y)) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
      IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A →
      (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
        MvPowerSeries.coeff d (F.formalMetric N p i j) =
          jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
      (∀ i j, AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (0, 0)) →
      ∃ r : ℝ, 0 < r ∧
        (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (ball 0 r ×ˢ ball 0 r) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => W.metric p u.1 u.2 i j) (ball 0 r ×ˢ ball 0 r)) ∧
        ∀ x ∈ ball (0 : PlaneWaves.Point) r, ∀ i j,
          jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j)) → ∀ (inv' : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv') →
      F.X N p (.density inv') =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv') y)

end ProjectiveTwistorEinsteinGerms.Cards
