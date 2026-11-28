module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- **`LaunchRayJetAgreement` at a point of the compact model sky**, finite side against analytic
side, for every finite witness at `(N, p)`. Hypotheses: the closed physical and jet cards
(statements), the ray statement `TR4RayCoreStatement` (proved in v017), the presentation, the
metric interface `LaunchJointFiniteMetricFromItsStorage`, the germs of groups 1 (`.moser i false`),
3 (`.graph i`, `.evaluation`) and 4 (`.density`), and the comparison of the physical metrics
`metric` (as in TO8's `to8_launchCauchySlopeSlices`). -/
def T_6_3_tr4_launch_ray_jet_agreement_slices : Prop :=
  ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (IsGenerationPresentation P) → (IsLaunchFiniteSourceNormalization P a E F) → (IsCartanGenerationWitness P a W) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → (∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y)) → (∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graph i) →
      F.X N p (.graph i) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y)) → (∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y)) → (∀ (inv : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv) →
      F.X N p (.density inv) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv) y)) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
      IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A →
      (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
        MvPowerSeries.coeff d (F.formalMetric N p i j) =
          jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
      (∀ i j, AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (0, 0)) →
      ∃ r : ℝ, 0 < r ∧
        (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j)
            (ball 0 r ×ˢ ball 0 r) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => W.metric p u.1 u.2 i j)
            (ball 0 r ×ˢ ball 0 r)) ∧
        ∀ x ∈ ball (0 : PlaneWaves.Point) r, ∀ i j,
          jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j)) → ∀ (i : K5Chart), ∀ (x : P9Pt), (CompactModelSky x) → ∀ (L : FiniteSourceMetricLift), ∀ (A : FinitePhysicalRayFlow), ∀ (Q : ℂ → RayTuple K5Chart), ∀ (Y : ℂ → StoredRayTuple ℂ), (TR4FiniteWitness P a E F N p L A Q Y) → LaunchRayJetAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x

end ProjectiveTwistorEinsteinGerms.Cards
