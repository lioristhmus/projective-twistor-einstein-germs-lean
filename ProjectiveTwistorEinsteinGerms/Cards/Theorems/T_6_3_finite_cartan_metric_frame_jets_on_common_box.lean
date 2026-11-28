module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_radial_frame_column
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open GenericAnalyticGeodesic (inverseField)
open scoped Topology

/-- On one amplitude and spatial box the original finite and Cartan metric
and radial frame entries are jointly analytic. At each fixed point in the
spatial ball the amplitude jets of both actual fields agree. The inputs
are the exact formal metric reads of the two physical families. -/
def T_6_3_finite_cartan_metric_frame_jets_on_common_box : Prop :=
  ∀ {k : ℕ}, ∀ {N : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {W : CartanGenerationWitness k}, ∀ {J : CartanMetricJets k}, ∀ {D : GenerationDomains}, ∀ {L : FiniteSourceMetricLift}, ∀ {A : FinitePhysicalRayFlow}, ∀ (p : GenerationParam k), (p ∈ a.base) → (IsCartanGenerationWitness P a W) → (IsCartanMetricJets a W J) → (IsLaunchFiniteMetricTransport N P (a.label p) D L A) → ∀ (H : FormalNormalMetric.Metric (JetAlgebra N)), (IsFiniteGenerationMetric N (a.label p) (a.input p) H) → (∀ i j b, ∃ U : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ q, U ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) q) ∧
      MvPowerSeries.coeff b (H i j) = jetTrunc N (fun ε => MvPowerSeries.coeff b (U ε i j))) → (∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0)) → ∃ r : ℝ, 0 < r ∧
      let U := ball (0 : ℂ) r ×ˢ ball (0 : Point) r
      (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) U ∧
        AnalyticOnNhd ℂ (fun u : ℂ × Point => W.metric p u.1 u.2 i j) U ∧
        AnalyticOnNhd ℂ (fun u : ℂ × Point => A.frame u.1 u.2 i j) U ∧
        AnalyticOnNhd ℂ (fun u : ℂ × Point => W.frame p u.1 u.2 i j) U) ∧
      ∀ x ∈ ball (0 : Point) r, ∀ i j,
        (jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j)) ∧
        jetTrunc N (fun ε => A.frame ε x i j) = jetTrunc N (fun ε => W.frame p ε x i j)

end ProjectiveTwistorEinsteinGerms.Cards
