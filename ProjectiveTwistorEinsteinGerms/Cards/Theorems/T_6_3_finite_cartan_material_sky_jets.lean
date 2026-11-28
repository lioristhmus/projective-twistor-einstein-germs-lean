module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_radial_frame_column
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_physical_hit_readout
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
open scoped Topology

/-- Positive-order physical sky comparison for the actual finite source
and the actual original Cartan witness, before either Moser inverse or
four-point evaluation. The finite source supplies the spatial coefficients
of this exact L.metric and the same A supplies both finite selectors. -/
def T_6_3_finite_cartan_material_sky_jets : Prop :=
  ∀ {k : ℕ}, ∀ {N : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {W : CartanGenerationWitness k}, ∀ {J : CartanMetricJets k}, ∀ {D : GenerationDomains}, ∀ {L : FiniteSourceMetricLift}, ∀ {A : FinitePhysicalRayFlow}, ∀ (p : GenerationParam k), (p ∈ a.base) → (IsCartanGenerationWitness P a W) → (IsCartanMetricJets a W J) → (IsLaunchFiniteMetricTransport N P (a.label p) D L A) → ∀ (H : FormalNormalMetric.Metric (JetAlgebra N)), (IsFiniteGenerationMetric N (a.label p) (a.input p) H) → (∀ i j b, ∃ U : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ q, U ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) q) ∧
      MvPowerSeries.coeff b (H i j) = jetTrunc N (fun ε => MvPowerSeries.coeff b (U ε i j))) → (∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0)) → ∃ α r : ℝ, 0 < α ∧ 0 < r ∧ ∀ i : K5Chart,
      let c := P.physicalChart i
      let f := fun q : MaterialSkyParameter ℂ =>
        skyBranch (A.frame q.1) (A.geodesic q.1) A.timeRadius A.chartRadius q.2.1 c q.2.2
      let g := fun q : MaterialSkyParameter ℂ =>
        skyBranch (W.frame p q.1) (W.geodesic p q.1) W.timeRadius W.chartRadius q.2.1 c q.2.2
      AnalyticOnNhd ℂ f (materialSkyDomain (ball 0 α) r) ∧
      AnalyticOnNhd ℂ g (materialSkyDomain (ball 0 α) r) ∧
      ∀ (x : Point) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        jetTruncVec N (fun ε => (f (ε,x,z)).1) = jetTruncVec N (fun ε => (g (ε,x,z)).1) ∧
        jetTrunc N (fun ε => (f (ε,x,z)).2.1) = jetTrunc N (fun ε => (g (ε,x,z)).2.1) ∧
        jetTrunc N (fun ε => (f (ε,x,z)).2.2) = jetTrunc N (fun ε => (g (ε,x,z)).2.2)

end ProjectiveTwistorEinsteinGerms.Cards
