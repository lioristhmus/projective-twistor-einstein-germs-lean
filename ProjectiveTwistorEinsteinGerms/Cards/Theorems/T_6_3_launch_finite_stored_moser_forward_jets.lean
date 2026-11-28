module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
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

open Amplitude FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter Metric
open scoped Topology

/-- Successor copy (block TC) of `finiteStoredMoserForwardJets`
(moser-field/stage-forward-v001): only the analytic normalization predicate is
replaced; the proof text is unchanged.
Compare the actual finite and Cartan stored forward Moser maps directly from
the finite transport, normal-metric read and residue. This uses the original
prescriptions on both sides, without supposing that either stored trajectory
is analytic or that the finite lift is Einstein away from amplitude zero. -/
def T_6_3_launch_finite_stored_moser_forward_jets : Prop :=
  (StoredForwardOfMarkedMetricJets) → ∀ {k : ℕ}, ∀ {N : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {W : CartanGenerationWitness k}, ∀ {J : CartanMetricJets k}, ∀ {D : GenerationDomains}, ∀ {L : FiniteSourceMetricLift}, ∀ {A : FinitePhysicalRayFlow}, (IsGenerationPresentation P) → ∀ (p : GenerationParam k), (p ∈ a.base) → (IsCartanGenerationWitness P a W) → (IsCartanMetricJets a W J) → (IsLaunchFiniteMetricTransport N P (a.label p) D L A) → ∀ (H : FormalNormalMetric.Metric (JetAlgebra N)), (IsFiniteGenerationMetric N (a.label p) (a.input p) H) → (∀ i j b, ∃ U : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ q, U ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) q) ∧
      MvPowerSeries.coeff b (H i j) = jetTrunc N (fun ε => MvPowerSeries.coeff b (U ε i j))) → (∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0)) → ∀ (Y : ℂ → StoredRayTuple ℂ), (HasCommonSkyBuffer D) → (∀ᶠ ε in 𝓝 (0:ℂ), IsPrescribedMoser P
      (generationRayForms (generationPhysicalRay P (a.label p) L A ε)) D (Y ε)) → ∀ (B : AnalyticGenerationNormalization k), (IsLaunchAnalyticNormalization P a W B) → (p ∈ B.nearby) → ∀ (X : StoredRayTuple (JetAlgebra N)), (∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x)) → ∀ (i : K5Chart) (j : Fin 5) (z : P9Pt), CompactModelSky z →
      X (.moser i false j) =ᶠ[𝓝 z] fun x => jetTrunc N (fun ε => B.Y p ε (.moser i false j) x)

end ProjectiveTwistorEinsteinGerms.Cards
