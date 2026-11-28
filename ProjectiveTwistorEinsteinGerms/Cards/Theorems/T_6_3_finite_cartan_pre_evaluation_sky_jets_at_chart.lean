module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- The graph before four-evaluation and its actual selected old direction
agree for the finite and Cartan stores on the retained sky germs. The
two old directions are supplied by the central branch seeds of those
same stores. -/
def T_6_3_finite_cartan_pre_evaluation_sky_jets_at_chart : Prop :=
  ∀ {k : ℕ}, ∀ {N : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {W : CartanGenerationWitness k}, ∀ {J : CartanMetricJets k}, ∀ {B : AnalyticGenerationNormalization k}, ∀ {D : GenerationDomains}, ∀ {L : FiniteSourceMetricLift}, ∀ {A : FinitePhysicalRayFlow}, ∀ (p : GenerationParam k), (p ∈ B.nearby) → (IsCartanGenerationWitness P a W) → (IsCartanMetricJets a W J) → (IsLaunchAnalyticNormalization P a W B) → (IsLaunchFiniteMetricTransport N P (a.label p) D L A) → ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (S : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (IsActualCentralStorage D (Y 0) (S 0)) → (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P
      (generationRayForms (generationPhysicalRay P (a.label p) L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P (a.label p) L A ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε)) → ∀ (H : FormalNormalMetric.Metric (JetAlgebra N)), (IsFiniteGenerationMetric N (a.label p) (a.input p) H) → (∀ i j d, ∃ G : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, G ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
      MvPowerSeries.coeff d (H i j) = jetTrunc N (fun ε => MvPowerSeries.coeff d (G ε i j))) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => L.metric z.1 z.2 i j) (0,0)) → ∀ (i : K5Chart), (∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle (Y 0) i q‖ < D.directionRadius) → (∃ q : K5Dir, ‖q‖ < B.D.directionRadius ∧
      ‖centralStoredAngle (B.Y p 0) i q‖ < B.D.directionRadius) → (∀ z, CompactModelSky z → ∀ᶠ v in 𝓝 z,
      jetTruncVec N (fun ε => moserAtAmplitude Y i false (ε,v)) =
        jetTruncVec N (fun ε => moserAtAmplitude (B.Y p) i false (ε,v))) → ∀ (q : K5Dir), ‖q‖ ≤ 1 →
      let Uf := fun t : ℂ × (Point × K5Dir) => preEvaluationOldAngle (Y t.1) i t.2.1 t.2.2
      let Uc := fun t : ℂ × (Point × K5Dir) => preEvaluationOldAngle (B.Y p t.1) i t.2.1 t.2.2
      AnalyticAt ℂ Uf (0,0,q) ∧ AnalyticAt ℂ Uc (0,0,q) ∧
      ∀ᶠ v : Point × K5Dir in 𝓝 (0,q),
        jetTruncVec N (fun ε => Uf (ε,v)) = jetTruncVec N (fun ε => Uc (ε,v)) ∧
        jetTrunc N (fun ε => Y ε (.graphBeforeEvaluation i) v) =
          jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) v)

end ProjectiveTwistorEinsteinGerms.Cards
