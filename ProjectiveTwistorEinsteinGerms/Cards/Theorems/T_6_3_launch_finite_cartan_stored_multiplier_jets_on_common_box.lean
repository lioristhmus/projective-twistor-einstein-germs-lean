module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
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

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- Successor copy (block TC) of `finiteCartanStoredMultiplierJets_on_commonBox`
(moser-field/stage-moser-multiplier-v002): only the normalization predicates are
replaced; the proof text is unchanged.
The already stored finite components have the same forward and inverse
Moser multiplier jets as the Cartan normalization. The common metric/frame
box belongs to the very finite lift and chart flow used in this prescription.
The stored forward map is read on its own buffered parent on both sides. -/
def T_6_3_launch_finite_cartan_stored_multiplier_jets_on_common_box : Prop :=
  ∀ {k : ℕ}, ∀ {N : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {W : CartanGenerationWitness k}, ∀ (p : GenerationParam k), (p ∈ a.base) → (IsCartanGenerationWitness P a W) → ∀ (B : AnalyticGenerationNormalization k), (IsLaunchAnalyticNormalization P a W B) → (p ∈ B.nearby) → ∀ (D : GenerationDomains), ∀ (L : FiniteSourceMetricLift), ∀ (A : FinitePhysicalRayFlow), ∀ (normalized : ℂ → RayTuple K5Chart), ∀ (Y : ℂ → StoredRayTuple ℂ), (HasCommonSkyBuffer D) → (IsLaunchFiniteMetricTransport N P (a.label p) D L A) → (IsActualCentralStorage D (Y 0) (normalized 0)) → (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) → (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P (a.label p) L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P (a.label p) L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P (a.label p) L A ε) (normalized ε)) → ∀ (X : StoredRayTuple (JetAlgebra N)), (∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x)) → (∀ (i : K5Chart) (j : Fin 5) (z : P9Pt), CompactModelSky z →
      X (.moser i false j) =ᶠ[𝓝 z] fun x => jetTrunc N (fun ε => B.Y p ε (.moser i false j) x)) → ∀ (r : ℝ), (0 < r) → (∀ a b,
      let U := ball (0 : ℂ) r ×ˢ ball (0 : Point) r
      AnalyticOnNhd ℂ (fun t : ℂ × Point => L.metric t.1 t.2 a b) U ∧
      AnalyticOnNhd ℂ (fun t : ℂ × Point => W.metric p t.1 t.2 a b) U ∧
      AnalyticOnNhd ℂ (fun t : ℂ × Point => A.frame t.1 t.2 a b) U ∧
      AnalyticOnNhd ℂ (fun t : ℂ × Point => W.frame p t.1 t.2 a b) U) → (∀ x ∈ ball (0 : Point) r, ∀ a b,
      jetTrunc N (fun ε => L.metric ε x a b) = jetTrunc N (fun ε => W.metric p ε x a b) ∧
      jetTrunc N (fun ε => A.frame ε x a b) = jetTrunc N (fun ε => W.frame p ε x a b)) → ∀ (i : K5Chart) (inv : Bool) (z : P9Pt), CompactModelSky z →
      X (.moserMultiplier i inv) =ᶠ[𝓝 z] fun x => jetTrunc N (fun ε => B.Y p ε (.moserMultiplier i inv) x)

end ProjectiveTwistorEinsteinGerms.Cards
