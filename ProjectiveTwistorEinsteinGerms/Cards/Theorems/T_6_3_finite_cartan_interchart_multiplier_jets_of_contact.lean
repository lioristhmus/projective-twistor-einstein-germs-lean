module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- The contact transition comparison on the selected finite and Cartan
overlaps determines both stored interchart multipliers on the same germs. -/
def T_6_3_finite_cartan_interchart_multiplier_jets_of_contact : Prop :=
  ∀ {k : ℕ}, ∀ {N : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {W : CartanGenerationWitness k}, ∀ (p : GenerationParam k), (p ∈ a.base) → (IsCartanGenerationWitness P a W) → ∀ (B : AnalyticGenerationNormalization k), (IsLaunchAnalyticNormalization P a W B) → (p ∈ B.nearby) → ∀ (D : GenerationDomains), ∀ (L : FiniteSourceMetricLift), ∀ (A : FinitePhysicalRayFlow), ∀ (S : ℂ → RayTuple K5Chart), ∀ (Y : ℂ → StoredRayTuple ℂ), (HasCommonSkyBuffer D) → (IsLaunchFiniteMetricTransport N P (a.label p) D L A) → (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) → ∀ (X : StoredRayTuple (JetAlgebra N)), (∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x)) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (let physical := generationPhysicalRay P (a.label p) L A
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (physical ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (physical ε) (S ε) ∧ IsStoredRayGeometry D (Y ε) (S ε)) →
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), u.2 ∈ (S u.1).2.1 i j ∧
      u.2 ∈ bufferedConjugatedOverlap D (Y u.1) (physical u.1) i j) →
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), u.2 ∈ (B.ray p u.1).2.1 i j ∧
      u.2 ∈ bufferedConjugatedOverlap B.D (B.Y p u.1) (W.ray p u.1) i j) →
    AnalyticAt ℂ (fun u : ℂ × P9Pt => (physical u.1).2.2.1 i j u.2)
      (0,storedMoser (Y 0) i false z) →
    AnalyticAt ℂ (fun u : ℂ × P9Pt => (W.ray p u.1).2.2.1 i j u.2)
      (0,storedMoser (B.Y p 0) i false z) →
    (∀ q : Fin 5, X (.contact i j q) =ᶠ[𝓝 z] fun w => jetTrunc N (fun ε => B.Y p ε (.contact i j q) w)) →
    ∀ inv : Bool, X (.multiplier i j inv) =ᶠ[𝓝 z] fun w =>
      jetTrunc N (fun ε => B.Y p ε (.multiplier i j inv) w))

end ProjectiveTwistorEinsteinGerms.Cards
