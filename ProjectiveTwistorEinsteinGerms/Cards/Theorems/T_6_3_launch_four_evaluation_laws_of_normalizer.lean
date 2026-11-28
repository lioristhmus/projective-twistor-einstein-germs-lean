module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- The four-evaluation laws of a stored family that satisfies the successor chart
normalization for amplitudes near zero. -/
def T_6_3_launch_four_evaluation_laws_of_normalizer : Prop :=
  ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (Tc : ℝ), (0 ≤ Tc) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (W : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (physical : ℂ → RayTuple K5Chart), ∀ (normalized : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (∀ s, StoredRayAnalyticOn base Tc D W s) → (IsActualCentralStorage D (W p 0) (normalized 0)) → (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsLaunchChartNormalization P D (W p ε) (physical ε) (normalized ε)) → StoredFourEvaluationLaws (W p)

end ProjectiveTwistorEinsteinGerms.Cards
