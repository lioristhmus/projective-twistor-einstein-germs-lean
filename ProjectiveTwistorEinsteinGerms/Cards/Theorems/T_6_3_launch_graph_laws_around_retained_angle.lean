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

/-- The sixth graph conjunct of the successor chart normalization, as a joint germ in
position and angle around a retained angle, with the joint analyticity of the
pre-evaluation graph. -/
def T_6_3_launch_graph_laws_around_retained_angle : Prop :=
  ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (Tc : ℝ), (0 ≤ Tc) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (W : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (physical : ℂ → RayTuple K5Chart), ∀ (normalized : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (∀ s, StoredRayAnalyticOn base Tc D W s) → (∀ᶠ s in 𝓝 (0:ℂ),
      IsLaunchChartNormalization P D (W p s) (physical s) (normalized s)) → ∀ (i : K5Chart), ∀ (q : K5Dir), (‖q‖ ≤ 1) → AnalyticAt ℂ (fun z : ℂ × (MPt × K5Dir) => W p z.1 (.graphBeforeEvaluation i) z.2) (0,0,q) ∧
    ∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), ∀ᶠ s in 𝓝 (0:ℂ),
      W p s (.graph i) z = W p s (.graphBeforeEvaluation i) (storedEval (W p s) true z.1,z.2)

end ProjectiveTwistorEinsteinGerms.Cards
