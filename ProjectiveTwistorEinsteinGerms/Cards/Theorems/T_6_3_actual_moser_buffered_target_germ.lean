module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- At a target of the marked sky, the inverse of the actual stored Moser
map is defined on its buffered parents, lands in its source chart and is a
right inverse on a joint amplitude and physical-coordinate neighborhood. -/
def T_6_3_actual_moser_buffered_target_germ : Prop :=
  ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (r : ℝ), (0 ≤ r) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (physical : ℂ → RayTuple K5Chart), ∀ (normalized : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (∀ s, StoredRayAnalyticOn base r D Y s) → (IsActualCentralStorage D (Y p 0) (normalized 0)) → (IsStoredRayGeometry D (Y p 0) (normalized 0)) → (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (physical ε)) D (Y p ε)) → ∀ (i : K5Chart), ∀ (z : P9Pt), (CompactModelSky z) → (let M := moserAtAmplitude (Y p) i false
    let J := moserAtAmplitude (Y p) i true
    ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), generationFlatToPhysical z),
      (∀ q, u.2 ∈ D.core (.moser i true q)) ∧
      J u ∈ D.chart i ∧ M (u.1, J u) = u.2)

end ProjectiveTwistorEinsteinGerms.Cards
