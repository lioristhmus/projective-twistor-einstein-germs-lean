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

open Filter Metric Set
open scoped Topology

/-- An actual physical hit and one marked seed at each small amplitude
fill a common amplitude and spatial neighborhood in the stored overlap.
The atlas closed-graph condition is applied with both limits in the charts. -/
def T_6_3_stored_overlap_germ_of_marked_seed : Prop :=
  ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (r : ℝ), (0 ≤ r) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (physical : ℂ → RayTuple K5Chart), ∀ (S : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (∀ s, StoredRayAnalyticOn base r D Y s) → (IsActualCentralStorage D (Y p 0) (S 0)) → (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (physical ε)) D (Y p ε) ∧
      IsLaunchChartNormalization P D (Y p ε) (physical ε) (S ε) ∧
      IsStoredRayGeometry D (Y p ε) (S ε)) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (CompactModelSkyOverlap i j z) → (∀ᶠ ε in 𝓝 (0 : ℂ), z ∈ (S ε).2.1 i j) → (let target := fun u : ℂ × P9Pt => (physical u.1).2.2.1 i j (storedMoser (Y p u.1) i false u.2)
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), storedMoser (Y p u.1) i false u.2 ∈ (physical u.1).2.1 i j) →
    target (0,z) = generationFlatToPhysical (k5Transition i j z) → AnalyticAt ℂ target (0,z) →
    ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z),
      u.2 ∈ (S u.1).2.1 i j ∧ u.2 ∈ bufferedConjugatedOverlap D (Y p u.1) (physical u.1) i j)

end ProjectiveTwistorEinsteinGerms.Cards
