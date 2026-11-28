module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- Project the actual normalizer laws to a joint source neighborhood.
The marked source and target both belong to their correct chart domains. -/
def T_6_3_actual_moser_inverse_data : Prop :=
  ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (r : ℝ), (0 ≤ r) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (W : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (physical : ℂ → RayTuple K5Chart), ∀ (normalized : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (∀ s, StoredRayAnalyticOn base r D W s) → (IsActualCentralStorage D (W p 0) (normalized 0)) → (IsStoredRayGeometry D (W p 0) (normalized 0)) → (∀ᶠ s in 𝓝 (0:ℂ), IsPrescribedMoser P (generationRayForms (physical s)) D (W p s)) → ∀ (i : K5Chart), ∀ (z : P9Pt), (CompactModelSky z) → (let M := moserAtAmplitude (W p) i false
    let J := moserAtAmplitude (W p) i true
    let w := generationFlatToPhysical z
    M (0,z) = w ∧ AnalyticAt ℂ M (0,z) ∧ AnalyticAt ℂ J (0,w) ∧
    ∀ᶠ a in 𝓝 ((0:ℂ),z), J (a.1,M a) = a.2)

end ProjectiveTwistorEinsteinGerms.Cards
