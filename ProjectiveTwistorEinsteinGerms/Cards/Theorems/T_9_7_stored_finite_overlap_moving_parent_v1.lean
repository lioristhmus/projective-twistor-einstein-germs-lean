module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- A joint physical hit neighborhood of a compact model overlap supplies the buffered
normalized overlap on a joint neighborhood. The same overlap also admits a moving
source given by the actual frame change with flat value at the marked point. -/
def T_9_7_stored_finite_overlap_moving_parent_v1 : Prop :=
  ∀ (P : GenerationPresentation) (D : GenerationDomains)
    (Y : ℂ → StoredRayTuple ℂ) (R S : ℂ → RayTuple K5Chart)
    (i j : K5Chart) (z : P9Pt) (Z : ℂ × P9Pt → P9Pt),
    HasCommonSkyBuffer D →
    (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) →
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (R ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (R ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε) ∧
      IsActualCentralStorage D (Y ε) (S ε)) →
    CompactModelSkyOverlap i j z →
    let w := generationFlatToPhysical z
    let v := generationFlatToPhysical (k5Transition i j z)
    let φ := physicalContactMap R i j
    let good := fun p : ℂ × P9Pt =>
      p.2 ∈ (S p.1).2.1 i j ∧ p.2 ∈ bufferedConjugatedOverlap D (Y p.1) (R p.1) i j
    (∀ᶠ p : ℂ × P9Pt in 𝓝 (0, w), p.2 ∈ (R p.1).2.1 i j) →
    φ (0, w) = v → AnalyticAt ℂ φ (0, w) →
    ContinuousAt Z (0, z) → Z (0, z) = z →
    AnalyticAt ℂ (moserAtAmplitude Y j true) (0, v) ∧
    (∀ᶠ p in 𝓝 (0, z), good p) ∧ (∀ᶠ p in 𝓝 (0, z), good (p.1, Z p))

end ProjectiveTwistorEinsteinGerms.Cards

end
