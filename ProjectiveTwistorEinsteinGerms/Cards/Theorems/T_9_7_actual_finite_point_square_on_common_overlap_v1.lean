module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

/-- The physical re-hit point square holds on one spatial germ around the
compact model overlap. The buffered normalized overlap contains both the
fixed source and the image of the actual re-hit frame change. -/
def T_9_7_actual_finite_point_square_on_common_overlap_v1 : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (Λ : ℂ)
    (C : GenerationStage N) (D : GenerationDomains) (L : FiniteSourceMetricLift)
    (A : FinitePhysicalRayFlow) (Q : SourceStageReadout)
    (Y : ℂ → StoredRayTuple ℂ) (S : ℂ → RayTuple K5Chart)
    (i j : K5Chart) (z : P9Pt),
    let R := generationPhysicalRay P Λ L A
    let raw := fun p : ℂ × P9Pt => (L.raw p.1).2.2.1 i j p.2
    let H := fun k (p : ℂ × P9Pt) => L.chartToPhysical p.1 k p.2
    let Z := fun k (p : ℂ × P9Pt) => storedMoser (Y p.1) k true (H k p)
    let φ := physicalContactMap R i j
    let w := generationFlatToPhysical z
    let z' := k5Transition i j z
    let v := generationFlatToPhysical z'
    IsFinitePhysicalRayTransport P Λ C D L A Q →
    HasCommonSkyBuffer D →
    (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) →
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (R ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (R ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε) ∧
      IsActualCentralStorage D (Y ε) (S ε)) →
    CompactModelSkyOverlap i j z → IsOpen (C.overlap i j) → z ∈ C.overlap i j →
    (∀ᶠ p : ℂ × P9Pt in 𝓝 (0, w), p.2 ∈ (R p.1).2.1 i j) →
    φ (0, w) = v → AnalyticAt ℂ φ (0, w) →
    AnalyticAt ℂ raw (0, z) → raw (0, z) = z' →
    AnalyticAt ℂ (H i) (0, z) → H i (0, z) = w →
    AnalyticAt ℂ (H j) (0, z') → H j (0, z') = v →
    ContinuousAt (Z i) (0, z) → Z i (0, z) = z →
    (∀ y ∈ C.overlap i j, ∀ᶠ ε in 𝓝 (0 : ℂ),
      H i (ε, y) = storedMoser (Y ε) i false (Z i (ε, y))) →
    (∀ᶠ q : ℂ × P9Pt in 𝓝 (0, z),
      q.2 ∈ (S q.1).2.1 i j ∧ q.2 ∈ bufferedConjugatedOverlap D (Y q.1) (R q.1) i j) ∧
    (∀ᶠ y in 𝓝 z, jetTruncVec N (fun ε => Z j (ε, raw (ε, y))) =
      jetTruncVec N (fun ε => (S ε).2.2.1 i j (Z i (ε, y))))

end ProjectiveTwistorEinsteinGerms.Cards

end
