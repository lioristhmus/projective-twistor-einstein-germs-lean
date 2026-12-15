module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

/-- The same physical re-hit followed by the inverse stored Moser chart
intertwines the actual raw and normalized point transitions through order
N. Domains are tracked at the moving source argument of the normalized
transition. -/
def T_9_7_actual_rehit_point_square_v1 : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (Λ : ℂ)
    (C : GenerationStage N) (D : GenerationDomains) (L : FiniteSourceMetricLift)
    (A : FinitePhysicalRayFlow) (R : SourceStageReadout)
    (Y : ℂ → StoredRayTuple ℂ) (S : ℂ → RayTuple K5Chart)
    (i j : K5Chart) (z : P9Pt),
    let Phys := generationPhysicalRay P Λ L A
    let old := fun ε => (L.raw ε).2.2.1 i j
    let H := fun ε k => L.chartToPhysical ε k
    let Z := fun ε k w => storedMoser (Y ε) k true (H ε k w)
    let left := fun ε => H ε j (old ε z)
    let right := fun ε => (Phys ε).2.2.1 i j (H ε i z)
    let I := fun p : ℂ × P9Pt => storedMoser (Y p.1) j true p.2
    IsFinitePhysicalRayTransport P Λ C D L A R →
    z ∈ C.overlap i j →
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (Phys ε) (S ε) ∧
      Z ε i z ∈ (S ε).2.1 i j ∧ H ε i z = storedMoser (Y ε) i false (Z ε i z)) →
    AnalyticAt ℂ left 0 → AnalyticAt ℂ right 0 →
    AnalyticAt ℂ I (0, left 0) →
      jetTruncVec N (fun ε => Z ε j (old ε z)) =
        jetTruncVec N (fun ε => (S ε).2.2.1 i j (Z ε i z))

end ProjectiveTwistorEinsteinGerms.Cards

end
