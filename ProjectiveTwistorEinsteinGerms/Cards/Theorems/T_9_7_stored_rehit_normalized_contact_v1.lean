module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

/-- In the same finite normalization, the stored inverse Moser chart
applied to the physical re-hit is a contact change of frame through order
N. Both its point map and multiplier have the identity for their flat
germ. -/
def T_9_7_stored_rehit_normalized_contact_v1 : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (Λ : ℂ) (D : GenerationDomains)
    (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (Y : ℂ → StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt),
    let H := fun ε => L.chartToPhysical ε i
    let M := fun ε => storedMoser (Y ε) i false
    let Z := fun (ε : ℂ) w => storedMoser (Y ε) i true (H ε w)
    let slope := fun ε => L.affineSlope ε i z
    let h := fun ε => hilbertForm (L.metric ε) (A.frame ε) P.physicalChart i
    let c := fun (ε : ℂ) w => generationHilbertFrameSign i /
      (L.affineSlope ε i w * Y ε (.moserMultiplier i false) (Z ε w))
    HasCommonSkyBuffer D → z ∈ D.chart i →
    (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P
      (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε)) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => H p.1 p.2) (0, z) →
    H 0 =ᶠ[𝓝 z] M 0 →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => L.affineSlope p.1 i p.2) (0, z) →
    slope 0 ≠ 0 →
    (∀ v : P9Pt, jetTrunc N (fun ε => slope ε * h ε (H ε z)
      (fderiv ℂ (H ε) z v)) = algebraMap ℂ (JetAlgebra N) (k5Alpha z v)) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => Z p.1 p.2) (0, z) ∧
      Z 0 =ᶠ[𝓝 z] id ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => c p.1 p.2) (0, z) ∧ c 0 z = 1 ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), Z ε z ∈ D.chart i ∧
        ∀ᶠ w in 𝓝 z, H ε w = M ε (Z ε w)) ∧
      ∀ v : P9Pt, jetTrunc N (fun ε => k5Alpha (Z ε z) (fderiv ℂ (Z ε) z v)) =
        jetTrunc N (fun ε => c ε z) * algebraMap ℂ (JetAlgebra N) (k5Alpha z v)

end ProjectiveTwistorEinsteinGerms.Cards

end
