module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

/-- The same inverse Moser chart applied at the actual physical re-hit
gives a finite raw-to-normalized contact map. Its multiplier uses the
actual stored affine slope and the forward Moser multiplier. -/
def T_9_7_stored_rehit_moser_contact_multiplier_v1 : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (Λ : ℂ) (D : GenerationDomains)
    (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (Y : ℂ → StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt),
    let H := fun ε => L.chartToPhysical ε i
    let M := fun ε => storedMoser (Y ε) i false
    let Z := fun (ε : ℂ) w => storedMoser (Y ε) i true (H ε w)
    let slope := fun ε => L.affineSlope ε i z
    let μ := fun ε => Y ε (.moserMultiplier i false) (Z ε z)
    let sg := generationHilbertFrameSign i
    let h := fun ε => hilbertForm (L.metric ε) (A.frame ε) P.physicalChart i
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P
      (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), Z ε z ∈ D.chart i ∧
      (∀ᶠ w in 𝓝 z, H ε w = M ε (Z ε w))) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => Z p.1 p.2) (0, z) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => M p.1 p.2) (0, Z 0 z) →
    AnalyticAt ℂ slope 0 → slope 0 ≠ 0 → AnalyticAt ℂ μ 0 →
    (∀ v : P9Pt, jetTrunc N (fun ε => slope ε * h ε (H ε z)
      (fderiv ℂ (H ε) z v)) = algebraMap ℂ (JetAlgebra N) (k5Alpha z v)) →
    let c := fun ε => sg / (slope ε * μ ε)
    AnalyticAt ℂ c 0 ∧ c 0 ≠ 0 ∧
      ∀ v : P9Pt,
        jetTrunc N (fun ε => k5Alpha (Z ε z) (fderiv ℂ (Z ε) z v)) =
          jetTrunc N c * algebraMap ℂ (JetAlgebra N) (k5Alpha z v)

end ProjectiveTwistorEinsteinGerms.Cards

end
