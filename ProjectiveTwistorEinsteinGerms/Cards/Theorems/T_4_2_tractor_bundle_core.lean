module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The tractor bundle of the canonical ray geometry (manuscript 600–601), in the core form.
Under `IsHitFlowData g F γ ρ₀ R K T`, a tractor transport `P` on `(R, K, T)`, `0 < r ≤ R`,
`3r ≤ Tm ≤ T` and `IsHitTransition F γ Tm r e φ`, on the hit charts `U i = canonChart r (e i)`
with overlaps `O i j = hitOverlap …` and transitions `G = tractorTransition F γ P Tm e φ`:
`G` is a rank-six holomorphic bundle, `H = trFormMatAt metric` (constant) is a compatible
nondegenerate quadratic form with `bundleForm H = trForm`, `I = (1, 0, -Λ/6)` is a holomorphic
section, `(Y, T) = ((0,0,1), (0, nullDir, 0))` is a holomorphic affine line subbundle, the
pairings of `I, Y, T` are those of Definition 2.2 on the charts, and on each overlap the
transition is the transport at a hit time of the hit with velocity factor
`(hitContactScale …)⁻¹`, read in the frames `(1, F, 1)`. (The sky family, the frame conditions of
`IsRayFrameAt`, the conditions (D8), (D9), (R-a), (R-b) and the identification with the quotient
of the manuscript are not included; `P` is assumed, its existence is
`T_4_2_tractor_transport_exists`.) -/
def T_4_2_tractor_bundle_core : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    IsHoloBundle (fun i => canonChart r (e i)) (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ 6
      (tractorTransition F γ P Tm e φ) ∧
    IsBundleQuadForm (fun i => canonChart r (e i)) (fun i j => hitOverlap F γ Tm r (e i) (e j))
      φ (tractorTransition F γ P Tm e φ) tractorChartForm ∧
    IsBundleSectionOn (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
      (tractorTransition F γ P Tm e φ) (fun i => canonChart r (e i)) (tractorI Λ) ∧
    IsAffineLineSubbundle (fun i => canonChart r (e i))
      (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ (tractorTransition F γ P Tm e φ)
      tractorY (tractorT e) ∧
    (∀ (i : ι) (w : Fin 5 → ℂ) (u u' : Fin 6 → ℂ),
      bundleForm (tractorChartForm i w) u u' = trForm u u') ∧
    (∀ (i : ι) (w : Fin 5 → ℂ),
      bundleForm (tractorChartForm i w) (tractorI Λ i w) (tractorI Λ i w) = -Λ / 3 ∧
      bundleForm (tractorChartForm i w) (tractorY i w) (tractorY i w) = 0 ∧
      bundleForm (tractorChartForm i w) (tractorY i w) (tractorT e i w) = 0 ∧
      bundleForm (tractorChartForm i w) (tractorT e i w) (tractorT e i w) = 0 ∧
      bundleForm (tractorChartForm i w) (tractorI Λ i w) (tractorY i w) = 1 ∧
      bundleForm (tractorChartForm i w) (tractorI Λ i w) (tractorT e i w) = 0) ∧
    ∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j), ∃ τ : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
        (hitContactScale F γ Tm e φ i j w)⁻¹ τ ∧
      ∀ u : Fin 6 → ℂ, trFrame (F (hitBase (e j) (φ i j w)))
          ((tractorTransition F γ P Tm e φ i j w).mulVec u) =
        (P (hitBase (e i) w) (canonDir F (e i) w) τ).mulVec (trFrame (F (hitBase (e i) w)) u)

end ProjectiveTwistorEinsteinGerms.Cards
