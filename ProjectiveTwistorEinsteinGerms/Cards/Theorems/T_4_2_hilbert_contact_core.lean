module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The Hilbert form is a holomorphic contact structure on the hit chart atlas
(manuscript 559–579, 581–596). Under `IsHitFlowData g F γ ρ₀ R K T`, `0 < r ≤ R`,
`3r ≤ Tm ≤ T` and `IsHitTransition F γ Tm r e φ`, with `U i = canonChart r (e i)` and
`O i j = hitOverlap F γ Tm r (e i) (e j)`:
`IsHoloContact U O φ (hilbertForm g F e) (hitContactScale F γ Tm e φ)`; the form is
`α_i(w)(δ) = g_y(k̂, hitBase δ)` (the conjunct on `α` of `IsCanonicalRayOf`); and on each
overlap the null geodesic of `w` hits `φ i j w` with velocity factor `(c i j w)⁻¹`
(as in the conjunct on the transitions of `IsCanonicalRayOf`). -/
def T_4_2_hilbert_contact_core : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    IsHoloContact (fun i => canonChart r (e i)) (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
      (hilbertForm g F e) (hitContactScale F γ Tm e φ) ∧
    (∀ i (w δ : Fin 5 → ℂ), hilbertForm g F e i w δ =
      metricPair (g (hitBase (e i) w)) (canonDir F (e i) w) (hitBase (e i) δ)) ∧
    ∀ i j, ∀ w ∈ hitOverlap F γ Tm r (e i) (e j), ∃ τ : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
        (hitContactScale F γ Tm e φ i j w)⁻¹ τ

end ProjectiveTwistorEinsteinGerms.Cards
