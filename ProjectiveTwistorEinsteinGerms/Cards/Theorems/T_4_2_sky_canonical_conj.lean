module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The sky family satisfies the sky conjunct of `IsCanonicalRayOf` with `r₁ = r/5`: for
`‖x‖ < r/5` and every `(a, b, z)`, the sky point lies in its chart domain and is the hit, with a
nonzero velocity factor, of the geodesic from `x` with initial velocity `F(x)(λ ⊗ π)` in the
chart of `ℙ¹ × ℙ¹` where the point has coordinates of norm `≤ 1`. -/
def T_4_2_sky_canonical_conj : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    ∀ x : Point, ‖x‖ < r / 5 → ∀ (a b : Bool) (z : ℂ × ℂ),
      (skyFamily F γ Tm r e x a b z).2 ∈ canonChart r (e (skyFamily F γ Tm r e x a b z).1) ∧
      ∃ s τ : ℂ, s ≠ 0 ∧
        canonHitAt F γ Tm x
          ((F x).mulVec (nullDir ((p1Normal a z.1).1, (p1Normal b z.2).1)
            ((p1Normal a z.1).2, (p1Normal b z.2).2)))
          (e (skyFamily F γ Tm r e x a b z).1) (skyFamily F γ Tm r e x a b z).2 s τ

end ProjectiveTwistorEinsteinGerms.Cards
