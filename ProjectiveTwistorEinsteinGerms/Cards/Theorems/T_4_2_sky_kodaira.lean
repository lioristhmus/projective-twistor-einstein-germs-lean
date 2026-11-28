module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The contact Kodaira map of the skies (Proposition 4.2, manuscript 598: the point-family
derivative is `v ↦ [k ↦ g(k, v)]`): for `‖x‖ < r/5` and every hit chart `j` containing the sky
point `(a, b, z)`, `skyKod(v) = skyTwist · g_x(F(x)(λ ⊗ π), v)` with `λ ⊗ π = nullDir (a, b) z`. -/
def T_4_2_sky_kodaira : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ x : MPt, ‖x‖ < r / 5 → ∀ (v : MPt) (a b : Bool) (z : ℂ × ℂ) (j : ι),
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
        (skyFamily F γ Tm r e x a b z) j →
      skyKod φ (hilbertForm g F e) (skyFamily F γ Tm r e) x v a b z j =
        skyTwist F γ Tm r e φ x a b z j * metricPair (g x) ((F x).mulVec (nullDir (a, b) z)) v

end ProjectiveTwistorEinsteinGerms.Cards
