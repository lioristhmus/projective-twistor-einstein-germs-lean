module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- Local form of the sky family near a sky point (Proposition 4.2, manuscript 596): let
`c = skyChart a b z` be the normalized chart of `(a, b, z)` and `ζ̃(z')` the coordinates of the
point `(a, b, z')` in the chart `c` (`z'_i` or `z'_i⁻¹` in each factor). Then `ζ̃(z) = skyCoord a b z`,
and for `(x', z')` near `(x, z)` (with `‖x‖ < r/5`): `‖x'‖ < r/5`, `‖ζ̃(z')‖ < 5/4`, and the sky point
`Q x' a b z'` is the same point of the hit chart atlas as the branch hit
`(c, skyBranch x' c ζ̃(z'))`. -/
def T_4_2_sky_local : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ), ‖x‖ < r / 5 →
      ((if (skyChart a b z).1 = a then z.1 else z.1⁻¹),
        (if (skyChart a b z).2 = b then z.2 else z.2⁻¹)) = skyCoord a b z ∧
      ∀ᶠ y in 𝓝 ((x, z) : MPt × (ℂ × ℂ)),
        ‖y.1‖ < r / 5 ∧
        ‖(if (skyChart a b z).1 = a then y.2.1 else y.2.1⁻¹)‖ < 5 / 4 ∧
        ‖(if (skyChart a b z).2 = b then y.2.2 else y.2.2⁻¹)‖ < 5 / 4 ∧
        AtlasSame (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
          (skyFamily F γ Tm r e y.1 a b y.2)
          (e.symm (skyChart a b z), (skyBranch F γ Tm r y.1 (skyChart a b z)
            ((if (skyChart a b z).1 = a then y.2.1 else y.2.1⁻¹),
              (if (skyChart a b z).2 = b then y.2.2 else y.2.2⁻¹))).1)

end ProjectiveTwistorEinsteinGerms.Cards
