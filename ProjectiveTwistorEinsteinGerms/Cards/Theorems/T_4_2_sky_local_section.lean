module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- A local section of the sky branch (Proposition 4.2, manuscript 596): for
`‖x‖ < r/5` and direction coordinates `ζ` of norm `< 5/4` in the chart `c`, with branch hit
`(w, s, τ) = skyBranch x c ζ`, there are maps `X` (base points) and `Z` (direction coordinates in
the chart `c`) of `(w', t)` and a time `t₀` with `X (w, t₀) = x`, `Z (w, t₀) = ζ`, both
complex differentiable at `(w, t₀)`, `∂_t X (w, t₀) = s⁻¹ F(x)(nullDir c ζ)`, and for `(w', t)`
near `(w, t₀)`: `‖X‖ < r/5`, both coordinates of `Z` of norm `< 5/4`, and the branch hit of
`(X, Z)` is `w'`. -/
def T_4_2_sky_local_section : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    ∀ (x : Point) (c : Bool × Bool) (ζ : ℂ × ℂ), ‖x‖ < r / 5 → ‖ζ.1‖ < 5 / 4 → ‖ζ.2‖ < 5 / 4 →
      ∃ (X : (Fin 5 → ℂ) × ℂ → Point) (Z : (Fin 5 → ℂ) × ℂ → ℂ × ℂ) (t₀ : ℂ),
        X ((skyBranch F γ Tm r x c ζ).1, t₀) = x ∧ Z ((skyBranch F γ Tm r x c ζ).1, t₀) = ζ ∧
        DifferentiableAt ℂ X ((skyBranch F γ Tm r x c ζ).1, t₀) ∧
        DifferentiableAt ℂ Z ((skyBranch F γ Tm r x c ζ).1, t₀) ∧
        fderiv ℂ X ((skyBranch F γ Tm r x c ζ).1, t₀) (0, 1) =
          ((skyBranch F γ Tm r x c ζ).2.1)⁻¹ • (F x).mulVec (nullDir c ζ) ∧
        ∀ᶠ p in 𝓝 ((skyBranch F γ Tm r x c ζ).1, t₀),
          ‖X p‖ < r / 5 ∧ ‖(Z p).1‖ < 5 / 4 ∧ ‖(Z p).2‖ < 5 / 4 ∧
            (skyBranch F γ Tm r (X p) c (Z p)).1 = p.1

end ProjectiveTwistorEinsteinGerms.Cards
