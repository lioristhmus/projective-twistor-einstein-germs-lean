module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Gluing of the sky branches with their velocity factors (Proposition 4.2, manuscript 594,
596): for two representatives `(c, z)`, `(c', z')` of the same point of `ℙ¹ × ℙ¹` (coordinates of
norm `< 5/4`) and `‖x‖ < r/5`, the branch hits are the same point of the hit chart atlas, and the
branch velocity factors `s_c`, `s_{c'}` and the hit transition velocity factor `hitSpeed` satisfy
`(s_c · hitSpeed(c, c', w_c)) • nullDir c' z' = s_{c'} • nullDir c z`. -/
def T_4_2_sky_glue_speed : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ (x : Point) (c c' : Bool × Bool) (z z' : ℂ × ℂ), ‖x‖ < r / 5 →
      ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → ‖z'.1‖ < 5 / 4 → ‖z'.2‖ < 5 / 4 →
      P1P1Same c.1 c.2 z c'.1 c'.2 z' →
      AtlasSame (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ
        (e.symm c, (skyBranch F γ Tm r x c z).1) (e.symm c', (skyBranch F γ Tm r x c' z').1) ∧
      ((skyBranch F γ Tm r x c z).2.1 *
        hitSpeed F γ Tm e φ (e.symm c) (e.symm c') (skyBranch F γ Tm r x c z).1) •
          nullDir c' z' = (skyBranch F γ Tm r x c' z').2.1 • nullDir c z

end ProjectiveTwistorEinsteinGerms.Cards
