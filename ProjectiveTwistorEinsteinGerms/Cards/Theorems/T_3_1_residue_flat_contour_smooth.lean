module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Smoothness of flat contour fields: if `F` is holomorphic on the overlap of the standard
neighborhood `(δ, ρ)` (`0 < δ`, `1 < ρ`), then every component of the flat contour fields
`C⁺[F]` and `C⁻[F]` is `n` times complex differentiable on the ball `‖x‖ < δ/2` around
`x = 0`, for every finite `n`. (For `‖x‖ < δ/2` and `|ζ| = 1` the point `(xπ, ζ)` lies in the
overlap, since `|x^{A0'} + x^{A1'} ζ| ≤ 2‖x‖`.) -/
def T_3_1_residue_flat_contour_smooth : Prop :=
  ∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F →
    (∀ (A : Fin 4 → Fin 2) (n : ℕ),
      ContDiffOn ℂ n (fun x => residueFlatContourPlus F x A)
        (Metric.ball (0 : ResidueFlatPoint) (δ / 2))) ∧
    (∀ (B : Fin 4 → Fin 2) (n : ℕ),
      ContDiffOn ℂ n (fun x => residueFlatContourMinus F x B)
        (Metric.ball (0 : ResidueFlatPoint) (δ / 2)))

end ProjectiveTwistorEinsteinGerms.Cards
