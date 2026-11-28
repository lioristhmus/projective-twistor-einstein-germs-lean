module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Flat massless equations for flat contour fields: if `F` is holomorphic on the overlap of
the standard neighborhood `(δ, ρ)`, then on the ball `‖x‖ < δ/2`,
`∂_{0A'} C⁺_{1BCD} = ∂_{1A'} C⁺_{0BCD}` (that is `ε^{AB} ∂_{AA'} C⁺_{BCDE} = 0`) and
`∂_{A0'} C⁻_{1'B'C'D'} = ∂_{A1'} C⁻_{0'B'C'D'}` (that is `ε^{A'B'} ∂_{AA'} C⁻_{B'C'D'E'} = 0`),
with `∂_{AA'}` the derivative along the coordinate direction of `x^{AA'}`. -/
def T_3_1_residue_flat_contour_massless : Prop :=
  ∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F →
    (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2), ∀ (A' : Fin 2) (B : Fin 3 → Fin 2),
      fderiv ℂ (fun y => residueFlatContourPlus F y (Matrix.vecCons 1 B)) x
          (residueFlatUnit 0 A') =
        fderiv ℂ (fun y => residueFlatContourPlus F y (Matrix.vecCons 0 B)) x
          (residueFlatUnit 1 A')) ∧
    (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2), ∀ (A : Fin 2) (B : Fin 3 → Fin 2),
      fderiv ℂ (fun y => residueFlatContourMinus F y (Matrix.vecCons 1 B)) x
          (residueFlatUnit A 0) =
        fderiv ℂ (fun y => residueFlatContourMinus F y (Matrix.vecCons 0 B)) x
          (residueFlatUnit A 1))

end ProjectiveTwistorEinsteinGerms.Cards
