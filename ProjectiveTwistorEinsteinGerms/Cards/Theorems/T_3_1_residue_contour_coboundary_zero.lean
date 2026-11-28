module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Flat contour fields of an actual coboundary vanish: let `0 < δ` and `1 < ρ`. If `G` agrees on
the overlap of the standard neighborhood `(δ, ρ)` with the weight-`2` Cech differential
`ζ² a_S(w/ζ, 1/ζ) - a_N(w, ζ)` of cochains `a_N`, `a_S` holomorphic on the chart piece, then
`C⁺[G]_A(x) = 0` for every `x` with `‖x‖ < δ/2` and every index `A`; if `G` agrees there with the
weight-`-6` differential, then `C⁻[G]_B(x) = 0` for every such `x` and every `B`. -/
def T_3_1_residue_contour_coboundary_zero : Prop :=
  (∀ (δ ρ : ℝ) (G : CechPt → ℂ), 0 < δ → 1 < ρ → CechCoboundaryOn 2 δ ρ G →
    ∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2), ∀ A : Fin 4 → Fin 2,
      residueFlatContourPlus G x A = 0) ∧
  (∀ (δ ρ : ℝ) (G : CechPt → ℂ), 0 < δ → 1 < ρ → CechCoboundaryOn (-6) δ ρ G →
    ∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2), ∀ B : Fin 4 → Fin 2,
      residueFlatContourMinus G x B = 0)

end ProjectiveTwistorEinsteinGerms.Cards
