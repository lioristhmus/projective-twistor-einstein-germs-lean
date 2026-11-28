module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Total symmetry of flat contour fields: if `F` is holomorphic on the overlap of the
standard neighborhood `(δ, ρ)`, then on the ball `‖x‖ < δ/2` the components of `C⁺[F]` and
of `C⁻[F]` are unchanged by any permutation of their four indices. (For `C⁺` this is the
symmetry of the fourth fiber derivative; for `C⁻` it holds for every `x`.) -/
def T_3_1_residue_flat_contour_symm : Prop :=
  ∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F →
    (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2),
      ∀ (A : Fin 4 → Fin 2) (σ : Equiv.Perm (Fin 4)),
        residueFlatContourPlus F x (A ∘ σ) = residueFlatContourPlus F x A) ∧
    (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2),
      ∀ (B : Fin 4 → Fin 2) (σ : Equiv.Perm (Fin 4)),
        residueFlatContourMinus F x (B ∘ σ) = residueFlatContourMinus F x B)

end ProjectiveTwistorEinsteinGerms.Cards
