module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The evaluation norm is the least upper bound of the evaluations on the closed
Hermitian unit balls: `‖U‖_ev ≤ K` exactly when `|U(ξ^·, π^·)| ≤ K` for all
`|ξ|, |π| ≤ 1` (both chiralities). In particular the supremum is not a default value. -/
def T_3_1_residue_ev_norm_pointwise : Prop :=
  (∀ (r : ℕ) (U : Spinor.FreePlus ℂ r) (K : ℝ),
    residueEvNormPlus r U ≤ K ↔
      ∀ ξ π : Spinor.Space ℂ, ResidueUnitBall ξ → ResidueUnitBall π →
        ‖Spinor.mixedEvaluation ℂ (r + 4) r ξ π U‖ ≤ K) ∧
  (∀ (r : ℕ) (U : Spinor.FreeMinus ℂ r) (K : ℝ),
    residueEvNormMinus r U ≤ K ↔
      ∀ ξ π : Spinor.Space ℂ, ResidueUnitBall ξ → ResidueUnitBall π →
        ‖Spinor.mixedEvaluation ℂ r (r + 4) ξ π U‖ ≤ K)

end ProjectiveTwistorEinsteinGerms.Cards
