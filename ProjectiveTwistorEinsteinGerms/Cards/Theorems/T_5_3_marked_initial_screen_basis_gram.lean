module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_marked_initial_screen_basis

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Internal auxiliary card (Proposition 5.3, marked null screen frame): if
`Aᵀ M A = metric`, then for every chart `c` and direction `z` the basis
`B = markedInitialScreenBasis A c z` has first column `A (nullDir c z)`, nonzero determinant,
and Gram matrix `Bᵀ M B` equal to the swap matrix of the indices `(0,0)` and `(0,1)`. -/
def T_5_3_marked_initial_screen_basis_gram : Prop :=
  ∀ (M A : Matrix Index Index ℂ), A.transpose*M*A = metric →
    ∀ (c : Bool × Bool) (z : ℂ × ℂ),
    (let B := markedInitialScreenBasis A c z;
    B.col (0,0) = A.mulVec (nullDir c z) ∧ B.det ≠ 0 ∧
      B.transpose * M * B = Matrix.of (fun i j : Index => if j = Equiv.swap (0,0) (0,1) i then 1 else 0))

end ProjectiveTwistorEinsteinGerms.Cards
