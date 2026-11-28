module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The encoder coefficients are exactly the manuscript formulas: at fiber degree
`n = r + 4` the coefficient of `F₂[U⁺]` is `U⁺_{r;a,j}/((r+4-a)! a!)`, it vanishes for
`n < 4`; at `n = r` the coefficient of `F₋₆[U⁻]` is `U⁻_{r;a,j}/((r-a)! a!)`. -/
def T_3_1_residue_encoder_formula : Prop :=
  (∀ (U : (r : ℕ) → Spinor.FreePlus ℂ r) (r a j : ℕ),
    residuePlusArray U (r + 4) a j =
      residuePlusComp r (U r) a j /
        (((Nat.factorial (r + 4 - a) * Nat.factorial a : ℕ)) : ℂ)) ∧
  (∀ (U : (r : ℕ) → Spinor.FreePlus ℂ r) (n a j : ℕ), n < 4 → residuePlusArray U n a j = 0) ∧
  (∀ (U : (r : ℕ) → Spinor.FreeMinus ℂ r) (r a j : ℕ),
    residueMinusArray U r a j =
      residueMinusComp r (U r) a j / (((Nat.factorial (r - a) * Nat.factorial a : ℕ)) : ℂ))

end ProjectiveTwistorEinsteinGerms.Cards
