module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_formula

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_encoder_formula_v1 : T_3_1_residue_encoder_formula := by
  unfold T_3_1_residue_encoder_formula
  refine ⟨?_, ?_, ?_⟩
  · intro U r a j
    have h4 : 4 ≤ r + 4 := Nat.le_add_left 4 r
    have hr : r + 4 - 4 = r := Nat.add_sub_cancel r 4
    show (if 4 ≤ r + 4 then
        residuePlusComp (r + 4 - 4) (U (r + 4 - 4)) a j /
          (((Nat.factorial (r + 4 - a) * Nat.factorial a : ℕ)) : ℂ) else 0) = _
    rw [ite_eq_left h4, hr]
  · intro U n a j hn
    exact ite_eq_right (by omega)
  · intro U r a j
    rfl

end ProjectiveTwistorEinsteinGerms.Cards
