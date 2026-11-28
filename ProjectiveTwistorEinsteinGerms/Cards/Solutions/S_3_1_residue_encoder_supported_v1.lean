module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_supported

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_encoder_supported_v1.plus_comp_zero (r : ℕ) (V : Spinor.FreePlus ℂ r)
    (a j : ℕ) (h : ¬ (a ≤ r + 4 ∧ j ≤ r)) : residuePlusComp r V a j = 0 :=
  dite_eq_right h

theorem S_3_1_residue_encoder_supported_v1.minus_comp_zero (r : ℕ) (V : Spinor.FreeMinus ℂ r)
    (a j : ℕ) (h : ¬ (a ≤ r ∧ j ≤ r + 4)) : residueMinusComp r V a j = 0 :=
  dite_eq_right h

theorem S_3_1_residue_encoder_supported_v1 : T_3_1_residue_encoder_supported := by
  unfold T_3_1_residue_encoder_supported
  refine ⟨?_, ?_⟩
  · intro U n a j hn
    have hn' : ¬ (a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - 2 - 2) := hn
    by_cases h4 : 4 ≤ n
    · have hc : residuePlusComp (n - 4) (U (n - 4)) a j = 0 :=
        S_3_1_residue_encoder_supported_v1.plus_comp_zero (n - 4) (U (n - 4)) a j
          (by omega)
      show (if 4 ≤ n then
          residuePlusComp (n - 4) (U (n - 4)) a j /
            (((Nat.factorial (n - a) * Nat.factorial a : ℕ)) : ℂ) else 0) = 0
      rw [ite_eq_left h4, hc, zero_div]
    · exact ite_eq_right h4
  · intro U n a j hn
    have hn' : ¬ (a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - (-6) - 2) := hn
    have hc : residueMinusComp n (U n) a j = 0 :=
      S_3_1_residue_encoder_supported_v1.minus_comp_zero n (U n) a j (by omega)
    show residueMinusComp n (U n) a j /
        (((Nat.factorial (n - a) * Nat.factorial a : ℕ)) : ℂ) = 0
    rw [hc, zero_div]

end ProjectiveTwistorEinsteinGerms.Cards
