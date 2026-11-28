module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_support

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_derived_dual_support_v1 : T_5_derived_dual_support := by
  unfold T_5_derived_dual_support
  refine ⟨fun c hc => ?_, fun d hd => ?_⟩
  · intro n j a hn
    have hn' : ¬ (j ≤ n ∧ (a : ℤ) ≤ (n : ℤ) - 2 - 2) := hn
    unfold derivedDualArray
    by_cases h4 : 4 ≤ n
    · have h0 : c (n - 4) a j = 0 := hc (n - 4) a j (by
        intro h
        have h' : a ≤ n - 4 ∧ (j : ℤ) ≤ ((n - 4 : ℕ) : ℤ) - (-6) - 2 := h
        omega)
      rw [ite_eq_left h4, h0, mul_zero]
    · exact ite_eq_right h4
  · intro r a j hr
    have hr' : ¬ (a ≤ r ∧ (j : ℤ) ≤ (r : ℤ) - (-6) - 2) := hr
    have h0 : d (r + 4) j a = 0 := hd (r + 4) j a (by
      intro h
      have h' : j ≤ r + 4 ∧ (a : ℤ) ≤ ((r + 4 : ℕ) : ℤ) - 2 - 2 := h
      omega)
    unfold derivedDualInverseArray
    rw [h0, mul_zero]

end ProjectiveTwistorEinsteinGerms.Cards
