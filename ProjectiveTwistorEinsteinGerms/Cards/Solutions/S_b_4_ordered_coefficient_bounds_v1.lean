module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_b_4_ordered_coefficient_bounds

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_b_4_ordered_coefficient_bounds_v1 : T_b_4_ordered_coefficient_bounds := by
  unfold T_b_4_ordered_coefficient_bounds
  refine ⟨?_, OriginalOrderedCoefficientTheorem.original_coefficient_conclusion, ?_⟩
  · intro d z hd
    exact OriginalOrderedCoefficientTheorem.rank_zero_no_indices z hd
  · intro r U Λ a
    exact OriginalOrderedCoefficientTheorem.original_field_identification r U Λ a

end ProjectiveTwistorEinsteinGerms.Cards
