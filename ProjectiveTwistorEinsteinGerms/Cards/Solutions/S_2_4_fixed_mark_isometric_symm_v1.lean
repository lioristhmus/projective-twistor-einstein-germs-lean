module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_cartan_realization_einstein_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_2_4_fixed_mark_isometric_symm_v1 (h₁ : T_4_1_record_fixed_mark_invariant)
    (h₂ : T_4_1_cartan_realization_einstein_germ) : T_2_4_fixed_mark_isometric_symm := by
  unfold T_2_4_fixed_mark_isometric_symm
  intro Λ g h hg hh hgh
  have hr := h₁ Λ g h hg hh hgh
  exact h₂.2.2 Λ h g hh hg hr.1.symm hr.2.symm

end ProjectiveTwistorEinsteinGerms.Cards
