module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_cartan_realization_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_factorial_realization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_normal_spin_domains
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_1_cartan_realization_einstein_germ_v1 (h₁ : T_4_1_factorial_realization)
    (h₂ : T_4_1_uniform_normal_spin_domains) (h₃ : T_4_1_marked_isometry_uniqueness) :
    T_4_1_cartan_realization_einstein_germ := by
  unfold T_4_1_cartan_realization_einstein_germ
  exact ⟨h₁, h₂, h₃⟩

end ProjectiveTwistorEinsteinGerms.Cards
