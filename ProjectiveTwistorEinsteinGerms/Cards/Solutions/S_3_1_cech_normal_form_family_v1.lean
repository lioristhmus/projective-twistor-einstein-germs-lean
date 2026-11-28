module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_form_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_family_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_family_realize

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_cech_normal_form_family_v1 (h₁ : T_3_1_cech_family_exists)
    (h₂ : T_3_1_cech_family_realize) : T_3_1_cech_normal_form_family := by
  unfold T_3_1_cech_normal_form_family
  unfold T_3_1_cech_family_exists at h₁
  unfold T_3_1_cech_family_realize at h₂
  intro m _
  exact ⟨fun k T δ ρ F hF => h₁ m k T δ ρ F hF, fun k T c hc => h₂ m k T c hc⟩

end ProjectiveTwistorEinsteinGerms.Cards
