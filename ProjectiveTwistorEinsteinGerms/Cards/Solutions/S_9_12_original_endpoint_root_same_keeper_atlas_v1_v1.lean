module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_endpoint_root_same_keeper_atlas_v1
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_12_original_endpoint_root_same_keeper_atlas_v1_v1 :
    T_9_12_original_endpoint_root_same_keeper_atlas_v1 := by
  intro ι α _ O x R₁ R₂ keep A h₁ h₂
  obtain ⟨hk₁,ha₁⟩ := h₁
  obtain ⟨hk₂,ha₂⟩ := h₂
  cases R₁ with
  | mk k₁ A₁ c₁ s₁ a₁ r₁ b₁ f₁ =>
    cases R₂ with
    | mk k₂ A₂ c₂ s₂ a₂ r₂ b₂ f₂ =>
      change k₁ = keep at hk₁
      change k₂ = keep at hk₂
      subst k₁
      subst k₂
      change A₁ = A at ha₁
      change A₂ = A at ha₂
      subst A₁
      subst A₂
      rfl

end ProjectiveTwistorEinsteinGerms.Cards
end
