module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_form
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_realize

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_cech_normal_form_v1 (h₁ : T_3_1_cech_normal_exists)
    (h₂ : T_3_1_cech_normal_unique) (h₃ : T_3_1_cech_normal_realize) :
    T_3_1_cech_normal_form := by
  unfold T_3_1_cech_normal_form
  unfold T_3_1_cech_normal_exists at h₁
  unfold T_3_1_cech_normal_unique at h₂
  unfold T_3_1_cech_normal_realize at h₃
  intro m _
  refine ⟨?_, ?_, ?_⟩
  · intro δ ρ F hF
    obtain ⟨hδ, hρ, hdiff⟩ := hF
    obtain ⟨δ', ρ', hδ', hρ', hle₁, hle₂, hall⟩ := h₁ m δ ρ hδ hρ
    obtain ⟨c, hc, aN, aS, hN, hS, hsum⟩ := hall F hdiff
    exact ⟨c, hc, δ', ρ', hδ', hρ', hle₁, hle₂, aN, aS, hN, hS, hsum⟩
  · intro c c' hc hc' δ₁ ρ₁ δ₂ ρ₂ h
    exact h₂ m c c' hc hc' δ₁ ρ₁ δ₂ ρ₂ h
  · intro c hc
    exact h₃ m c hc

end ProjectiveTwistorEinsteinGerms.Cards
