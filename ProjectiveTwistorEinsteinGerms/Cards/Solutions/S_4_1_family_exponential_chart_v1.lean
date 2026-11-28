module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_exponential_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_exponential_joint

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_1_family_exponential_chart_v1 (h₁ : T_4_1_family_exponential_joint) :
    T_4_1_family_exponential_chart := by
  have h := h₁
  unfold T_4_1_family_exponential_joint at h
  unfold T_4_1_family_exponential_chart
  intro ρ₀ K hρ₀
  obtain ⟨ρ₁, K₁, hρ₁, hle, hall⟩ := h ρ₀ K hρ₀
  refine ⟨ρ₁, K₁, hρ₁, hle, ?_⟩
  intro Q _ _ _ U g hU hg hb
  obtain ⟨χ, _, hrest⟩ := hall Q U g hU hg hb
  exact ⟨χ, hrest⟩

end ProjectiveTwistorEinsteinGerms.Cards
