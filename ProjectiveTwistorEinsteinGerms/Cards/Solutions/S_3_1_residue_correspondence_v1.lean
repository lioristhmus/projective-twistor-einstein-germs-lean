module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_form
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_supported
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_arrays_bijective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_factorial_iff_exp

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_correspondence_v1 (h₁ : T_3_1_cech_normal_form)
    (h₂ : T_3_1_residue_encoder_supported) (h₃ : T_3_1_residue_encoder_arrays_bijective)
    (h₄ : T_3_1_residue_factorial_iff_exp) :
    T_3_1_residue_correspondence := by
  unfold T_3_1_residue_correspondence
  unfold T_3_1_cech_normal_form at h₁
  unfold T_3_1_residue_encoder_supported at h₂
  unfold T_3_1_residue_encoder_arrays_bijective at h₃
  unfold T_3_1_residue_factorial_iff_exp at h₄
  obtain ⟨injP, surjP, injM, surjM⟩ := h₃
  obtain ⟨eP, uP, rP⟩ := h₁ 2 (Or.inl rfl)
  obtain ⟨eM, uM, rM⟩ := h₁ (-6) (Or.inr rfl)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro δ ρ F hF
    obtain ⟨c, ⟨hcs, hce⟩, δ', ρ', hδ', hρ', hle₁, hle₂, aN, aS, hN, hS, hsum⟩ :=
      eP δ ρ F hF
    obtain ⟨U, hU⟩ := surjP c hcs
    have hUe : CechExpBounded (residuePlusArray U) := by
      rw [hU]
      exact hce
    refine ⟨U, (h₄.1 U).2 hUe, δ', ρ', hδ', hρ', hle₁, hle₂, aN, aS, hN, hS, ?_⟩
    rw [hU]
    exact hsum
  · intro U U' hU hU' δ₁ ρ₁ δ₂ ρ₂ h
    exact injP U U' (uP (residuePlusArray U) (residuePlusArray U')
      ⟨h₂.1 U, (h₄.1 U).1 hU⟩ ⟨h₂.1 U', (h₄.1 U').1 hU'⟩ δ₁ ρ₁ δ₂ ρ₂ h)
  · intro U hU
    exact rP (residuePlusArray U) ⟨h₂.1 U, (h₄.1 U).1 hU⟩
  · intro δ ρ F hF
    obtain ⟨c, ⟨hcs, hce⟩, δ', ρ', hδ', hρ', hle₁, hle₂, aN, aS, hN, hS, hsum⟩ :=
      eM δ ρ F hF
    obtain ⟨U, hU⟩ := surjM c hcs
    have hUe : CechExpBounded (residueMinusArray U) := by
      rw [hU]
      exact hce
    refine ⟨U, (h₄.2 U).2 hUe, δ', ρ', hδ', hρ', hle₁, hle₂, aN, aS, hN, hS, ?_⟩
    rw [hU]
    exact hsum
  · intro U U' hU hU' δ₁ ρ₁ δ₂ ρ₂ h
    exact injM U U' (uM (residueMinusArray U) (residueMinusArray U')
      ⟨h₂.2 U, (h₄.2 U).1 hU⟩ ⟨h₂.2 U', (h₄.2 U').1 hU'⟩ δ₁ ρ₁ δ₂ ρ₂ h)
  · intro U hU
    exact rM (residueMinusArray U) ⟨h₂.2 U, (h₄.2 U).1 hU⟩

end ProjectiveTwistorEinsteinGerms.Cards
