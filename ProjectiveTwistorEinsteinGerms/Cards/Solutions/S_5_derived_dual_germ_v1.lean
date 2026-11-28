module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_form
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_bijective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_derived_dual_germ_v1 (hn : T_3_1_cech_normal_form)
    (hb : T_5_derived_dual_bijective) : T_5_derived_dual_germ := by
  have hn' := hn
  have hb' := hb
  unfold T_3_1_cech_normal_form at hn'
  unfold T_5_derived_dual_bijective at hb'
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb'
  obtain ⟨hex, huniq, hreal⟩ := hn' 2 (Or.inl rfl)
  unfold T_5_derived_dual_germ
  refine ⟨fun c hc => hreal _ (hb1 c hc), fun c c' hc hc' δ₁ ρ₁ δ₂ ρ₂ h => ?_,
    fun δ ρ F hF => ?_⟩
  · have e := huniq _ _ (hb1 c hc) (hb1 c' hc') δ₁ ρ₁ δ₂ ρ₂ h
    rw [← hb3 c, ← hb3 c', e]
  · obtain ⟨d, hd, rest⟩ := hex δ ρ F hF
    have hdsup : CechSupported 2 d := hd.1
    refine ⟨derivedDualInverseArray d, hb2 d hd, ?_⟩
    rw [hb4 d hdsup]
    exact rest

end ProjectiveTwistorEinsteinGerms.Cards
