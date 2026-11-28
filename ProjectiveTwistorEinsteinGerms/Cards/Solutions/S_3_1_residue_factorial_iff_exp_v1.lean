module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_factorial_iff_exp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_factorial_exp_uniform

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_factorial_iff_exp_v1 (hu : T_3_1_residue_factorial_exp_uniform) :
    T_3_1_residue_factorial_iff_exp := by
  have h := hu
  unfold T_3_1_residue_factorial_exp_uniform at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold T_3_1_residue_factorial_iff_exp
  refine ⟨fun U => ⟨?_, ?_⟩, fun U => ⟨?_, ?_⟩⟩
  · unfold ResidueFactorialPlus CechExpBounded
    rintro ⟨C, R₀, hC, hR, hU⟩
    obtain ⟨A, B, hA, hB, hAB⟩ := h1 C R₀ hC hR
    exact ⟨A, B, hA, hB, hAB U hU⟩
  · unfold ResidueFactorialPlus CechExpBounded
    rintro ⟨A, B, hA, hB, hU⟩
    obtain ⟨C, R₀, hC, hR, hCR⟩ := h2 A B hA hB
    exact ⟨C, R₀, hC, hR, hCR U hU⟩
  · unfold ResidueFactorialMinus CechExpBounded
    rintro ⟨C, R₀, hC, hR, hU⟩
    obtain ⟨A, B, hA, hB, hAB⟩ := h3 C R₀ hC hR
    exact ⟨A, B, hA, hB, hAB U hU⟩
  · unfold ResidueFactorialMinus CechExpBounded
    rintro ⟨A, B, hA, hB, hU⟩
    obtain ⟨C, R₀, hC, hR, hCR⟩ := h4 A B hA hB
    exact ⟨C, R₀, hC, hR, hCR U hU⟩

end ProjectiveTwistorEinsteinGerms.Cards
