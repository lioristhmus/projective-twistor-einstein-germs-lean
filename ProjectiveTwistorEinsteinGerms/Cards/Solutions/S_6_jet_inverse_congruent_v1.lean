module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_inverse_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_vanish_of_bound
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_jet_inverse_congruent_v1 (h₁ : T_6_jet_coeff_vanish_of_bound) :
    T_6_jet_inverse_congruent := by
  unfold T_6_jet_coeff_vanish_of_bound at h₁
  unfold T_6_jet_inverse_congruent
  intro S _ _ _ N G₁ G₂ X₁ X₂ D r c C hr hc hG hinv hX₁ hX₂ hX
  refine h₁ S (fun ε => X₁ ε - X₂ ε) N r (C / c) hr (hX₁.fun_sub hX₂) ?_
  intro ε hε
  show ‖X₁ ε - X₂ ε‖ ≤ C / c * ‖ε‖ ^ (N + 1)
  obtain ⟨h1, h2, h3⟩ := hX ε hε
  have e1 := hinv ε hε (X₁ ε) h1 (X₂ ε) h2
  have e2 := hG ε hε (X₁ ε) h1
  rw [← h3, norm_sub_rev (G₂ (ε, X₁ ε))] at e1
  have e3 : c * ‖X₁ ε - X₂ ε‖ ≤ C * ‖ε‖ ^ (N + 1) := e1.trans e2
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith [mul_comm c ‖X₁ ε - X₂ ε‖]

end ProjectiveTwistorEinsteinGerms.Cards
