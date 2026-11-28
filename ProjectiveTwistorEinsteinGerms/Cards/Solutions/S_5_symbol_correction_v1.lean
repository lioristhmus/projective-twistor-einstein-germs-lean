module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_exact_sequence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_abstract_inverse

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_symbol_correction_v1 (h₁ : T_5_symbol_exact_sequence)
    (h₂ : T_5_symbol_abstract_inverse) : T_5_symbol_correction := by
  intro m hm
  obtain ⟨f1, f2, f3, f4, hinj, hι, ho, hsurj, hpι, hlow, hq2⟩ := h₁ m hm
  obtain ⟨hL, a1, a2, a3, a4, a5, a6⟩ :=
    h₂ (D5W m) (D5C m) (D5Q m) (D5Z m) (d5Iota m) (d5Obstruction m) (d5SymbolD m)
      (d5Record m) hpι hι ho
  exact ⟨f1, f2, f3, f4, hinj, hι, ho, hsurj, hpι, hlow, hq2, hL, a1, a2, a3, a4, a5, a6⟩

end ProjectiveTwistorEinsteinGerms.Cards
