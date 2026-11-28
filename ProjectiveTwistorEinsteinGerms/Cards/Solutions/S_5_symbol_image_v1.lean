module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_image
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_image_fwd
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_image_bwd

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_symbol_image_v1 (hF : T_5_symbol_image_fwd) (hB : T_5_symbol_image_bwd) :
    T_5_symbol_image :=
  fun m hm => ⟨hF m hm, hB m hm⟩

end ProjectiveTwistorEinsteinGerms.Cards
