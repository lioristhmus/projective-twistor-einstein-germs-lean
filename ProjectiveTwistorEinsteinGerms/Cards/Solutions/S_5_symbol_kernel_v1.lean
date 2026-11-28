module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_kernel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_kernel_fwd
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_kernel_bwd

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_symbol_kernel_v1 (hF : T_5_symbol_kernel_fwd) (hB : T_5_symbol_kernel_bwd) :
    T_5_symbol_kernel :=
  fun m hm => ⟨hF m hm, hB m hm⟩

end ProjectiveTwistorEinsteinGerms.Cards
