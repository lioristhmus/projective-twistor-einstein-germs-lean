module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_same_root_beta_fiber_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_12_same_root_beta_fiber_v1_v1 :
    T_9_12_same_root_beta_fiber_v1 := by
  intro Can β hCan Λ ι α hFin O K_ep hO G hG hRec
  change IsValidJ6eObjectBetaEntry Λ O K_ep Can (β Λ O K_ep hO) → _
  intro hB
  have hEq := hB.2.1 G hRec
  exact ⟨hEq, hCan Λ G (β Λ O K_ep hO).gE hG (β Λ O K_ep hO).hgE hEq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
