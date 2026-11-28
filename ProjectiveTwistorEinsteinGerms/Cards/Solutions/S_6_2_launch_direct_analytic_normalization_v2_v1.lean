module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_launch_direct_analytic_normalization_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_fnc_analytic_supply_v2

/-!
# Proof of `T_6_2_launch_direct_analytic_normalization_v2` from `T_6_2_fnc_analytic_supply_v2`
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_6_2_launch_direct_analytic_normalization_v2_v1
    (hSupply : T_6_2_fnc_analytic_supply_v2) :
    T_6_2_launch_direct_analytic_normalization_v2 := by
  intro P hP k a ha
  obtain ⟨W, B, hW, hL, -⟩ := hSupply P hP k a ha
  exact ⟨W, B, hW, hL⟩

end ProjectiveTwistorEinsteinGerms.Cards
