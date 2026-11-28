module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

theorem S_6_jet_trunc_lift_v1 (h₁ : T_6_jet_trunc_of_remainder) : T_6_jet_trunc_lift := by
  unfold T_6_jet_trunc_of_remainder at h₁
  unfold T_6_jet_trunc_lift
  intro N a
  have h := h₁ N (jetLift N a) (fun _ => 0) (coefficientPolynomial N a) analyticAt_const
    (Filter.Eventually.of_forall fun ε => by simp [jetLift])
  rw [h, coefficientPolynomial_represents]

end ProjectiveTwistorEinsteinGerms.Cards
