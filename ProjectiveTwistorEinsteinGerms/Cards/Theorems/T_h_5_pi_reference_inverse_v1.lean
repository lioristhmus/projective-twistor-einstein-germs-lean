module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_raw_reference_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Exact double π substitution of the same symbol formula, in all degrees.
The input and final phase point lie in the same unprimed chart. -/
def T_h_5_pi_reference_inverse_v1 : Prop :=
  ∀ U : Set F1PhasePt, ∀ m P, f1ZIsFormalAnalytic m U P →
    f1ZEqOn {q | q.1 2 ≠ 0 ∧ q ∈ U} (h5PiRefRaw (h5PiRefRaw P)) P

end ProjectiveTwistorEinsteinGerms.Cards
end
