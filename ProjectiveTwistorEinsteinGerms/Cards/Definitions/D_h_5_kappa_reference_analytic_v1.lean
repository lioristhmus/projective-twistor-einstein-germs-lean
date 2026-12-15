module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_reference_phase_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The fixed O(−2) reference for an unprimed chart switch. The unprimed swap
leaves the primed homogeneous scale unchanged. -/
def h5KappaRefOp (P : F1ZSym) : F1ZSym :=
  fun d y p => f1ZPiece P d (h5KappaRefPhase (y,p))

end ProjectiveTwistorEinsteinGerms.Cards
end
