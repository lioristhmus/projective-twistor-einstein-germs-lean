module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_kappa_reference_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_raw_reference_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The two fixed reference switches at their actual cotangent phase maps.
The raw mixed commutation holds for all representatives. -/
def T_h_5_fixed_reference_switches_v1 : Prop :=
  Function.Involutive h5KappaRefPhase ∧
  Function.Commute h5KappaRefPhase h5PiRefPhase ∧
  (∀ q : F1PhasePt, q.1 2 ≠ 0 → h5PiRefPhase (h5PiRefPhase q) = q) ∧
  (∀ q : F1PhasePt, ∀ t : ℂ, h5PiRefPhase (q+t • h5PiTraceDirection) =
    h5PiRefPhase q + ((-(q.1 2)^2)*t) • h5PiTraceDirection) ∧
  Function.Involutive h5KappaRefOp ∧
  Function.Commute h5KappaRefOp h5PiRefRaw

end ProjectiveTwistorEinsteinGerms.Cards
end
