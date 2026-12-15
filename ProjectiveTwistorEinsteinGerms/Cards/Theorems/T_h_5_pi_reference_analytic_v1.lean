module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_raw_reference_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- One fixed π reference defines the analytic local operator morphism on each
pair of smaller conic windows in the actual π overlap. -/
def T_h_5_pi_reference_analytic_v1 : Prop :=
  ∀ U V : Set F1PhasePt, IsOpen U → IsOpen V → f1IsConic U → f1IsConic V →
    (∀ q ∈ V, q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U ∧ (h5PiRefPhase q).2 0 ≠ 0) →
      f4IsAnalyticLocalOpMap U V h5PiRefRaw (fun f q => f (h5PiRefPhase q))

end ProjectiveTwistorEinsteinGerms.Cards
end
