module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_kappa_reference_analytic_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The unprimed chart reference, with the same formula on every smaller conic open. -/
def T_h_5_kappa_reference_analytic_v1 : Prop :=
  ∀ U V : Set F1PhasePt, IsOpen U → IsOpen V → f1IsConic V →
    Set.MapsTo h5KappaRefPhase V U →
      f4IsAnalyticLocalOpMap U V h5KappaRefOp (fun f q => f (h5KappaRefPhase q))

end ProjectiveTwistorEinsteinGerms.Cards
end
