module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_joint_analytic_op_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- An actual supplied old comparison has jointly bounded transport as a
conclusion of the H.2/F.8 left-quotient equation on its exact windows.
The known transport is that of the constructed K, not of the old map. -/
def T_h_4c2d_old_transport_from_actual_f8_normalization_v1 : Prop :=
  ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Ω : Set B) (Us Ui : Set F1PhasePt)
    (K old : B → F1ZSym → F1ZSym) (C : B → F1ZSym),
    H4JointAnalyticOpTransportV1 Ω Us Ui K →
    f4FamilyIsAnalytic 0 Ω Ui C →
    f4FamilyIsAnalytic 0 Ω Ui (fun p => f1ZAdjoint 0 (C p)) →
    (∀ p ∈ Ω, ∀ m A, f1ZIsAnalytic m Us A →
      f1ZEqOn Ui (old p A)
        (f1ZProd m 0 (f1ZProd 0 m (C p) (K p A)) (f1ZAdjoint 0 (C p)))) →
    H4JointAnalyticOpTransportV1 Ω Us Ui old

end ProjectiveTwistorEinsteinGerms.Cards
end
