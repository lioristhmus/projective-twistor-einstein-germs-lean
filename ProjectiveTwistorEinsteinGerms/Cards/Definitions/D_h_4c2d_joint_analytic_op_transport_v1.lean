module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The analytic and Gevrey conclusion of a local operator transport on
already verified common windows. This predicate concerns an exact given
operator family, not merely an operator with the same classical symbol. -/
def H4JointAnalyticOpTransportV1 {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Ω : Set B) (Us Ut : Set F1PhasePt) (K : B → F1ZSym → F1ZSym) : Prop :=
  ∀ (m : ℤ) (P : B → F1ZSym), f4FamilyIsAnalytic m Ω Us P →
    f4FamilyIsAnalytic m Ω Ut (fun s => K s (P s))

end ProjectiveTwistorEinsteinGerms.Cards

end
