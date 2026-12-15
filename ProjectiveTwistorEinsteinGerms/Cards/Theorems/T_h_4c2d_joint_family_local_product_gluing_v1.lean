module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Glue joint Gevrey analyticity of the same literal symbol family.
The local parameter windows may be different. No change of any coefficient
or choice of an extension of the family is permitted. -/
def T_h_4c2d_joint_family_local_product_gluing_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (Ω : Set E) (U : Set F1PhasePt) (P : E → F1ZSym),
    IsOpen Ω → IsOpen U → f1IsConic U →
    (∀ p ∈ Ω, ∀ q ∈ U, ∃ (Ω' : Set E) (U' : Set F1PhasePt),
      p ∈ Ω' ∧ q ∈ U' ∧ Ω' ⊆ Ω ∧ U' ⊆ U ∧ h2FamilyIsAnalytic m Ω' U' P) →
    h2FamilyIsAnalytic m Ω U P

end ProjectiveTwistorEinsteinGerms.Cards
end
