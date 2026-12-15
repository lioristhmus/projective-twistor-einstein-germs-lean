module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
@[expose] public section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The formal complex-linear adjoint preserves joint order-zero
analyticity and the compact-product Gevrey-1 bounds on the same conic
parent for any given family, not only a normalized Euler inner unit. -/
def T_f_8_joint_order_zero_adjoint_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (U : Set F1PhasePt) (P : E → F1ZSym),
    f4FamilyIsAnalytic 0 Ω U P →
    f4FamilyIsAnalytic 0 Ω U (fun p => f1ZAdjoint 0 (P p))

end ProjectiveTwistorEinsteinGerms.Cards
end
