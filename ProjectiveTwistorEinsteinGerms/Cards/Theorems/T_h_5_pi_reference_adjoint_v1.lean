module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_adjoint_mixed_chain_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_graph_germs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The original projective half-density π chart change commutes with the
F.1 complex-linear formal adjoint, at every homogeneous degree. Only termwise
holomorphy and homogeneity of the input are required. -/
def T_h_5_pi_reference_adjoint_v1 : Prop :=
  ∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
    f1ZIsFormalAnalytic m U P →
    f1ZEqOn (h5PiAdjDom U) (f1ZAdjoint m (h5PiRefOp m P))
      (h5PiRefOp m (f1ZAdjoint m P))

end ProjectiveTwistorEinsteinGerms.Cards
end
