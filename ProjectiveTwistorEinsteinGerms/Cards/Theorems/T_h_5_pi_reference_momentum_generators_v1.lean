module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Right multiplication by any source coordinate derivative is transported
by the original π change in the fixed projective half-density frame. -/
def T_h_5_pi_reference_momentum_generators_v1 : Prop :=
  ∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym) (i : Fin 3),
    f1ZIsFormalAnalytic m U P →
    f1ZEqOn {q | q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U}
      (h5PiRefOp (m+1) (f1ZProd m 1 P (f1ZCoordP i)))
      (f1ZProd m 1 (h5PiRefOp m P) (h5PiRefOp 1 (f1ZCoordP i)))

end ProjectiveTwistorEinsteinGerms.Cards
end
