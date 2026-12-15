module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The fixed half-density π reference preserves right multiplication by
the actual source operator ∂ζ′, on all homogeneous components. -/
def T_h_5_pi_reference_momentum2_v1 : Prop :=
  ∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
    f1ZIsFormalAnalytic m U P →
    f1ZEqOn {q | q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U}
      (h5PiRefOp (m+1) (f1ZProd m 1 P (f1ZCoordP 2)))
      (f1ZProd m 1 (h5PiRefOp m P) (h5PiRefOp 1 (f1ZCoordP 2)))

end ProjectiveTwistorEinsteinGerms.Cards
end
