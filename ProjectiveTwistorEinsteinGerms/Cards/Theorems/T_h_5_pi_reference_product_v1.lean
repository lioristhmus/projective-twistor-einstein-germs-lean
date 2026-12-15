module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Exact multiplicativity of the original fixed projective π reference,
for the actual F.1 normal product and all integer homogeneous degrees.
The comparison uses the distinguished nonzero momentum sector. -/
def T_h_5_pi_reference_product_v1 : Prop :=
  ∀ (U : Set F1PhasePt) (m n : ℤ) (P Q : F1ZSym),
    f1ZIsFormalAnalytic m U P → f1ZIsFormalAnalytic n U Q →
      f1ZEqOn {q | q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U ∧ (h5PiRefPhase q).2 0 ≠ 0}
        (h5PiRefOp (m+n) (f1ZProd m n P Q))
        (f1ZProd m n (h5PiRefOp m P) (h5PiRefOp n Q))

end ProjectiveTwistorEinsteinGerms.Cards
end
