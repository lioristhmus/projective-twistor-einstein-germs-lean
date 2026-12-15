module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The fixed π change preserves the actual F.1 right products by the first
two coordinate derivatives. The left symbol has arbitrary integral upper
order and arbitrary holomorphic components on the source domain. -/
def T_h_5_pi_reference_momentum01_v1 : Prop :=
  ∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym) (i : Fin 2),
    (∀ r : ℕ, AnalyticOnNhd ℂ (f1ZPiece P (m - r)) U) →
    f1ZEqOn {q | q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U}
      (h5PiRefOp (m+1) (f1ZProd m 1 P (f1ZCoordP i.castSucc)))
      (f1ZProd m 1 (h5PiRefOp m P) (h5PiRefOp 1 (f1ZCoordP i.castSucc)))

end ProjectiveTwistorEinsteinGerms.Cards
end
