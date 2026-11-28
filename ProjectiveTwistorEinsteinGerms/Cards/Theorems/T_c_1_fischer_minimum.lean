module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_c_1_fischer_minimum : Prop :=
  ∀ (m : ℕ) (c : D5C m),
    let u := appendixCFischerClassSection m c
    (Submodule.Quotient.mk u : D5C m) = c ∧
    ∀ h : d5SymTF m, (Submodule.Quotient.mk h : D5C m) = c →
      ‖appendixCFischerCoordinates m u‖ ≤ ‖appendixCFischerCoordinates m h‖ ∧
      (‖appendixCFischerCoordinates m u‖ = ‖appendixCFischerCoordinates m h‖ → u = h)

end ProjectiveTwistorEinsteinGerms.Cards
