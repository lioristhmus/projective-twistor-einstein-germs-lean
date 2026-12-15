module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_termwise_drop_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_adjoint_mixed_chain_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A right symbol of order at most n whose right product commutes with
the fixed π reference on the specified source phase domain. -/
def h5PiCovariantRight (U : Set F1PhasePt) (n : ℤ) (Q : F1DropSym) : Prop :=
  h5DropFormal n U Q ∧
  ∀ m P, h5DropFormal m U P → ∀ k,
    h5DropAgree (h5PiAdjDom U) k
      (h5PiRefDrop (m+n) (f1DropProd P Q))
      (f1DropProd (h5PiRefDrop m P) (h5PiRefDrop n Q))

end ProjectiveTwistorEinsteinGerms.Cards
end
