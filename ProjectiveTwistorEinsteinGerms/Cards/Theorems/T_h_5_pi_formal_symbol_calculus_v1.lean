module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_termwise_drop_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_adjoint_mixed_chain_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The same fixed π half-density formula on the finite drops of termwise
analytic symbols. The four clauses use the same cotangent pullback domain. -/
def T_h_5_pi_formal_symbol_calculus_v1 : Prop :=
  ∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U →
  IsOpen (h5PiAdjDom U) ∧ f1IsConic (h5PiAdjDom U) ∧
  (∀ m k P Q, h5DropAgree U k P Q →
    h5DropAgree (h5PiAdjDom U) k (h5PiRefDrop m P) (h5PiRefDrop m Q)) ∧
  (∀ m P, h5DropFormal m U P → h5DropFormal m (h5PiAdjDom U) (h5PiRefDrop m P)) ∧
  (∀ m P, h5DropFormal m U P → ∀ k,
    h5DropAgree (h5PiAdjDom U) k
      (f1DropAdjoint (h5PiRefDrop m P)) (h5PiRefDrop m (f1DropAdjoint P))) ∧
  (∀ m P Q, h5DropFormal m U P → h5DropFormal m U Q → ∀ k,
    h5DropAgree (h5PiAdjDom U) k (h5PiRefDrop m (P+Q)) (h5PiRefDrop m P + h5PiRefDrop m Q))

end ProjectiveTwistorEinsteinGerms.Cards
end
