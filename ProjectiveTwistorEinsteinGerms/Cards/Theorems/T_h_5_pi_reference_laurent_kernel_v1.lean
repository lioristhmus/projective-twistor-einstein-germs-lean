module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_laurent_kernel_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_termwise_drop_calculus_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The original and transported Laurent powers of the distinguished
momentum multiply ordinarily under the actual F.1 product. In particular
the orders 1 and −1 are two-sided inverses on the nonzero locus. -/
def T_h_5_pi_reference_laurent_kernel_v1 : Prop :=
  (∀ U (i : Fin 3), h5DropFormal 1 U (h5MomentumSymbol i)) ∧
  (∀ U target e, (∀ q ∈ U, h5LaurentMomentum target q ≠ 0) →
     h5DropFormal e U (h5LaurentSymbol target e)) ∧
  (∀ e, h5PiRefDrop e (h5LaurentSymbol false e) = h5LaurentSymbol true e) ∧
  (∀ U target e f k, (∀ q ∈ U, h5LaurentMomentum target q ≠ 0) →
    h5DropAgree U k (f1DropProd (h5LaurentSymbol target e) (h5LaurentSymbol target f))
      (h5LaurentSymbol target (e+f))) ∧
  (∀ target, h5LaurentSymbol target 0 = f1DropOne) ∧
  h5LaurentSymbol false 1 = h5MomentumSymbol 0

end ProjectiveTwistorEinsteinGerms.Cards
end
