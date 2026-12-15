module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_termwise_drop_calculus_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- F.1 normal symbol product and adjoint on termwise analytic symbols.
Finite-order locality allows all algebraic laws to be applied through a
fixed drop to the original symbols by using finite truncations. -/
def T_h_5_termwise_drop_calculus_v1 : Prop :=
  ∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U →
  (∀ k P P' Q Q', h5DropAgree U k P P' → h5DropAgree U k Q Q' →
      h5DropAgree U k (f1DropProd P Q) (f1DropProd P' Q')) ∧
  (∀ k P P', h5DropAgree U k P P' →
      h5DropAgree U k (f1DropAdjoint P) (f1DropAdjoint P')) ∧
  (∀ m n P Q, h5DropFormal m U P → h5DropFormal n U Q →
      h5DropFormal (m+n) U (f1DropProd P Q)) ∧
  (∀ m P, h5DropFormal m U P → h5DropFormal m U (f1DropAdjoint P)) ∧
  (∀ m n l P Q R, h5DropFormal m U P → h5DropFormal n U Q → h5DropFormal l U R →
    ∀ k, h5DropAgree U k (f1DropProd (f1DropProd P Q) R) (f1DropProd P (f1DropProd Q R))) ∧
  (∀ m P, h5DropFormal m U P → ∀ k,
    h5DropAgree U k (f1DropAdjoint (f1DropAdjoint P)) P ∧
    h5DropAgree U k (f1DropProd P f1DropOne) P ∧
    h5DropAgree U k (f1DropProd f1DropOne P) P) ∧
  (∀ m n P Q, h5DropFormal m U P → h5DropFormal n U Q → ∀ k,
    h5DropAgree U k (f1DropAdjoint (f1DropProd P Q))
      (f1DropProd (f1DropAdjoint Q) (f1DropAdjoint P)))

end ProjectiveTwistorEinsteinGerms.Cards
end
