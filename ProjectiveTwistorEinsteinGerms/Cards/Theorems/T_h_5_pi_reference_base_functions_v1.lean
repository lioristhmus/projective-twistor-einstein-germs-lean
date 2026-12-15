module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_base_functions_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_termwise_drop_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_adjoint_mixed_chain_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Exact F.1 multiplication by base functions, before and after the
fixed half-density π change. The adjoint is complex-linear. -/
def T_h_5_pi_reference_base_functions_v1 : Prop :=
  (∀ b P k q, f1Piece (f1DropProd (h5BaseSymbol b) P) k q = b q.1 * f1Piece P k q) ∧
  (∀ b, h5PiRefDrop 0 (h5BaseSymbol b) = h5BaseSymbol (h5PiBase b)) ∧
  (∀ b, f1DropAdjoint (h5BaseSymbol b) = h5BaseSymbol b) ∧
  ∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ m P b,
    h5DropFormal m U P → AnalyticOnNhd ℂ (fun q : F1PhasePt => b q.1) U →
    ∀ k, h5DropAgree (h5PiAdjDom U) k
      (h5PiRefDrop m (f1DropProd P (h5BaseSymbol b)))
      (f1DropProd (h5PiRefDrop m P) (h5BaseSymbol (h5PiBase b)))

end ProjectiveTwistorEinsteinGerms.Cards
end
