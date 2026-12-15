module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A drop-r component has derivative budget k-r when calculating an output
through drop k. -/
def h5DropJetEq (k : ℕ) (q : F1PhasePt) (P Q : F1DropSym) : Prop :=
  ∀ r ≤ k, h5JetEq (k-r) q (f1Piece P r) (f1Piece Q r)

end ProjectiveTwistorEinsteinGerms.Cards
end
