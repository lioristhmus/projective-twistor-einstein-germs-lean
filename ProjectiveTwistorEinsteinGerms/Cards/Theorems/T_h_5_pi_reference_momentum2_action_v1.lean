module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_momentum2_action_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Concrete reduction of the two F.1 products by the source coordinate
derivative and its fixed half-density π image, in every drop. -/
def T_h_5_pi_reference_momentum2_action_v1 : Prop :=
  h5PiRefDrop 1 (f1DropQ0 fun q => q.2 2) = h5PiMom2Symbol ∧
  ∀ (P : F1DropSym) (k : ℕ) (q : F1PhasePt),
    f1Piece (f1DropProd P (f1DropQ0 fun u => u.2 2)) k q = q.2 2 * f1Piece P k q ∧
    f1Piece (f1DropProd P h5PiMom2Symbol) k q =
      (h5PiRefPhase q).2 2 * f1Piece P k q +
      (if 1 ≤ k then h5PiMom2First (f1Piece P (k-1)) q else 0) +
      (if 2 ≤ k then h5PiMom2Second (f1Piece P (k-2)) q else 0)

end ProjectiveTwistorEinsteinGerms.Cards
end
