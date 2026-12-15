module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Inverse operator data for the same fixed phase and its actual inverse. -/
structure H1ChosenStraighteningOperatorInverseV1
    {V : Set H3ModQ} {rZ rTheta : ℝ} {phi : F1PhasePt → F1PhasePt}
    (P : H1ChosenStraighteningPhaseInverseV1 V rZ rTheta phi) (straight : F1ZSym → F1ZSym) where
  inv : F1ZSym → F1ZSym
  forward : f1IsSheafLocalOpMap P.U (h3Tube V rZ rTheta) straight phi
  backward : f1IsSheafLocalOpMap (h3Tube V rZ rTheta) P.U inv P.inv
  left_inv : ∀ U, IsOpen U → f1IsConic U → U ⊆ P.U →
    ∀ m a, f1ZIsAnalytic m U a → f1ZEqOn U (inv (straight a)) a
  right_inv : ∀ W, IsOpen W → f1IsConic W → W ⊆ h3Tube V rZ rTheta →
    ∀ m b, f1ZIsAnalytic m W b → f1ZEqOn W (straight (inv b)) b

end ProjectiveTwistorEinsteinGerms.Cards

end
