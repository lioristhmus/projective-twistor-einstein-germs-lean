module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- A parent of the very same straightening used by a local physical
comparison. Shrinking the reported angular comparison window does not
reselect either module map or either phase map. -/
structure H1RetainedPhysicalStraighteningV1 {ι : Type} (O : IndependentOperatorTuple ι)
    (x : MPt) (i : ι) (V : Set H3ModQ) (phase phaseInv : F1PhasePt → F1PhasePt)
    (iso isoInv : OpModSec → OpModSec) where
  center : ℂ × ℂ
  angular : Set H3ModQ
  contains : V ⊆ angular
  rZ : ℝ
  rTheta : ℝ
  straight : F1ZSym → F1ZSym
  chosen : H1ChosenStraighteningV1 O x i center angular rZ rTheta phase straight iso isoInv
  phasePair : H1ChosenStraighteningPhaseInverseV1 angular rZ rTheta phase
  inverse_phase : phasePair.inv = phaseInv
  operatorPair : H1ChosenStraighteningOperatorInverseV1 phasePair straight
  lift : OpModDomLiftsInto O x i phasePair.U (h1SymbolCone angular)

end ProjectiveTwistorEinsteinGerms.Cards

end
