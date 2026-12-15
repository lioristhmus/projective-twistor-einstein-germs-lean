module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix

/-- The given physical quantization admits one family of normalized overlap
units satisfying both the pair law on its full sheaf domains and the
associator law on the actual triple overlaps. -/
def T_h_4c2c_independent_actual_overlap_units_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ : Type) (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : ι → κ → F1ZSym → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h A k →
    ∃ T : ι → ι → κ → κ → F1ZSym, h4c2cHasOperatorOverlapUnits O1 O2 h k T

end ProjectiveTwistorEinsteinGerms.Cards

end
