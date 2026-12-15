module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix

/-- Actual normalized overlap units for the quantized comparison of two origin presentations. -/
def T_h_3_origin_actual_overlap_units_v4 : Prop :=
  ∀ (Lam : ℂ) (ι κ : Type) (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : ι → κ → F1ZSym → F1ZSym),
    H3OriginAlgebraV4 Lam O1 → H3OriginAlgebraV4 Lam O2 →
    h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h A k →
    ∃ T : ι → ι → κ → κ → F1ZSym, h4c2cHasOperatorOverlapUnits O1 O2 h k T

end ProjectiveTwistorEinsteinGerms.Cards

end
