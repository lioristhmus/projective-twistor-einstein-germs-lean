module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Operator-side descent on a chosen pair of chart presentations, with both physical skies and the actual chartwise pullbacks.
The two skies are retained in every representative chart. The source
neighborhood is invariant under chart identification, and on each whole
target phase domain the given quantizer is sheaf-local over the specified
affine comparison. -/
def h4c2cIsQuantizedOperatorArrow {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : ι → κ → F1ZSym → F1ZSym) : Prop :=
  IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A ∧
  (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
    atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h.Vsrc i) ∧
  (∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
    atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h.Vtgt j) ∧
  (∀ i i' y y', y ∈ h.Vsrc i → AtlasSame O1.OY O1.phiY (i, y) (i', y') → y' ∈ h.Vsrc i') ∧
  (∀ i j, ∀ q ∈ opCompDtgt O1 O2 h i j,
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i) ∧
  ∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j)
    (k i j) (opCompPhaseMap O1 h i j)

end ProjectiveTwistorEinsteinGerms.Cards

end
