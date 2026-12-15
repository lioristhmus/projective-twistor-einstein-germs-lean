module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The normalized comparison uses the actual descent unit on the entire
identity double overlap. The coordinate tests in the normalization comparison
have preimages under the same two actual transition operators. -/
def T_h_4c2c_fixed_roundtrip_actual_operator_doubles_v1 : Prop :=
  ∀ {Λ : ℂ} {ν : Type} (R : IndependentOperatorTuple ν) (_hR : IsIndependentOperatorObjectV2 Λ R)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (K : ν → ν → F1ZSym → F1ZSym) (T : ν → ν → ν → ν → F1ZSym)
    (P : ν → ν → F1ZSym)
    (_hKR : h4c2cIsQuantizedOperatorArrow R R rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine R)) 1 K)
    (_hT : h4c2cHasOperatorOverlapUnits R R (idCalibratedAffineHom (opToCalibratedAffine R)) K T)
    (_hI : IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1))
    (_hP : ∀ a b, g5IsNormalizedUnitary (R.OOp b a) (P a b) ∧
      ∀ D W, IsOpen D → f1IsConic D → D ⊆ R.UOp a → IsOpen W → f1IsConic W → W ⊆ R.OOp b a →
        MapsTo (f1ContactSymplect (R.phiY b a) (R.cY b a)) W D →
        ∀ m A, f1ZIsAnalytic m D A → f1ZEqOn W (K a b A) (g5Ad (P a b) m (R.phiOp b a A)))
    (_hId : ∀ a b, opCompDtgt R R (idCalibratedAffineHom (opToCalibratedAffine R)) a b = R.OOp b a ∧
      EqOn (opCompPhaseMap R (idCalibratedAffineHom (opToCalibratedAffine R)) a b)
        (f1ContactSymplect (R.phiY b a) (R.cY b a)) (R.OOp b a))
    (_h3 : ∀ a b c, R.O3Op a b c = {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b ∩ R.OY a c}),
    ∀ a a' b b',
      let W := opCompDov R R (idCalibratedAffineHom (opToCalibratedAffine R)) a a' b b'
      f1ZEqOn W (f1ZProd 0 0 (T a a' b b') (R.phiOp b b' (P a' b')))
        (f1ZProd 0 0 (P a b) ((h4IdOpComparison R 1).TOp a a' b b'))

end ProjectiveTwistorEinsteinGerms.Cards

end
