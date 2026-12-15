module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Direct and inverse quantized contact arrows on a common refinement of two origin presentations. Only the marked fibres carry modules as input. -/
def T_h_3_origin_quantized_roundtrip_v4 : Prop :=
  ∀ (Lam : ℂ) (ι κ : Type)
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι),
    H3OriginAlgebraV4 Lam O1 → H3OriginAlgebraV4 Lam O2 →
    0 < rho → psi 0 = 0 → phi 0 = 0 → E 0 = 1 →
    HasFDerivAt phi (ContinuousLinearMap.id ℂ Point) 0 →
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id →
    (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id →
    ∃ (m n : ℕ) (ref1 : Fin m → ι) (ref2 : Fin n → κ)
      (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
      (R1 : H3OriginRefinementV4 Lam O1 ref1 U1)
      (R2 : H3OriginRefinementV4 Lam O2 ref2 U2)
      (hTo : CalibratedAffineHom (Fin m) (Fin n))
      (hFrom : CalibratedAffineHom (Fin n) (Fin m))
      (kTo : Fin m → Fin n → F1ZSym → F1ZSym)
      (kFrom : Fin n → Fin m → F1ZSym → F1ZSym)
      (TTo : Fin m → Fin m → Fin n → Fin n → F1ZSym)
      (TFrom : Fin n → Fin n → Fin m → Fin m → F1ZSym),
      let C' := opToCalibratedAffine R1.object
      let D' := opToCalibratedAffine R2.object
      IsOpFiniteRefinementV2 O1 R1.object ref1 ∧ IsOpFiniteRefinementV2 O2 R2.object ref2 ∧
      h4c2cIsQuantizedOperatorArrow R1.object R2.object rho E phi psi hTo 1 kTo ∧
      h4c2cIsQuantizedOperatorArrow R2.object R1.object rho E phi psi hFrom 1 kFrom ∧
      h4c2cHasOperatorOverlapUnits R1.object R2.object hTo kTo TTo ∧
      h4c2cHasOperatorOverlapUnits R2.object R1.object hFrom kFrom TFrom ∧
      hTo.base = h.base ∧ hFrom.base = g.base ∧
      CalibratedAffinePhysicalArrowGermEq C' D' (hTo, 1)
        (h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom, 1) ∧
      CalibratedAffinePhysicalArrowGermEq D' C' (hFrom, 1)
        (h4CompAffHom C (h4CompAffHom D R2.fromHom g) R1.toHom, 1) ∧
      CalibratedAffineComparisonGermEq C' C'
        (h4CompAffHom D' hTo hFrom) (idCalibratedAffineHom C') ∧
      CalibratedAffineComparisonGermEq D' D'
        (h4CompAffHom C' hFrom hTo) (idCalibratedAffineHom D')

end ProjectiveTwistorEinsteinGerms.Cards

end
