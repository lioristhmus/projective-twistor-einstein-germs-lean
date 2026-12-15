module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Transport the physical arrow and the whole-domain quantizers onto the
specified finite pair. A second representative of the same parent graph
and affine chart law gives the same refined germ. -/
def T_h_4c2c_moving_independent_quantized_transport_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ : Type) (m n : ℕ)
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (ref1 : Fin m → ι) (ref2 : Fin n → κ) (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
    (R1 : H4C2cChosenRefinement Lam O1 ref1 U1) (R2 : H4C2cChosenRefinement Lam O2 ref2 U2)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : Fin m → Fin n → F1ZSym → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
    h4ChosenMovingSkyClockV1 R2 → (∀ᶠ x in 𝓝 (h.base 0), h4MovingAffineClockAtV1 O2 x) →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A →
    (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
      atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h.Vsrc i) →
    (∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h.Vtgt j) →
    (∀ i j x y, x ∈ h.Vtgt i → AtlasSame O2.OY O2.phiY (i, x) (j, y) → y ∈ h.Vtgt j) →
    (∀ a, U1 a ⊆ h.Vsrc (ref1 a)) → h4c2c_chartsCoverSky O2 (h.base 0) ref2 U2 →
    (∀ i j, f1IsSheafLocalOpMap (O1.UOp (ref1 i))
      (h4c2c_cellPhase O1 O2 h (ref1 i) (ref2 j) (U1 i) (U2 j)) (k i j)
      (opCompPhaseMap O1 h (ref1 i) (ref2 j))) →
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    let H := h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom
    H.base = h.base ∧
    h4c2cIsQuantizedOperatorArrow R1.object R2.object rho E phi psi H A k ∧
    h4HasLocalSkyModuleDataV1 R2.object (h.base 0) ∧ h4IsOpRefinementNear O2 R2.object ref2 (h.base 0) ∧
    (∀ᶠ x in 𝓝 (h.base 0), h4MovingAffineClockAtV1 R2.object x) ∧
    ∀ q : CalibratedAffineHom ι κ,
      IsCalibratedAffinePhysicalArrow C D rho E phi psi q A →
      h.base = q.base →
      (∀ x y, AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f x y ↔
        AtlasMapsTo C.O C.phi D.O D.phi q.Vsrc q.f x y) →
      (∀ i i' j x x', x ∈ h.Vsrc i → x' ∈ q.Vsrc i' →
        AtlasSame C.O C.phi (i, x) (i', x') →
        AtlasInChart D.O (h.f (i, x)) j → AtlasInChart D.O (q.f (i', x')) j →
        q.unit i' j x' * C.c i i' x = h.unit i j x ∧
        (q.unit i' j x')⁻¹ * C.a i i' x + q.shift i' j x' = h.shift i j x) →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine R1.object) (opToCalibratedAffine R2.object)
        (H, A) (h4CompAffHom D (h4CompAffHom C R1.fromHom q) R2.toHom, A)

end ProjectiveTwistorEinsteinGerms.Cards

end
