module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Saturate the given physical full-spin representative on both actual
endpoint skies; preserve the original graph, affine units and translations. -/
def T_h_4c2c_moving_physical_chart_saturation_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ : Type) (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A →
    h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
    (∀ᶠ x in 𝓝 (h.base 0), h4MovingAffineClockAtV1 O2 x) →
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    let sat := h4CompAffHom D (h4CompAffHom C (idCalibratedAffineHom C) h) (idCalibratedAffineHom D)
    IsCalibratedAffinePhysicalArrow C D rho E phi psi sat A ∧ sat.base = h.base ∧
    CalibratedAffinePhysicalArrowGermEq C D (sat, A) (h, A) ∧
    (∀ a b z i, AtlasInChart C.O (C.Q 0 a b z) i → atlasCoord C.phi (C.Q 0 a b z) i ∈ sat.Vsrc i) ∧
    (∀ a b z j, AtlasInChart D.O (D.Q (h.base 0) a b z) j →
      atlasCoord D.phi (D.Q (h.base 0) a b z) j ∈ sat.Vtgt j) ∧
    (∀ p q, AtlasMapsTo C.O C.phi D.O D.phi sat.Vsrc sat.f p q ↔
      AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f p q) ∧
    (∀ i j x y, x ∈ sat.Vsrc i → AtlasSame C.O C.phi (i, x) (j, y) → y ∈ sat.Vsrc j) ∧
    (∀ i j x y, x ∈ sat.Vtgt i → AtlasSame D.O D.phi (i, x) (j, y) → y ∈ sat.Vtgt j) ∧
    (∀ (i i' : ι) (j : κ) (x x' : P9Pt), x ∈ sat.Vsrc i → x' ∈ h.Vsrc i' →
      AtlasSame C.O C.phi (i, x) (i', x') →
      AtlasInChart D.O (sat.f (i, x)) j → AtlasInChart D.O (h.f (i', x')) j →
      h.unit i' j x' * C.c i i' x = sat.unit i j x ∧
      (h.unit i' j x')⁻¹ * C.a i i' x + h.shift i' j x' = sat.shift i j x)

end ProjectiveTwistorEinsteinGerms.Cards

end
