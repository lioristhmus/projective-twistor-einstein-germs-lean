module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_h4c_path_witnesses_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Glue the original H4c physical comparison and its constructed operator paths with the existing guarded common-refinement comparator. -/
def T_j_6e_h4e_h4c_guarded_square_assembly_v1 : Prop :=
  ∀ (Λ : ℂ) {ι₁ ι₂ κ₁ κ₂ α₁ α₂ β₁ β₂ : Type}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (O₁ : IndependentOperatorTuple ι₁) (O₂ : IndependentOperatorTuple ι₂)
    (Q₁ : IndependentOperatorTuple κ₁) (Q₂ : IndependentOperatorTuple κ₂)
    (f : OpPhysicalComparison ι₁ ι₂)
    (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂) O₂ (f.affHom.base 0))
    (oldQ₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
    (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h_leg₁ : CalibratedAffineHom ι₁ κ₁) (h_leg₂ : CalibratedAffineHom ι₂ κ₂)
    (oldQ₂_y2 : H4OriginalRootAtEndpointV1 (α := β₂) Q₂ (h_leg₂.base (f.affHom.base 0)))
    (L₁ : J6eFixedMarkLegData Λ O₁ Q₁) (L₂ : J6eFixedMarkLegData Λ O₂ Q₂)
    (h_can : CalibratedAffineHom κ₁ κ₂),
  let x₂ : MPt := f.affHom.base 0
  let y₂ : MPt := h_leg₂.base x₂
  let C_O₁ := opToCalibratedAffine O₁
  let C_O₂ := opToCalibratedAffine O₂
  let C_Q₁ := opToCalibratedAffine Q₁
  let C_Q₂ := opToCalibratedAffine Q₂
  IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ Q₂ →
  h4HasLocalSkyModuleDataV1 Q₂ y₂ →
  (∀ᶠ u in 𝓝 y₂, h4MovingAffineClockAtV1 Q₂ u) →
  IsCalibratedAffinePhysicalArrow C_Q₁ C_Q₂ ρ₂ E₂ φ₂ ψ₂ h_can f.spin →
  IsCalibratedAffinePhysicalArrow C_O₁ C_Q₂ ρ₂ E₂ φ₂ ψ₂
    (h4CompAffHom C_O₂ f.affHom h_leg₂) f.spin →
  IsCalibratedAffinePhysicalArrow C_O₁ C_Q₂ ρ₂ E₂ φ₂ ψ₂
    (h4CompAffHom C_Q₁ h_leg₁ h_can) f.spin →
  CalibratedAffinePhysicalArrowGermEq C_O₁ C_Q₂
    (h4CompAffHom C_O₂ f.affHom h_leg₂, f.spin)
    (h4CompAffHom C_Q₁ h_leg₁ h_can, f.spin) →
  j6eH4cEtaTopData Λ O₁ O₂ Q₂ f root₁ oldO₂_x2 ρ₂ E₂ φ₂ ψ₂ h_leg₂ oldQ₂_y2 L₂ →
  j6eH4cEtaBottomData Λ O₁ Q₁ Q₂ root₁ oldQ₁ h_leg₁ L₁ ρ₂ E₂ φ₂ ψ₂ h_can f.spin y₂ oldQ₂_y2 →
  J6eActualNaturalitySquare Λ O₁ O₂ Q₁ Q₂ f root₁ oldO₂_x2 oldQ₁
    ρ₂ E₂ φ₂ ψ₂ h_leg₁ h_leg₂ oldQ₂_y2 L₁ L₂ h_can

end ProjectiveTwistorEinsteinGerms.Cards

end
