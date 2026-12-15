module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_roundtrip_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Every designated pair of marked angular representatives lies in the two
matched phase parents, at every nonzero scale. The actual opposite comparison
has the same two chart representatives in reverse order. -/
def T_h_4c2c_fixed_roundtrip_marked_phase_points_v1 : Prop :=
  ∀ {ι κ : Type} {Lam : ℂ} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (k : ι → κ → F1ZSym → F1ZSym) (l : κ → ι → F1ZSym → F1ZSym),
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h 1 k →
    h4c2cIsQuantizedOperatorArrow O2 O1 rho E phi psi g 1 l →
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    CalibratedAffineComparisonGermEq C C (h4CompAffHom D h g) (idCalibratedAffineHom C) →
    h.base 0 = 0 → g.base 0 = 0 →
    ∀ (W : ι → Set P9Pt) (Z : κ → Set P9Pt),
      IsAtlasNbhd C.U C.O C.phi W {p | ∃ a b z, p = C.Q 0 a b z} →
      IsAtlasNbhd D.U D.O D.phi Z {p | ∃ a b z, p = D.Q 0 a b z} →
      ∀ i j (u v : ℂ × ℂ),
        let Ps := O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 u
        let Pt := O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 v
        let x := atlasCoord O1.phiY Ps i
        let y := atlasCoord O2.phiY Pt j
        (u,(1 : ℂ)) ∈ O1.modDom 0 i → (v,(1 : ℂ)) ∈ O2.modDom 0 j →
        AtlasInChart O1.OY Ps i → AtlasInChart O2.OY Pt j →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f Ps Pt →
        AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY g.Vsrc g.f Pt Ps ∧
        h.unit i j x ≠ 0 ∧ g.unit j i y * h.unit i j x = 1 ∧
        (g.unit j i y)⁻¹ * h.shift i j x + g.shift j i y = 0 ∧
        (u,(1 : ℂ)) ∈ h4ModTgtAtV1 O2 O1 g 0 j i ∧
        ∀ t : ℂ, t ≠ 0 →
          let qs := f1ContactToPhase x t
          let qt := f1ContactToPhase y ((h.unit i j x)⁻¹ * t)
          let A := h4RoundtripPhaseSideV1 O1 O2 h g W i j
          let B := h4RoundtripPhaseSideV1 O2 O1 g h Z j i
          let Φ := opCompPhaseMap O1 h i j
          let Ψ := opCompPhaseMap O2 g j i
          qs ∈ A ∩ Ψ ⁻¹' B ∧ qt ∈ B ∩ Φ ⁻¹' A ∧ Φ qt = qs ∧ Ψ qs = qt

end ProjectiveTwistorEinsteinGerms.Cards

end
