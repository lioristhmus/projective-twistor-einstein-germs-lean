module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The two normalized units on the matched phase parents are related
by the actual forward operator map of the fixed-mark comparison. -/
def T_h_4c2c_fixed_roundtrip_unit_transport_v1 : Prop :=
  ∀ {ι κ : Type} {Lam : ℂ} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (k : ι → κ → F1ZSym → F1ZSym) (l : κ → ι → F1ZSym → F1ZSym),
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    CalibratedAffineComparisonGermEq C C (h4CompAffHom D h g) (idCalibratedAffineHom C) →
    CalibratedAffineComparisonGermEq D D (h4CompAffHom C g h) (idCalibratedAffineHom D) →
    (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (k i j) (opCompPhaseMap O1 h i j)) →
    (∀ j i, f1IsSheafLocalOpMap (O2.UOp j) (opCompDtgt O2 O1 g j i) (l j i) (opCompPhaseMap O2 g j i)) →
    ∃ (W : ι → Set P9Pt) (Z : κ → Set P9Pt),
      IsAtlasNbhd C.U C.O C.phi W {p | ∃ a b z, p = C.Q 0 a b z} ∧
      IsAtlasNbhd D.U D.O D.phi Z {p | ∃ a b z, p = D.Q 0 a b z} ∧
      ∀ i j, ∃ (V_s V_t : Set F1PhasePt) (P_s P_t : F1ZSym),
        let A := h4RoundtripPhaseSideV1 O1 O2 h g W i j
        let B := h4RoundtripPhaseSideV1 O2 O1 g h Z j i
        let Φ := opCompPhaseMap O1 h i j
        let Ψ := opCompPhaseMap O2 g j i
        V_s = A ∩ Ψ ⁻¹' B ∧ V_t = B ∩ Φ ⁻¹' A ∧
        IsOpen V_s ∧ f1IsConic V_s ∧ V_s ⊆ opCompDtgt O2 O1 g j i ∧
        IsOpen V_t ∧ f1IsConic V_t ∧ V_t ⊆ opCompDtgt O1 O2 h i j ∧
        Set.MapsTo Ψ V_s V_t ∧ Set.MapsTo Φ V_t V_s ∧
        (∀ q ∈ V_s, Φ (Ψ q) = q) ∧ (∀ q ∈ V_t, Ψ (Φ q) = q) ∧
        h4IsRoundtripUnitOnV1 V_s (l j i ∘ k i j) P_s ∧
        h4IsRoundtripUnitOnV1 V_t (k i j ∘ l j i) P_t ∧
        f1ZEqOn V_t (k i j P_s) P_t

end ProjectiveTwistorEinsteinGerms.Cards

end
