module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_roundtrip_phase_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_finite_physical_hom_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- With the chosen physical parent for one direction fixed in advance,
select an actual opposite module parent in the exchanged designated slot and
open angular windows compatible with both of their actual phase maps. -/
def T_h_4c2c_fixed_roundtrip_opposite_module_parents_v1 : Prop :=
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
    (∀ j i u, (u,(1 : ℂ)) ∈ h4ModTgtAtV1 O2 O1 g 0 j i →
      ∃ Q : H4FinitePhysicalParentV1 O2 O1 g l, Q.i = j ∧ Q.j = i ∧ Q.center = u) →
    ∀ (W : ι → Set P9Pt) (Z : κ → Set P9Pt),
      IsAtlasNbhd C.U C.O C.phi W {p | ∃ a b z, p = C.Q 0 a b z} →
      IsAtlasNbhd D.U D.O D.phi Z {p | ∃ a b z, p = D.Q 0 a b z} →
      ∀ (P : H4FinitePhysicalParentV1 O1 O2 h k) (v : H3ModQ),
        v ∈ P.target →
        ∀ N_s N_t : Set H3ModQ, IsOpen N_s → IsOpen N_t → P.angle v ∈ N_s → v ∈ N_t →
        ∃ (Q : H4FinitePhysicalParentV1 O2 O1 g l),
          Q.i = P.j ∧ Q.j = P.i ∧ Q.center = (P.angle v 0,P.angle v 1) ∧
          ∃ V_s V_t : Set H3ModQ,
            IsOpen V_s ∧ IsOpen V_t ∧ P.angle v ∈ V_s ∧ v ∈ V_t ∧
            V_s ⊆ P.source ∩ Q.target ∩ N_s ∧ V_t ⊆ P.target ∩ Q.source ∩ N_t ∧
            Set.MapsTo P.angle V_t V_s ∧ Set.MapsTo P.angleInv V_s V_t ∧
            Set.MapsTo Q.angle V_s V_t ∧ Set.MapsTo Q.angleInv V_t V_s ∧
            Set.EqOn P.angle Q.angleInv V_t ∧ Set.EqOn P.angleInv Q.angle V_s ∧
            ∀ y ∈ V_t,
              let u := P.angle y
              let i := P.i
              let j := P.j
              let x_s := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (u 0,u 1)) i
              let x_t := atlasCoord O2.phiY (O2.Q 0 (O2.modPatch j).1 (O2.modPatch j).2 (y 0,y 1)) j
              h.unit i j x_s ≠ 0 ∧ g.unit j i x_t * h.unit i j x_s = 1 ∧
              (g.unit j i x_t)⁻¹ * h.shift i j x_s + g.shift j i x_t = 0 ∧
              ∀ t : ℂ, t ≠ 0 →
              let qs := f1ContactToPhase x_s t
              let qt := f1ContactToPhase x_t ((h.unit i j x_s)⁻¹ * t)
              let A := h4RoundtripPhaseSideV1 O1 O2 h g W i j
              let B := h4RoundtripPhaseSideV1 O2 O1 g h Z j i
              let Φ := opCompPhaseMap O1 h i j
              let Ψ := opCompPhaseMap O2 g j i
              qs ∈ A ∩ Ψ ⁻¹' B ∧ qt ∈ B ∩ Φ ⁻¹' A ∧ Φ qt = qs ∧ Ψ qs = qt

end ProjectiveTwistorEinsteinGerms.Cards

end
