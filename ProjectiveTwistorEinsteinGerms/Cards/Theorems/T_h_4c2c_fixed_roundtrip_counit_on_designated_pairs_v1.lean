module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Fixed-mark counit on the actual designated module pairs. The two
operator composites and both module composites use the same normalized units
and the very same two glued maps selected from the retained roots. -/
def T_h_4c2c_fixed_roundtrip_counit_on_designated_pairs_v1 : Prop :=
  ∀ {ι κ α β : Type} [Fintype α] [Fintype β] {Lam : ℂ}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (k : ι → κ → F1ZSym → F1ZSym) (l : κ → ι → F1ZSym → F1ZSym)
    {T : ι → ι → κ → κ → F1ZSym} {T' : κ → κ → ι → ι → F1ZSym},
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h 1 k →
    h4c2cIsQuantizedOperatorArrow O2 O1 rho E phi psi g 1 l →
    h4c2cHasOperatorOverlapUnits O1 O2 h k T → h4c2cHasOperatorOverlapUnits O2 O1 g l T' →
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    CalibratedAffineComparisonGermEq C C (h4CompAffHom D h g) (idCalibratedAffineHom C) →
    CalibratedAffineComparisonGermEq D D (h4CompAffHom C g h) (idCalibratedAffineHom D) →
    ∀ (h0 : h.base 0 = 0) (g0 : g.base 0 = 0)
      {keep1 : MPt → ι → H3ModQ → Prop} {keep2 : MPt → κ → H3ModQ → Prop}
      (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) keep1)
      (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => (0 : MPt)) keep2),
    let N2t : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) keep2 := h0.symm ▸ N2
    let N1t : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => g.base 0) keep1 := g0.symm ▸ N1
    h4RootSliceStandardAtV1 N1 → h4RootSliceStandardAtV1 N2 →
    ∀ (hTo : h4HasSliceGluedModuleMapsV1 O1 O2 h k T N1 N2t)
      (hFrom : h4HasSliceGluedModuleMapsV1 O2 O1 g l T' N2 N1t),
    let FTo := Classical.choose (Classical.choose_spec hTo)
    let FFrom := Classical.choose (Classical.choose_spec hFrom)
    ∃ (W : ι → Set P9Pt) (Z : κ → Set P9Pt),
      IsAtlasNbhd C.U C.O C.phi W {p | ∃ a b z, p = C.Q 0 a b z} ∧
      IsAtlasNbhd D.U D.O D.phi Z {p | ∃ a b z, p = D.Q 0 a b z} ∧
      ∀ i j, ∃ (U_s U_t : Set F1PhasePt) (P_s P_t : F1ZSym),
        let A := h4RoundtripPhaseSideV1 O1 O2 h g W i j
        let B := h4RoundtripPhaseSideV1 O2 O1 g h Z j i
        let Φ := opCompPhaseMap O1 h i j
        let Ψ := opCompPhaseMap O2 g j i
        U_s = A ∩ Ψ ⁻¹' B ∧ U_t = B ∩ Φ ⁻¹' A ∧
        IsOpen U_s ∧ f1IsConic U_s ∧ U_s ⊆ opCompDtgt O2 O1 g j i ∧
        IsOpen U_t ∧ f1IsConic U_t ∧ U_t ⊆ opCompDtgt O1 O2 h i j ∧
        Set.MapsTo Ψ U_s U_t ∧ Set.MapsTo Φ U_t U_s ∧
        (∀ q ∈ U_s, Φ (Ψ q) = q) ∧ (∀ q ∈ U_t, Ψ (Φ q) = q) ∧
        h4IsRoundtripUnitOnV1 U_s (l j i ∘ k i j) P_s ∧
        h4IsRoundtripUnitOnV1 U_t (k i j ∘ l j i) P_t ∧
        f1ZEqOn U_t (k i j P_s) P_t ∧
        (∀ (P : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) N1 N2t),
          P.P.i = i → P.P.j = j → ∀ q ∈ P.window,
          ∀ N_s N_t : Set H3ModQ, IsOpen N_s → IsOpen N_t → P.P.angle q ∈ N_s → q ∈ N_t →
          ∃ V_s V_t : Set H3ModQ,
            IsOpen V_s ∧ IsOpen V_t ∧ P.P.angle q ∈ V_s ∧ q ∈ V_t ∧ V_s ⊆ N_s ∧ V_t ⊆ N_t ∧
            V_s ⊆ P.P.source ∧ V_t ⊆ P.window ∧
            Set.MapsTo P.P.angle V_t V_s ∧ Set.MapsTo P.P.angleInv V_s V_t ∧
            ∀ d v, opModIsAnalytic d (h1SymbolCone V_s) v →
              opModEqOn (h1SymbolCone V_s) (FFrom j i (FTo i j v)) (O1.modAct 0 i P_s v)) ∧
        (∀ (Q : H4RootedPhysicalSliceWindowV1 (h := g) (k := l) N2 N1t),
          Q.P.i = j → Q.P.j = i → ∀ q ∈ Q.window,
          ∀ N_t N_s : Set H3ModQ, IsOpen N_t → IsOpen N_s → Q.P.angle q ∈ N_t → q ∈ N_s →
          ∃ V_t V_s : Set H3ModQ,
            IsOpen V_t ∧ IsOpen V_s ∧ Q.P.angle q ∈ V_t ∧ q ∈ V_s ∧ V_t ⊆ N_t ∧ V_s ⊆ N_s ∧
            V_t ⊆ Q.P.source ∧ V_s ⊆ Q.window ∧
            Set.MapsTo Q.P.angle V_s V_t ∧ Set.MapsTo Q.P.angleInv V_t V_s ∧
            ∀ d v, opModIsAnalytic d (h1SymbolCone V_t) v →
              opModEqOn (h1SymbolCone V_t) (FTo i j (FFrom j i v)) (O2.modAct 0 j P_t v))

end ProjectiveTwistorEinsteinGerms.Cards

end
