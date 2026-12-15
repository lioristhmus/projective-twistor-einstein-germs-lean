module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Retain the actual designated points in the source, target, and one middle chart.
The old glued maps in both directions are used on the common phase window.
On every source angular test window one obtains the same non-diagonal
counit unit on a neighborhood of the prescribed target point. -/
def T_h_4c2c_fixed_roundtrip_actual_rooted_module_cell_v1 : Prop :=
  ∀ {ι κ α β : Type} [Fintype α] [Fintype β] {Lam : ℂ}
    (O : IndependentOperatorTuple ι) (I : IndependentOperatorTuple κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (k : ι → κ → F1ZSym → F1ZSym) (l : κ → ι → F1ZSym → F1ZSym)
    (T : ι → ι → κ → κ → F1ZSym) (G : κ → κ → ι → ι → F1ZSym)
    (_hO : IsIndependentOperatorObjectV2 Lam O) (_hI : IsIndependentOperatorObjectV2 Lam I)
    (_hh : h4c2cIsQuantizedOperatorArrow O I rho E phi psi h 1 k)
    (_hg : h4c2cIsQuantizedOperatorArrow I O rho E phi psi g 1 l)
    (_hT : h4c2cHasOperatorOverlapUnits O I h k T)
    (_hC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine I) h)
    (_hD : IsCalibratedAffineComparison (opToCalibratedAffine I) (opToCalibratedAffine O) g)
    (_hRT : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
      (h4CompAffHom (opToCalibratedAffine I) h g) (idCalibratedAffineHom (opToCalibratedAffine O)))
    (h0 : h.base 0 = 0) (g0 : g.base 0 = 0)
    {keepO : MPt → ι → H3ModQ → Prop} {keepI : MPt → κ → H3ModQ → Prop}
    (NO : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) keepO)
    (NI : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => (0 : MPt)) keepI)
    (hTo : h4HasSliceGluedModuleMapsV1 O I h k T NO (h0.symm ▸ NI))
    (hFrom : h4HasSliceGluedModuleMapsV1 I O g l G NI (g0.symm ▸ NO))
    (_hRevSelect : ∀ j i u, (u,(1 : ℂ)) ∈ h4ModTgtAtV1 I O g 0 j i →
      ∃ Q : H4FinitePhysicalParentV1 I O g l, Q.i = j ∧ Q.j = i ∧ Q.center = u)
    (W₀ : ι → Set P9Pt) (Z₀ : κ → Set P9Pt)
    (_hW₀ : IsAtlasNbhd O.UY O.OY O.phiY W₀ {p | ∃ a b z, p = O.Q 0 a b z})
    (_hZ₀ : IsAtlasNbhd I.UY I.OY I.phiY Z₀ {p | ∃ a b z, p = I.Q 0 a b z}),
    ∀ (i b : ι) (j : κ) (u v w : ℂ × ℂ),
    let src := fun (c : ι) (a : ℂ × ℂ) => O.Q 0 (O.modPatch c).1 (O.modPatch c).2 a
    let tgt := I.Q 0 (I.modPatch j).1 (I.modPatch j).2 w
    AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f (src i u) tgt →
    AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f (src b v) tgt →
    (w,(1 : ℂ)) ∈ h4ModTgtAtV1 O I h 0 i j →
    (w,(1 : ℂ)) ∈ h4ModTgtAtV1 O I h 0 b j →
    ∀ (N : Set H3ModQ), IsOpen N → (![u.1,u.2] : H3ModQ) ∈ N →
    ∀ (V W : Set F1PhasePt), IsOpen V → f1IsConic V → IsOpen W → f1IsConic W →
    V ⊆ I.O3Op j j j → V ⊆ opCompDov O I h b i j j → W ⊆ opCompDtgt I O g j b →
    MapsTo (opCompPhaseMap I g j b) W V →
    h1SymbolSkyLift O 0 b (v,(1 : ℂ)) ∈ W → h1SymbolSkyLift I 0 j (w,(1 : ℂ)) ∈ V →
    ∀ (P : F1ZSym), f1ZIsAnalytic 0 W P →
    (∀ (B : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) NO (h0.symm ▸ NI)),
      B.P.i = b → B.P.j = j → ∀ z ∈ B.window,
      ∀ (N_s N_t : Set H3ModQ), IsOpen N_s → IsOpen N_t → B.P.angle z ∈ N_s → z ∈ N_t →
      ∃ V_s V_t : Set H3ModQ, IsOpen V_s ∧ IsOpen V_t ∧ B.P.angle z ∈ V_s ∧ z ∈ V_t ∧
        V_s ⊆ N_s ∧ V_t ⊆ N_t ∧ V_s ⊆ B.P.source ∧ V_t ⊆ B.window ∧
        MapsTo B.P.angle V_t V_s ∧ MapsTo B.P.angleInv V_s V_t ∧
        ∀ d v, opModIsAnalytic d (h1SymbolCone V_s) v → opModEqOn (h1SymbolCone V_s)
          ((Classical.choose (Classical.choose_spec hFrom)) j b
            ((Classical.choose (Classical.choose_spec hTo)) b j v)) (O.modAct 0 b P v)) →
    let F := Classical.choose (Classical.choose_spec hTo)
    let H := Classical.choose (Classical.choose_spec hFrom)
    let U := f1ZProd 0 0
      (l j b (f1ZProd 0 0 (f1ZAdjoint 0 (I.COp j j j)) (f1ZAdjoint 0 (T b i j j)))) P
    ∃ V_b : Set H3ModQ, IsOpen V_b ∧ (![v.1,v.2] : H3ModQ) ∈ V_b ∧
      ∀ d v, opModIsAnalytic d (h1SymbolCone N) v →
      opModEqOn (h1SymbolCone V_b) (H j b (F i j v)) (O.modAct 0 b U (O.tauMod 0 b i v))

end ProjectiveTwistorEinsteinGerms.Cards

end
