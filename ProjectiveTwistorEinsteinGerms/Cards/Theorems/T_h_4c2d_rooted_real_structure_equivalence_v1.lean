module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_real_structure_v1

/-!
# Appendix H.4 Block C2d: Rooted Lorentz Real-Structure Equivalence (`T_h_4c2d_rooted_real_structure_equivalence_v1`)

Pure statement card (zero `T_*`/`C_*`/`S_*` imports; pure rooted predicates, no extra symbol-law or raw frame assumptions;
manuscript L4756–4760, Thm. G.5, Prop. 8.4):
1. Equivalence relation (`refl`/`symm`/`trans`), `P`-uniqueness, and gauge-change invariance on `IsRootedOpRealStructureV1`.
2. Transport of `IsRootedOpRealStructureV1` along paired rooted physical comparisons & H.4 gauge identification (`Z2 = k(J1_c(Ū_c)) k(Z1) V`).
3. Rooted real-structure faithfulness, real-compatible full-spin Hom equivalence, Real-diagram lifting, composition/id, and central-spin distinction.
4. Constructive Lorentz real witness with nontrivial `Z_U`, ruling swap, and central Spin `FullSpinGroup.central = (-1, -1) ≠ 1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

def T_h_4c2d_rooted_real_structure_equivalence_v1 : Prop :=
  -- (1) Equivalence relation (refl, symm, trans), sky-covering uniqueness, and gauge-change invariance.
  (∀ {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {chartSwap : ι → ι}
      {rbar r : MPt → ι → H3ModQ → Prop}
      (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar),
      IsIndependentOperatorObjectV2 Lam O →
      let Obar := conjOpTuple O
      (∀ {J_aff : CalibratedAffineHom ι ι} {JOp : ι → F1ZSym → F1ZSym} {TOp : ι → ι → F1ZSym} {ZOp : ι → F1ZSym} {jMod : ι → OpModSec → OpModSec}
          (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r),
          IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff J_aff JOp JOp TOp TOp ZOp ZOp jMod jMod (fun _ => f1ZOne)) ∧
      (∀ {J_aff1 J_aff2 : CalibratedAffineHom ι ι} {JOp1 JOp2 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 : ι → ι → F1ZSym}
          {ZOp1 ZOp2 : ι → F1ZSym} {jMod1 jMod2 : ι → OpModSec → OpModSec} {P P' : ι → F1ZSym}
          (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r)
          (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff2).base 0) r),
          IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1 →
          IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2 →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff2 J_aff1 JOp2 JOp1 TOp2 TOp1 ZOp2 ZOp1 jMod2 jMod1 (fun i => f1ZAdjoint 0 (P i)) ∧
          (RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P' →
            let J_rev1 := conjCalibratedAffineHom J_aff1; let J_rev2 := conjCalibratedAffineHom J_aff2
            ∃ W_eq : ι → Set F1PhasePt,
              (∀ i, IsOpen (W_eq i) ∧ f1IsConic (W_eq i) ∧
                W_eq i ⊆ opCompDtgt Obar O J_rev1 i (chartSwap i) ∩ opCompDtgt Obar O J_rev2 i (chartSwap i) ∧ f1ZEqOn (W_eq i) (P' i) (P i)) ∧
              (∀ (i : ι) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 →
                AtlasInChart Obar.OY (Obar.Q 0 ab1 ab2 z) i → AtlasInChart O.OY (O.Q 0 ab1' ab2' z') (chartSwap i) →
                atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i ∈ J_rev1.Vsrc i → atlasCoord Obar.phiY (Obar.Q 0 ab1 ab2 z) i ∈ J_rev2.Vsrc i →
                atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i) ∈ J_rev1.Vtgt (chartSwap i) →
                atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i) ∈ J_rev2.Vtgt (chartSwap i) →
                AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev1.Vsrc J_rev1.f (Obar.Q 0 ab1 ab2 z) (O.Q 0 ab1' ab2' z') →
                AtlasMapsTo Obar.OY Obar.phiY O.OY O.phiY J_rev2.Vsrc J_rev2.f (Obar.Q 0 ab1 ab2 z) (O.Q 0 ab1' ab2' z') →
                f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1' ab2' z') (chartSwap i)) t' ∈ W_eq i))) ∧
      (∀ {J_aff1 J_aff2 J_aff3 : CalibratedAffineHom ι ι} {JOp1 JOp2 JOp3 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 TOp3 : ι → ι → F1ZSym}
          {ZOp1 ZOp2 ZOp3 : ι → F1ZSym} {jMod1 jMod2 jMod3 : ι → OpModSec → OpModSec} {P12 P23 : ι → F1ZSym}
          (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r)
          (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff2).base 0) r)
          (C3 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff3).base 0) r),
          IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar C1 →
          IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar C2 →
          IsRootedOpRealStructureV1 O J_aff3 chartSwap JOp3 TOp3 ZOp3 jMod3 Cbar C3 →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P12 →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff2 J_aff3 JOp2 JOp3 TOp2 TOp3 ZOp2 ZOp3 jMod2 jMod3 P23 →
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff1 J_aff3 JOp1 JOp3 TOp1 TOp3 ZOp1 ZOp3 jMod1 jMod3 (fun i => f1ZProd 0 0 (P23 i) (P12 i))) ∧
      (∀ {J_aff : CalibratedAffineHom ι ι} {JOp JOp' : ι → F1ZSym → F1ZSym} {TOp : ι → ι → F1ZSym} {ZOp : ι → F1ZSym}
          {jMod : ι → OpModSec → OpModSec} {P : ι → F1ZSym}
          (C : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => (conjCalibratedAffineHom J_aff).base 0) r),
          let J_rev := conjCalibratedAffineHom J_aff
          IsRootedOpRealStructureV1 O J_aff chartSwap JOp TOp ZOp jMod Cbar C →
          (∀ i y, y ∈ J_rev.Vtgt (chartSwap i) → AtlasInChart Obar.OY (J_rev.fInv (chartSwap i, y)) i →
            atlasCoord Obar.phiY (J_rev.fInv (chartSwap i, y)) i ∈ J_rev.Vsrc i) →
          (∀ i, g5IsNormalizedUnitary (O.UOp (chartSwap i)) (P i)) →
          (∀ i, f1IsSheafLocalOpMap (Obar.UOp i) (opCompDtgt Obar O J_rev i (chartSwap i)) (JOp' i)
            (opCompPhaseMap Obar J_rev i (chartSwap i))) →
          (∀ i V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ Obar.UOp i →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opCompDtgt Obar O J_rev i (chartSwap i) →
            Set.MapsTo (opCompPhaseMap Obar J_rev i (chartSwap i)) V_tgt V_src →
            ∀ m A, f1ZIsAnalytic m V_src A → f1ZEqOn V_tgt (JOp' i A) (g5Ad (P i) m (JOp i A))) →
          let TOp' : ι → ι → F1ZSym := fun i j => f1ZProd 0 0 (f1ZProd 0 0 (P i) (TOp i j)) (f1ZAdjoint 0 (O.phiOp (chartSwap i) (chartSwap j) (P j)))
          let ZOp' : ι → F1ZSym := fun i => f1ZProd 0 0 (f1ZProd 0 0 (P (chartSwap i)) (JOp (chartSwap i) (f1ZConj (P i)))) (ZOp i)
          let jMod' : ι → OpModSec → OpModSec := fun i v => O.modAct 0 (chartSwap i) (P i) (jMod i v)
          IsRootedOpRealStructureV1 O J_aff chartSwap JOp' TOp' ZOp' jMod' Cbar C ∧
          (∀ i, g5IsNormalizedUnitary (opRealDsqV2 O J_aff chartSwap i) (ZOp' i)) ∧
          (∀ i j, g5IsNormalizedUnitary (opCompDov Obar O J_rev i j (chartSwap i) (chartSwap j)) (TOp' i j)) ∧
          RootedOpRealNormalizedIsoV1 O chartSwap J_aff J_aff JOp JOp' TOp TOp' ZOp ZOp' jMod jMod' P ∧
          (∀ (R : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := fun i _ => JOp' i) Cbar C),
            R.P.j = chartSwap R.P.i →
            (h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod i) ↔
              h4GluedSliceWindowSlitMarkComparisonV1 R (fun i _ => jMod' i))) ∧
          (∀ (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (hL : OpModDomLiftsInto O 0 (chartSwap i) U W) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W) (w : H1SymbolSection W),
            ∃ hw' : opModIsAnalytic 0 W (O.modAct 0 (chartSwap i) (P i) w.val),
              (Quot.mk (H1RootGermRelV1 (O := O) (x := 0) (i := chartSwap i) (p := p)) ⟨U, W, hL, hp, ⟨O.modAct 0 (chartSwap i) (P i) w.val, hw'⟩⟩ :
                H1RootGermV1 O 0 (chartSwap i) p) = Quot.mk _ ⟨U, W, hL, hp, w⟩ ∧
              opModPrincipal 0 (O.modAct 0 (chartSwap i) (P i) w.val) p.1 p.2 = opModPrincipal 0 w.val p.1 p.2))) ∧
  -- (2) Transport of `IsRootedOpRealStructureV1` along paired rooted physical comparisons & H.4 gauge identification.
  (∀ {Lam : ℂ} {ι κ α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho1 rho2 : ℝ} {E1 E2 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 : Point → Point}
      {J_aff1 : CalibratedAffineHom ι ι} {c1 : ι → ι} {JOp1 : ι → F1ZSym → F1ZSym} {TOp1 : ι → ι → F1ZSym} {ZOp1 : ι → F1ZSym} {jMod1 : ι → OpModSec → OpModSec}
      {c12 : OpPhysicalComparison ι κ} {c21 : OpPhysicalComparison κ ι} {rbar1 r1 : MPt → ι → H3ModQ → Prop} {r2 : MPt → κ → H3ModQ → Prop}
      (Cbar1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O1) (fun _ => (0 : MPt)) rbar1)
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O1) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r1)
      (C1_0 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O1) (fun _ => (0 : MPt)) r1)
      (C2_12 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O2) (fun _ => c12.affHom.base 0) r2)
      (C2_0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O2) (fun _ => (0 : MPt)) r2)
      (C1_21 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O1) (fun _ => c21.affHom.base 0) r1)
      (i : ι) (j cj : κ) (U1 U1c U2 U2c : Set F1PhasePt) (W1 W1c W2 W2c : Set ((ℂ × ℂ) × ℂ)) (U_c V : F1ZSym),
      let O1bar := conjOpTuple O1; let J_rev1 := conjCalibratedAffineHom J_aff1
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsRootedOpRealStructureV1 O1 J_aff1 c1 JOp1 TOp1 ZOp1 jMod1 Cbar1 C1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c12 C1_0 C2_12 → IsRootedOpPhysicalComparisonV1 O2 O1 rho1 E1 phi1 psi1 c21 C2_0 C1_21 →
      c12.affHom.base 0 = 0 → c21.affHom.base 0 = 0 →
      (hL1 : OpModDomLiftsInto O1 0 i U1 W1) → (hL1c : OpModDomLiftsInto O1 0 (c1 i) U1c W1c) →
      (hL2 : OpModDomLiftsInto O2 0 j U2 W2) → (hL2c : OpModDomLiftsInto O2 0 cj U2c W2c) →
      U1 ⊆ opRealDsqV2 O1 J_aff1 c1 i → W1 ⊆ opRealDmodSqV2 O1 J_aff1 c1 i →
      U1c ⊆ opCompDtgt O1bar O1 J_rev1 i (c1 i) → U1 ⊆ opCompDtgt O1bar O1 J_rev1 (c1 i) i →
      U2 ⊆ opCompDtgt O1 O2 c12.affHom i j → U2c ⊆ opCompDtgt O1 O2 c12.affHom (c1 i) cj →
      U1 ⊆ opCompDtgt O2 O1 c21.affHom j i → U1c ⊆ opCompDtgt O2 O1 c21.affHom cj (c1 i) →
      Set.MapsTo (opCompPhaseMap O1bar J_rev1 i (c1 i)) U1c (f1ConjPhaseSet U1) → Set.MapsTo (opCompPhaseMap O1bar J_rev1 (c1 i) i) U1 (f1ConjPhaseSet U1c) →
      Set.MapsTo (opCompPhaseMap O1 c12.affHom i j) U2 U1 → Set.MapsTo (opCompPhaseMap O1 c12.affHom (c1 i) cj) U2c U1c →
      Set.MapsTo (opCompPhaseMap O2 c21.affHom j i) U1 U2 → Set.MapsTo (opCompPhaseMap O2 c21.affHom cj (c1 i)) U1c U2c →
      OpCompModPair O1bar O1 J_rev1 i (c1 i) (opConjModDom W1) W1c → OpCompModPair O1bar O1 J_rev1 (c1 i) i (opConjModDom W1c) W1 →
      OpCompModPair O1 O2 c12.affHom i j W1 W2 → OpCompModPair O2 O1 c21.affHom j i W2 W1 →
      OpCompModPair O1 O2 c12.affHom (c1 i) cj W1c W2c → OpCompModPair O2 O1 c21.affHom cj (c1 i) W2c W1c →
      g5IsNormalizedUnitary U1c U_c → g5IsNormalizedUnitary U2 V →
      (∀ m Q, f1ZIsAnalytic m U1c Q → f1ZEqOn U1c (c21.kOp cj (c1 i) (c12.kOp (c1 i) cj Q)) (g5Ad U_c m Q)) →
      (∀ m P, f1ZIsAnalytic m U2 P → f1ZEqOn U2 (c12.kOp i j (c21.kOp j i P)) (g5Ad V m P)) →
      (∀ d v, opModIsAnalytic d W1c v → opModEqOn W1c (c21.FMod cj (c1 i) (c12.FMod (c1 i) cj v)) (O1.modAct 0 (c1 i) U_c v)) →
      (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (c12.FMod i j (c21.FMod j i w)) (O2.modAct 0 j V w)) →
      let J2 : F1ZSym → F1ZSym := fun P => c12.kOp (c1 i) cj (JOp1 i (f1ZConj (c21.kOp j i (f1ZConj P))))
      let J2_c : F1ZSym → F1ZSym := fun P => c12.kOp i j (JOp1 (c1 i) (f1ZConj (c21.kOp cj (c1 i) (f1ZConj P))))
      let Z2 : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 (c12.kOp i j (JOp1 (c1 i) (f1ZConj U_c))) (c12.kOp i j (ZOp1 i))) V
      let j2 : OpModSec → OpModSec := fun w => c12.FMod (c1 i) cj (jMod1 i (opModSecConj (c21.FMod j i (opModSecConj w))))
      let j2_c : OpModSec → OpModSec := fun w => c12.FMod i j (jMod1 (c1 i) (opModSecConj (c21.FMod cj (c1 i) (opModSecConj w))))
      g5IsNormalizedUnitary U2 Z2 ∧ (∀ m P, f1ZIsAnalytic m U2 P → f1ZEqOn U2 (J2_c (f1ZConj (J2 (f1ZConj P)))) (g5Ad Z2 m P)) ∧
      h4IsOpModSemiOn (f1ConjPhaseSet U2) (opConjModDom W2) W2c ((conjOpTuple O2).modAct 0 j) (O2.modAct 0 cj) J2 j2 ∧
      h4IsOpModSemiOn (f1ConjPhaseSet U2c) (opConjModDom W2c) W2 ((conjOpTuple O2).modAct 0 cj) (O2.modAct 0 j) J2_c j2_c ∧
      (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (j2_c (opModSecConj (j2 (opModSecConj w)))) (O2.modAct 0 j Z2 w)) ∧
      (∀ (J2' J2'_c : F1ZSym → F1ZSym) (Z2' P P_c : F1ZSym) (j2' j2'_c : OpModSec → OpModSec),
        g5IsNormalizedUnitary U2 Z2' → g5IsNormalizedUnitary U2 P → g5IsNormalizedUnitary U2c P_c →
        (∀ m Q, f1ZIsAnalytic m U2 Q → f1ZEqOn U2 (J2'_c (f1ZConj (J2' (f1ZConj Q)))) (g5Ad Z2' m Q)) →
        (∀ m Q, f1ZIsAnalytic m (f1ConjPhaseSet U2) Q → f1ZEqOn U2c (J2' Q) (g5Ad P_c m (J2 Q))) →
        (∀ m Q, f1ZIsAnalytic m (f1ConjPhaseSet U2c) Q → f1ZEqOn U2 (J2'_c Q) (g5Ad P m (J2_c Q))) →
        (∀ d w, opModIsAnalytic d (opConjModDom W2) w → opModEqOn W2c (j2' w) (O2.modAct 0 cj P_c (j2 w))) →
        (∀ d w, opModIsAnalytic d (opConjModDom W2c) w → opModEqOn W2 (j2'_c w) (O2.modAct 0 j P (j2_c w))) →
        let Z_coc : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 P (J2_c (f1ZConj P_c))) Z2
        g5IsNormalizedUnitary U2 Z_coc ∧ f1ZEqOn U2 Z2' Z_coc ∧
        (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (j2'_c (opModSecConj (j2' (opModSecConj w)))) (O2.modAct 0 j Z2' w)) ∧
        (∀ (w : H1SymbolSection (opConjModDom W2)) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W2c) (hj2 : opModIsAnalytic 0 W2c (j2 w.val)) (hj2' : opModIsAnalytic 0 W2c (j2' w.val)),
          (Quot.mk (H1RootGermRelV1 (O := O2) (x := 0) (i := cj) (p := p)) ⟨U2c, W2c, hL2c, hp, ⟨j2' w.val, hj2'⟩⟩ : H1RootGermV1 O2 0 cj p) =
            Quot.mk _ ⟨U2c, W2c, hL2c, hp, ⟨j2 w.val, hj2⟩⟩ ∧ opModPrincipal 0 (j2' w.val) p.1 p.2 = opModPrincipal 0 (j2 w.val) p.1 p.2))) ∧
  -- (3) Rooted real-structure faithfulness, real-compatible full-spin Hom equivalence, Real-diagram lifting, composition/id.
  ((∀ {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {J_aff1 J_aff2 : CalibratedAffineHom ι ι} {chartSwap : ι → ι} {JOp1 JOp2 : ι → F1ZSym → F1ZSym} {TOp1 TOp2 : ι → ι → F1ZSym}
      {ZOp1 ZOp2 : ι → F1ZSym} {jMod1 jMod2 : ι → OpModSec → OpModSec} {c1 c2 : OpPhysicalComparison ι ι} {rbar r : MPt → ι → H3ModQ → Prop}
      (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O) (fun _ => (0 : MPt)) rbar)
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => c1.affHom.base 0) r)
      (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => c2.affHom.base 0) r),
      IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam (conjOpTuple O) →
      h4HasLocalSkyModuleDataV1 O (c1.affHom.base 0) → h4RootSliceStandardAtV1 C1 → (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ C1 = C2) →
      c1.affHom = conjCalibratedAffineHom J_aff1 → c2.affHom = conjCalibratedAffineHom J_aff2 → c1.spin = c2.spin →
      (∀ i, c1.kOp i (chartSwap i) = JOp1 i ∧ c2.kOp i (chartSwap i) = JOp2 i ∧ c1.FMod i (chartSwap i) = jMod1 i ∧ c2.FMod i (chartSwap i) = jMod2 i) →
      (∀ i j, c1.TOp i j (chartSwap i) (chartSwap j) = TOp1 i j ∧ c2.TOp i j (chartSwap i) (chartSwap j) = TOp2 i j) →
      IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi c1 Cbar C1 → IsRootedOpPhysicalComparisonV1 (conjOpTuple O) O rho E phi psi c2 Cbar C2 →
      (∀ h1 : c1.affHom.base 0 = (conjCalibratedAffineHom J_aff1).base 0, IsRootedOpRealStructureV1 O J_aff1 chartSwap JOp1 TOp1 ZOp1 jMod1 Cbar (h1 ▸ C1)) →
      (∀ h2 : c2.affHom.base 0 = (conjCalibratedAffineHom J_aff2).base 0, IsRootedOpRealStructureV1 O J_aff2 chartSwap JOp2 TOp2 ZOp2 jMod2 Cbar (h2 ▸ C2)) →
      (RootedOpRealEquivV1 O chartSwap J_aff1 J_aff2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 ↔
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_aff1 J_aff2)) ∧
   (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {J1 : CalibratedAffineHom ι ι} {J2 : CalibratedAffineHom κ κ},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O1) J1 → IsCalibratedAffineRealityInvolution (opToCalibratedAffine O2) J2 →
      (∀ {c1 c2 : OpPhysicalComparison ι κ} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
          (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c1.affHom.base 0) rt)
          (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c2.affHom.base 0) rt),
          h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) → h4RootSliceStandardAtV1 Ct1 → (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
          IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 → IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
          (IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c1 → OpPhysicalHomEquivV2 O1 O2 c1 c2 → IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c2) ∧
          (IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c1 → IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c2 →
            (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (c1.affHom, c1.spin) (c2.affHom, c2.spin)))) ∧
      (∀ {rhoB : ℝ} {EB : Point → Matrix Index Index ℂ} {phiB psiB : Point → Point} {c cA cB : OpPhysicalComparison ι κ}
          {rbar : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
          (Cbar1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => conjOpTuple O1) (fun _ => (0 : MPt)) rbar)
          (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cA.affHom.base 0) rt)
          (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cB.affHom.base 0) rt),
          IsIndependentOperatorObjectV2 Lam (conjOpTuple O1) → h4HasLocalSkyModuleDataV1 O2 (cA.affHom.base 0) →
          h4RootSliceStandardAtV1 CtA → (∀ h0 : cA.affHom.base 0 = cB.affHom.base 0, h0 ▸ CtA = CtB) →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rhoB EB phiB psiB c.affHom c.spin →
          cA.affHom = h4CompAffHom (opToCalibratedAffine O1) (conjCalibratedAffineHom J1) c.affHom → cA.spin = c.spin →
          cB.affHom = h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O2)) (conjCalibratedAffineHom c.affHom) (conjCalibratedAffineHom J2) →
          cB.spin = spinConj c.spin →
          IsRootedOpPhysicalComparisonV1 (conjOpTuple O1) O2 rho E phi psi cA Cbar1 CtA → IsRootedOpPhysicalComparisonV1 (conjOpTuple O1) O2 rho E phi psi cB Cbar1 CtB →
          (OpPhysicalHomEquivV2 (conjOpTuple O1) O2 cA cB ↔ IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c))) ∧
   ((IsRealLorentzSpin 1 ∧ IsRealLorentzSpin FullSpinGroup.central ∧ FullSpinGroup.central ≠ 1 ∧
      (∀ A B, IsRealLorentzSpin A → IsRealLorentzSpin B → IsRealLorentzSpin (A * B)) ∧
      (∀ A, IsRealLorentzSpin A → IsRealLorentzSpin A⁻¹) ∧ (∀ A, IsRealLorentzSpin A ↔ spinConj A = A)) ∧
    (∀ {Lam : ℂ} {ι κ μ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {O3 : IndependentOperatorTuple μ}
        {J1 : CalibratedAffineHom ι ι} {J2 : CalibratedAffineHom κ κ} {J3 : CalibratedAffineHom μ μ}
        {c12 : OpPhysicalComparison ι κ} {c23 : OpPhysicalComparison κ μ} {c13 : OpPhysicalComparison ι μ},
        IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsIndependentOperatorObjectV2 Lam O3 →
        IsCalibratedAffineRealityInvolution (opToCalibratedAffine O1) J1 → IsCalibratedAffineRealityInvolution (opToCalibratedAffine O2) J2 →
        IsCalibratedAffineRealityInvolution (opToCalibratedAffine O3) J3 → IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) c12.affHom →
        IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O3) c23.affHom →
        IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O3) c13.affHom →
        IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c12 → IsRealCompatibleOpComparisonV1 O2 O3 J2 J3 c23 → c13.spin = c23.spin * c12.spin →
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O3) c13.affHom (h4CompAffHom (opToCalibratedAffine O2) c12.affHom c23.affHom) →
        IsRealCompatibleOpComparisonV1 O1 O3 J1 J3 c13) ∧
    (∀ (Lam : ℂ) (ι : Type) [Fintype ι] (O : IndependentOperatorTuple ι) (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point),
        IsIndependentOperatorObjectV2 Lam O →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O) rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1 →
        ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι),
          IsIndependentOperatorObjectV2 Lam R ∧ IsOpFiniteRefinementV2 O R ref ∧
          IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧ IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R FullSpinGroup.central) ∧
          ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) (h4IdOpComparison R FullSpinGroup.central) ∧
          (∀ J_R : CalibratedAffineHom (Fin n) (Fin n), IsCalibratedAffineRealityInvolution (opToCalibratedAffine R) J_R →
            IsRealCompatibleOpComparisonV1 R R J_R J_R (h4IdOpComparison R 1) ∧ IsRealCompatibleOpComparisonV1 R R J_R J_R (h4IdOpComparison R FullSpinGroup.central)) ∧
          ∀ {α : Type} [Fintype α] {rt : MPt → Fin n → H3ModQ → Prop}
            (CR : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => R) (fun _ => (0 : MPt)) rt) (spin : FullSpinGroup.Spin)
            (W : H4RootedPhysicalSliceWindowV1 (h := (h4IdOpComparison R spin).affHom) (k := (h4IdOpComparison R spin).kOp) CR CR),
            h4GluedSliceWindowSlitMarkComparisonV1 W (h4IdOpComparison R spin).FMod))) ∧
  -- (4) Constructive Lorentz real witness: nontrivial `Z_U`, ruling swap, and central Spin `(-1, -1)`.
  ((∃ (J_U J_cU : F1ZSym → F1ZSym) (EJ_U EJ_cU : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Z_U Z_cU : F1ZSym) (j_U j_cU : G1ModForm → G1ModForm),
      let W := g1ConeDom Set.univ
      f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U ∧
      f1IsLocalOpMap f1ConicSector f1ConicSector J_cU EJ_cU ∧
      g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_cU Z_U Z_cU ∧
      g5SatisfiesRealModSquare W W j_U j_cU Z_U ∧
      g5SatisfiesRealModSquare W W j_cU j_U Z_cU ∧
      ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_U f) (j_U g)) ∧
       (∀ f g, g1ModEqOn W (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
       (∀ c f, g1ModEqOn W (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧
       (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U f)) ∧
       (∃ j_U_inv : G1ModForm → G1ModForm, ∀ d f, g1ModIsAnalytic d W f →
         g1ModIsAnalytic d W (j_U_inv f) ∧ g1ModEqOn W (j_U_inv (j_U f)) f ∧ g1ModEqOn W (j_U (j_U_inv f)) f) ∧
       (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
         f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
         g1ModEqOn W (j_U (g5ModFormConj (g1Act m P f)))
           (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f))))) ∧
      ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_cU f) (j_cU g)) ∧
       (∀ f g, g1ModEqOn W (j_cU (g1ModAdd f g)) (g1ModAdd (j_cU f) (j_cU g))) ∧
       (∀ c f, g1ModEqOn W (j_cU (g1ModSmul c f)) (g1ModSmul c (j_cU f))) ∧
       (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU f)) ∧
       (∃ j_cU_inv : G1ModForm → G1ModForm, ∀ d f, g1ModIsAnalytic d W f →
         g1ModIsAnalytic d W (j_cU_inv f) ∧ g1ModEqOn W (j_cU_inv (j_cU f)) f ∧ g1ModEqOn W (j_cU (j_cU_inv f)) f) ∧
       (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
         f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
         g1ModEqOn W (j_cU (g5ModFormConj (g1Act m P f)))
           (g1Act m (J_cU (f1ZConj P)) (j_cU (g5ModFormConj f))))) ∧
      (∀ q ∈ f1ConicSector,
        EJ_U (fun x => x.1 1) q = q.1 2 ∧ EJ_U (fun x => x.1 2) q = q.1 1 ∧
        EJ_cU (fun x => x.1 1) q = q.1 2 ∧ EJ_cU (fun x => x.1 2) q = q.1 1) ∧
      ∃ q ∈ f1ConicSector,
        Z_U (-1) q.1 q.2 ≠ 0 ∧
        g5Ad Z_U 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 ∧
        J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 q.1 q.2 ≠
          f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 q.1 q.2 ∧
        j_U g1ModGen 1 ![0, 0] 1 ≠ 0) ∧
   (g5RulingSwapMatrix.det = -1 ∧ g5IsCompatibleLorentzPhase Complex.I ∧ f1CalibratedConePt ∈ g5RealConeLocus ∧
    IsRealLorentzSpin 1 ∧ IsRealLorentzSpin FullSpinGroup.central ∧ FullSpinGroup.central ≠ 1 ∧
    realLorentzMatrix 1 = 1 ∧ realLorentzMatrix FullSpinGroup.central = 1 ∧ IsSOPlus13 (realLorentzMatrix FullSpinGroup.central)) ∧
   (∃ (O_flat : IndependentOperatorTuple P1P1Chart) (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
      (J_aff : CalibratedAffineHom P1P1Chart P1P1Chart),
      IsIndependentOperatorObjectV2 0 O_flat ∧ IsCalibratedAffineRealityInvolution (opToCalibratedAffine O_flat) J_aff ∧
      IsOpPhysicalComparisonV2 O_flat O_flat rho2 E2 phi2 psi2 (h4IdOpComparison O_flat 1) ∧
      IsOpPhysicalComparisonV2 O_flat O_flat rho2 E2 phi2 psi2 (h4IdOpComparison O_flat FullSpinGroup.central) ∧
      IsRealCompatibleOpComparisonV1 O_flat O_flat J_aff J_aff (h4IdOpComparison O_flat 1) ∧
      IsRealCompatibleOpComparisonV1 O_flat O_flat J_aff J_aff (h4IdOpComparison O_flat FullSpinGroup.central) ∧
      ¬ OpPhysicalHomEquivV2 O_flat O_flat (h4IdOpComparison O_flat 1) (h4IdOpComparison O_flat FullSpinGroup.central)))

end ProjectiveTwistorEinsteinGerms.Cards

end
