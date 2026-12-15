module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3a2c: Global Paired Complex All-Degree Module Real Square &
Real-Slice Rooted Real Structure + Rigidity (`T_h_4c2d_lorentz_family_paired_mod_square_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) assembling:

1. **Global paired complex all-degree module real square**: on every open conic
   `W_sq ⊆ opPairedRealDmodSqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j` and every degree `d`,
   `FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj v))) =
    O_p.modAct 0 j (ZOp_p j) v`;
2. **Real-slice `IsRootedOpRealStructureV1` and strict `s ≠ 1` framing rigidity** for any
   self-conjugate fiber `(O, J_aff, chartSwap, k, TOp_full, ZOp, FMod, Cbar, C)` with finite
   paired sky-covering windows.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3a2c: global paired complex all-degree module real square and real-slice
`IsRootedOpRealStructureV1` + strict `s ≠ 1` framing rigidity. -/
def T_h_4c2d_lorentz_family_paired_mod_square_v1 : Prop :=
  -- (1) Global paired complex all-degree module real square on every open conic `W_sq ⊆ DmodSq j`.
  (∀ {Lam : ℂ} {ι γ γBar : Type} [Fintype ι] [Fintype γ] [Fintype γBar]
      {O_p O_pbar : IndependentOperatorTuple ι}
      {J_aff_p J_aff_pbar : CalibratedAffineHom ι ι}
      {chartSwap chartSwapBar : ι → ι}
      {k_p k_pbar : ι → ι → F1ZSym → F1ZSym}
      {TOp_p TOp_pbar : ι → ι → ι → ι → F1ZSym}
      {ZOp_p : ι → F1ZSym}
      {FMod_p FMod_pbar : ι → ι → OpModSec → OpModSec}
      (C_p0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O_p)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_p.modDom 0 i))
      (C_pbar0 : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => O_pbar)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_pbar.modDom 0 i))
      (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => conjOpTuple O_pbar)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_pbar).modDom 0 i))
      (Cbar_pbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O_p)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_p).modDom 0 i))
      (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O_p)
        (fun _ => (conjCalibratedAffineHom J_aff_pbar).base 0)
        (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_p.modDom 0 i))
      (C_pbar : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => O_pbar)
        (fun _ => (conjCalibratedAffineHom J_aff_p).base 0)
        (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_pbar.modDom 0 i)),
      let Obar_p := conjOpTuple O_pbar
      let Obar_pbar := conjOpTuple O_p
      let J_rev_p := conjCalibratedAffineHom J_aff_pbar
      let J_rev_pbar := conjCalibratedAffineHom J_aff_p
      let Dsq_p : ι → Set F1PhasePt :=
        fun j => opPairedRealDsqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j
      IsIndependentOperatorObjectV2 Lam O_p →
      IsIndependentOperatorObjectV2 Lam Obar_p →
      IsIndependentOperatorObjectV2 (star Lam) O_pbar →
      IsIndependentOperatorObjectV2 (star Lam) Obar_pbar →
      (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) →
      IsCalibratedAffineComparison (opToCalibratedAffine Obar_p) (opToCalibratedAffine O_p) J_rev_p →
      IsCalibratedAffineComparison (opToCalibratedAffine Obar_pbar) (opToCalibratedAffine O_pbar) J_rev_pbar →
      J_rev_p.base 0 = 0 → J_rev_pbar.base 0 = 0 →
      h4c2cIsQuantizedOperatorArrow Obar_p O_p 1 (fun _ => 1) id id J_rev_p 1 k_p →
      h4c2cIsQuantizedOperatorArrow Obar_pbar O_pbar 1 (fun _ => 1) id id J_rev_pbar 1 k_pbar →
      h4RootSliceStandardAtV1 C_p0 → h4RootSliceStandardAtV1 C_pbar0 →
      (∀ h0 : J_rev_p.base 0 = 0,
        Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O_p)
          (fun _ => x) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_p.modDom 0 i)) C_p0 h0.symm = C_p) →
      (∀ h0 : J_rev_pbar.base 0 = 0,
        Eq.rec (motive := fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => O_pbar)
          (fun _ => x) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_pbar.modDom 0 i)) C_pbar0 h0.symm = C_pbar) →
      (∀ I z, Cbar_p.flat 0 I z = star (C_pbar0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) →
      (∀ I z, Cbar_pbar.flat 0 I z = star (C_p0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) →
      (∀ (a : γBar) (s : MPt) (hs : s ∈ Cbar_p.X a) (pt : (ℂ × ℂ) × ℂ)
        (hp : pt ∈ h1SymbolCone (Cbar_p.V a)) (v : H1RootGermRepV1 Obar_p 0 (Cbar_p.index a) pt),
        v.W ⊆ h1SymbolCone (Cbar_p.V a) →
        h1GermAngularReadV1 (Cbar_p.line a) s hs pt hp (Quot.mk _ v) =
          star ((C_pbar0.line a).frame.line (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
            opModPrincipal 0 (C_pbar0.standard a 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2))) →
      (∀ (a : γ) (s : MPt) (hs : s ∈ Cbar_pbar.X a) (pt : (ℂ × ℂ) × ℂ)
        (hp : pt ∈ h1SymbolCone (Cbar_pbar.V a)) (v : H1RootGermRepV1 Obar_pbar 0 (Cbar_pbar.index a) pt),
        v.W ⊆ h1SymbolCone (Cbar_pbar.V a) →
        h1GermAngularReadV1 (Cbar_pbar.line a) s hs pt hp (Quot.mk _ v) =
          star ((C_p0.line a).frame.line (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
            opModPrincipal 0 (C_p0.standard a 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2))) →
      (∀ a : γBar, Cbar_p.index a = C_pbar0.index a ∧ Cbar_p.X a = Set.univ ∧ C_pbar0.X a = Set.univ ∧
        Cbar_p.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_pbar0.V a}) →
      (∀ a : γ, Cbar_pbar.index a = C_p0.index a ∧ Cbar_pbar.X a = Set.univ ∧ C_p0.X a = Set.univ ∧
        Cbar_pbar.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_p0.V a}) →
      IsRootedOpPhysicalComparisonV1 Obar_p O_p 1 (fun _ => 1) id id
        ⟨J_rev_p, 1, k_p, TOp_p, FMod_p⟩ Cbar_p C_p →
      IsRootedOpPhysicalComparisonV1 Obar_pbar O_pbar 1 (fun _ => 1) id id
        ⟨J_rev_pbar, 1, k_pbar, TOp_pbar, FMod_pbar⟩ Cbar_pbar C_pbar →
      (∀ R : H4RootedPhysicalSliceWindowV1 (h := J_rev_p) (k := k_p) Cbar_p C_p,
        h4GluedSliceWindowSlitMarkComparisonV1 R FMod_p) →
      (∀ R : H4RootedPhysicalSliceWindowV1 (h := J_rev_pbar) (k := k_pbar) Cbar_pbar C_pbar,
        h4GluedSliceWindowSlitMarkComparisonV1 R FMod_pbar) →
      (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar_p O_p J_rev_p 0 i j →
        ∃ P : H4RootedPhysicalSliceWindowV1 (h := J_rev_p) (k := k_p) Cbar_p C_p,
          P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2]) →
      (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar_pbar O_pbar J_rev_pbar 0 i j →
        ∃ P : H4RootedPhysicalSliceWindowV1 (h := J_rev_pbar) (k := k_pbar) Cbar_pbar C_pbar,
          P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2]) →
      (∀ j : ι,
        g5IsNormalizedUnitary (Dsq_p j) (ZOp_p j) ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ O_p.UOp j →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq_p j → V_tgt ⊆ V_src →
          ∀ m P, f1ZIsAnalytic m V_src P →
            f1ZEqOn V_tgt
              (k_p (chartSwapBar j) j (f1ZConj (k_pbar j (chartSwapBar j) (f1ZConj P))))
              (g5Ad (ZOp_p j) m P)) →
      ∀ (j : ι) (W_sq : Set ((ℂ × ℂ) × ℂ)),
        IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
        W_sq ⊆ opPairedRealDmodSqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j →
        ∀ d v, opModIsAnalytic d W_sq v →
          opModEqOn W_sq
            (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj v))))
            (O_p.modAct 0 j (ZOp_p j) v)) ∧
  -- (2) Real-slice assembly of `IsRootedOpRealStructureV1` and strict `s ≠ 1` framing rigidity.
  (∀ {Lam : ℂ} {ι γ γBar : Type} [Fintype ι] [Fintype γ] [Fintype γBar]
      {O : IndependentOperatorTuple ι}
      {J_aff : CalibratedAffineHom ι ι}
      {chartSwap : ι → ι}
      {k : ι → ι → F1ZSym → F1ZSym}
      {TOp_full : ι → ι → ι → ι → F1ZSym}
      {ZOp : ι → F1ZSym}
      {FMod : ι → ι → OpModSec → OpModSec}
      (Cbar : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => conjOpTuple O)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O).modDom 0 i))
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O)
        (fun _ => (conjCalibratedAffineHom J_aff).base 0)
        (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i)),
      let Obar := conjOpTuple O
      let J_rev := conjCalibratedAffineHom J_aff
      let Dsq : ι → Set F1PhasePt := fun i => opRealDsqV2 O J_aff chartSwap i
      let jMod : ι → OpModSec → OpModSec := fun i => FMod i (chartSwap i)
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 Lam Obar →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O) J_aff →
      (∀ i, chartSwap (chartSwap i) = i) →
      h4c2cIsQuantizedOperatorArrow Obar O 1 (fun _ => 1) id id J_rev 1 k →
      h4c2cHasOperatorOverlapUnits Obar O J_rev k TOp_full →
      h4RootSliceStandardAtV1 C →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∃ i : ι,
          AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i ∧
          f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ Dsq i) →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : ι,
        let σ := O.modPatch (chartSwap i)
        (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
        (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar O J_rev 0 i (chartSwap i)) →
      (∀ i : ι,
        g5IsNormalizedUnitary (Dsq i) (ZOp i) ∧
        (∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ O.UOp i →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq i → V_tgt ⊆ V_src →
          ∀ m P, f1ZIsAnalytic m V_src P →
            f1ZEqOn V_tgt
              (k (chartSwap i) i (f1ZConj (k i (chartSwap i) (f1ZConj P))))
              (g5Ad (ZOp i) m P)) ∧
        f1ZEqOn (Dsq (chartSwap i)) (k i (chartSwap i) (f1ZConj (ZOp i))) (ZOp (chartSwap i))) →
      IsRootedOpPhysicalComparisonV1 Obar O 1 (fun _ => 1) id id
        ⟨J_rev, 1, k, TOp_full, FMod⟩ Cbar C →
      (∀ R : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := k) Cbar C,
        h4GluedSliceWindowSlitMarkComparisonV1 R FMod) →
      (∀ i j q, (q, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar O J_rev 0 i j →
        ∃ P : H4RootedPhysicalSliceWindowV1 (h := J_rev) (k := k) Cbar C,
          P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2]) →
      (∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        ∀ᶠ x in 𝓝 (0 : MPt),
          Obar.coneFrame x ≠ 0 ∧ O.coneFrame (J_rev.base x) ≠ 0 ∧
          f1IsConeLocalSystemIso (O.coneLocSys (J_rev.base x)) (Obar.coneLocSys x) (hF x) ∧
          hF x ((false, false), false) f1CalibratedConePt * Obar.coneFrame x =
            O.coneFrame (J_rev.base x)) →
      (∀ i W_sq,
        IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
        W_sq ⊆ opRealDmodSqV2 O J_aff chartSwap i →
        ∀ d v, opModIsAnalytic d W_sq v →
          opModEqOn W_sq (jMod (chartSwap i) (opModSecConj (jMod i (opModSecConj v))))
            (O.modAct 0 i (ZOp i) v)) →
      IsRootedOpRealStructureV1 O J_aff chartSwap (fun i => k i (chartSwap i))
        (fun i j => TOp_full i j (chartSwap i) (chartSwap j)) ZOp jMod Cbar C ∧
      ∀ s : ℂ, s ≠ 1 →
        ¬ IsRootedOpRealStructureV1 O J_aff chartSwap (fun i => k i (chartSwap i))
          (fun i j => TOp_full i j (chartSwap i) (chartSwap j)) ZOp
          (fun i v => opModSmul s (jMod i v)) Cbar C)

end ProjectiveTwistorEinsteinGerms.Cards

end
