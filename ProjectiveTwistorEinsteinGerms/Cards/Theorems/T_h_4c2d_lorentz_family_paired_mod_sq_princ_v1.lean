module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3a2b: Paired Antilinear Slit-Read Cancellation and Principal-Symbol-1
Identity (`T_h_4c2d_lorentz_family_paired_mod_sq_princ_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) establishing the principal-symbol-1 identity
`opModPrincipal 0 (T_loc opModGen0) q0 t0 = opModPrincipal 0 opModGen0 q0 t0` for the paired
complex module roundtrip from paired rooted slice windows `(R1, R2)` and paired antilinearly
conjugate root atlases `(C_p0, C_pbar0, Cbar_p, Cbar_pbar)` with exact cancellation of cone frames,
sky frames, and contact units across the two complex conjugate fibers.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3a2b: paired antilinear slit-read cancellation and principal-symbol-1 identity. -/
def T_h_4c2d_lorentz_family_paired_mod_sq_princ_v1 : Prop :=
  (∀ {Lam : ℂ} {ι γ γBar : Type} [Fintype ι] [Fintype γ] [Fintype γBar]
      {O_p O_pbar : IndependentOperatorTuple ι}
      {J_aff_p J_aff_pbar : CalibratedAffineHom ι ι}
      {chartSwap chartSwapBar : ι → ι}
      {k_p k_pbar : ι → ι → F1ZSym → F1ZSym}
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
      (∀ j : ι, g5IsNormalizedUnitary (Dsq_p j) (ZOp_p j)) →
      ∀ (j : ι) (q0 : ℂ × ℂ) (t0 : ℂ), t0 ≠ 0 →
        (q0, t0) ∈ O_p.modDom 0 j →
        f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1 ∈ Dsq_p j →
        AtlasInChart O_p.OY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j →
        ∀ (R1 : H4RootedPhysicalSliceWindowV1 (h := J_rev_pbar) (k := k_pbar) Cbar_pbar C_pbar)
          (R2 : H4RootedPhysicalSliceWindowV1 (h := J_rev_p) (k := k_p) Cbar_p C_p),
          R1.P.i = j → R1.P.j = chartSwapBar j → R2.P.i = chartSwapBar j → R2.P.j = j →
          R1.center = ![star (R2.P.angle ![q0.1, q0.2] 1), star (R2.P.angle ![q0.1, q0.2] 0)] →
          (![q0.1, q0.2] : H3ModQ) ∈ R2.window →
          h4GluedSliceWindowSlitMarkComparisonV1 R1 FMod_pbar →
          h4GluedSliceWindowSlitMarkComparisonV1 R2 FMod_p →
          let q_s2 : H3ModQ := R2.P.angle ![q0.1, q0.2]
          let q_mid : ℂ × ℂ := conjAngular (q_s2 0, q_s2 1)
          f1PhaseToContact (g5ConjPhasePt (opCompPhaseMap Obar_p J_rev_p (chartSwapBar j) j
            (f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2 q0) j) 1))) =
            atlasCoord O_pbar.phiY (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1
              (O_pbar.modPatch (chartSwapBar j)).2 q_mid) (chartSwapBar j) →
          Obar_p.Q 0 (Obar_p.modPatch (chartSwapBar j)).1 (Obar_p.modPatch (chartSwapBar j)).2 (q_s2 0, q_s2 1) =
            conjAtlasPt (O_pbar.Q 0 (O_pbar.modPatch (chartSwapBar j)).1
              (O_pbar.modPatch (chartSwapBar j)).2 q_mid) →
          (q_mid, (1 : ℂ)) ∈ h4ModTgtAtV1 Obar_pbar O_pbar J_rev_pbar 0 j (chartSwapBar j) →
          ∀ (V' : Set H3ModQ) (rZ' rTh' : ℝ) (U_s : Set F1PhasePt) (φ_st : F1PhasePt → F1PhasePt)
            (st : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec),
            IsOpen V' → 0 < rZ' → 0 < rTh' →
            IsOpen U_s → f1IsConic U_s → U_s ⊆ O_p.UOp j →
            AnalyticOnNhd ℂ φ_st (h3Tube V' rZ' rTh') → Set.MapsTo φ_st (h3Tube V' rZ' rTh') U_s →
            (∀ q ∈ h3Tube V' rZ' rTh', ∀ c : ℂ, c ≠ 0 → φ_st (q.1, c • q.2) = ((φ_st q).1, c • (φ_st q).2)) →
            (∀ q ∈ h3Tube V' rZ' rTh' ∩ h3Lambda0Set, ∃ t' : ℂ, t' ≠ 0 ∧
              φ_st q = f1ContactToPhase (atlasCoord O_p.phiY (O_p.Q 0 (O_p.modPatch j).1 (O_p.modPatch j).2
                (h3BaseQ q 0, h3BaseQ q 1)) j) t') →
            f1IsSheafLocalOpMap U_s (h3Tube V' rZ' rTh') st φ_st →
            (∀ V'' : Set H3ModQ, IsOpen V'' → V'' ⊆ V' →
              let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
              (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 → opModEqOn W'' m1 m2 →
                opModEqOn W'' (iso m1) (iso m2) ∧ opModEqOn W'' (isoInv m1) (isoInv m2)) ∧
              (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
                opModEqOn W'' (iso (opModAdd m1 m2)) (opModAdd (iso m1) (iso m2)) ∧
                opModEqOn W'' (isoInv (opModAdd m1 m2)) (opModAdd (isoInv m1) (isoInv m2))) ∧
              (∀ d (c : ℂ) v, opModIsAnalytic d W'' v →
                opModEqOn W'' (iso (opModSmul c v)) (opModSmul c (iso v)) ∧
                opModEqOn W'' (isoInv (opModSmul c v)) (opModSmul c (isoInv v))) ∧
              (∀ d v, opModIsAnalytic d W'' v → opModIsAnalytic d W'' (iso v) ∧ opModIsAnalytic d W'' (isoInv v)) ∧
              (∀ d v, opModIsAnalytic d W'' v →
                opModEqOn W'' (isoInv (iso v)) v ∧ opModEqOn W'' (iso (isoInv v)) v) ∧
              (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ),
                0 < rZ'' → rZ'' ≤ rZ' → 0 < rTh'' → rTh'' ≤ rTh' →
                IsOpen U'' → f1IsConic U'' → U'' ⊆ U_s → Set.MapsTo φ_st (h3Tube V'' rZ'' rTh'') U'' →
                ∀ (m d : ℤ) P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
                  opModEqOn W'' (iso (O_p.modAct 0 j P v)) (opStdModAct m d (st P) (iso v)))) →
            (![q0.1, q0.2] : H3ModQ) ∈ V' →
            ∀ (r_loc : ℝ), 0 < r_loc →
              let V_loc : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_loc
              let W_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_loc
              (∀ u ∈ V_loc,
                (![star (R2.P.angle u 1), star (R2.P.angle u 0)] : H3ModQ) ∈ R1.window →
                R1.P.angle ![star (R2.P.angle u 1), star (R2.P.angle u 0)] = ![star (u 1), star (u 0)]) →
              ∀ (U_loc : Set F1PhasePt), IsOpen U_loc → f1IsConic U_loc →
                U_loc ⊆ U_s ∩ Dsq_p j →
                OpModDomLiftsInto O_p 0 j U_loc W_loc →
                V_loc ⊆ V' →
                V_loc ⊆ {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ opPairedRealDmodSqV1 O_p O_pbar J_aff_p J_aff_pbar chartSwapBar j} →
                V_loc ⊆ R2.window →
                Set.MapsTo R2.P.angle V_loc {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ R1.window} →
                IsOpen (R2.P.angle '' V_loc) →
                opModIsAnalytic 0 W_loc
                  (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv opModGen0))))) →
                opModPrincipal 0 (iso (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j))
                  (FMod_p (chartSwapBar j) j (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv opModGen0))))))) q0 t0 =
                  opModPrincipal 0 opModGen0 q0 t0)

end ProjectiveTwistorEinsteinGerms.Cards

end
