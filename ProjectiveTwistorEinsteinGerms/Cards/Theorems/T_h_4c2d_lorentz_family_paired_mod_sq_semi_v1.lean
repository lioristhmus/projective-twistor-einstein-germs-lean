module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3a2a: Local Semilinearity of the Standardized Paired Roundtrip
(`T_h_4c2d_lorentz_family_paired_mod_sq_semi_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) establishing local semilinearity of the standardized
paired module roundtrip `T_loc` on a shrunken tube `h3Tube V_loc rZ_loc rTh_loc` for any paired
complex operator objects `(O_p, O_pbar)` with paired comparisons `(J_aff_p, J_aff_pbar)`,
`(chartSwap, chartSwapBar)`, `(comp_p, comp_pbar)`, and normalized unitary `ZOp_p`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3a2a: local semilinearity of the standardized paired module roundtrip `T_loc`. -/
def T_h_4c2d_lorentz_family_paired_mod_sq_semi_v1 : Prop :=
  (∀ {Lam : ℂ} {ι γ γBar : Type} [Fintype ι] [Fintype γ] [Fintype γBar]
      {O_p O_pbar : IndependentOperatorTuple ι}
      {J_aff_p J_aff_pbar : CalibratedAffineHom ι ι}
      {chartSwap chartSwapBar : ι → ι}
      {k_p k_pbar : ι → ι → F1ZSym → F1ZSym}
      {TOp_p TOp_pbar : ι → ι → ι → ι → F1ZSym}
      {ZOp_p : ι → F1ZSym}
      {FMod_p FMod_pbar : ι → ι → OpModSec → OpModSec}
      (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ => conjOpTuple O_pbar)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_pbar).modDom 0 i))
      (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O_p)
        (fun _ => (conjCalibratedAffineHom J_aff_pbar).base 0)
        (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O_p.modDom 0 i))
      (Cbar_pbar : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => conjOpTuple O_p)
        (fun _ => (0 : MPt)) (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple O_p).modDom 0 i))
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
      IsRootedOpPhysicalComparisonV1 Obar_p O_p 1 (fun _ => 1) id id
        ⟨J_rev_p, 1, k_p, TOp_p, FMod_p⟩ Cbar_p C_p →
      IsRootedOpPhysicalComparisonV1 Obar_pbar O_pbar 1 (fun _ => 1) id id
        ⟨J_rev_pbar, 1, k_pbar, TOp_pbar, FMod_pbar⟩ Cbar_pbar C_pbar →
      (∀ j : ι,
        g5IsNormalizedUnitary (Dsq_p j) (ZOp_p j) ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ O_p.UOp j →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq_p j → V_tgt ⊆ V_src →
          ∀ m P, f1ZIsAnalytic m V_src P →
            f1ZEqOn V_tgt
              (k_p (chartSwapBar j) j (f1ZConj (k_pbar j (chartSwapBar j) (f1ZConj P))))
              (g5Ad (ZOp_p j) m P)) →
      ∀ (j : ι) (q0 : ℂ × ℂ) (V' : Set H3ModQ) (rZ' rTh' : ℝ)
        (U_s : Set F1PhasePt) (φ_st φInv_st : F1PhasePt → F1PhasePt)
        (st stInv : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec),
        U_s ⊆ O_p.UOp j →
        f1IsSheafLocalOpMap U_s (h3Tube V' rZ' rTh') st φ_st →
        f1IsSheafLocalOpMap (h3Tube V' rZ' rTh') U_s stInv φInv_st →
        (∀ W, IsOpen W → f1IsConic W → W ⊆ h3Tube V' rZ' rTh' →
          ∀ m P, f1ZIsAnalytic m W P → f1ZEqOn W (st (stInv P)) P) →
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
        ∀ (r_loc rZ_loc rTh_loc : ℝ), 0 < rZ_loc → 0 < rTh_loc → rZ_loc ≤ rZ' → rTh_loc ≤ rTh' →
          let V_loc : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_loc
          let W_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_loc
          V_loc ⊆ V' →
          ∀ (U_loc : Set F1PhasePt), IsOpen U_loc → f1IsConic U_loc →
            U_loc ⊆ U_s ∩ Dsq_p j →
            Set.MapsTo φ_st (h3Tube V_loc rZ_loc rTh_loc) U_loc →
            Set.MapsTo φInv_st U_loc (h3Tube V_loc rZ_loc rTh_loc) →
            OpModDomLiftsInto O_p 0 j U_loc W_loc →
            ∀ (V_s2 : Set H3ModQ), IsOpen V_s2 →
              OpCompModPair Obar_pbar O_pbar J_rev_pbar j (chartSwapBar j)
                (opConjModDom W_loc) (opConjModDom (h1SymbolCone V_s2)) →
              OpCompModPair Obar_p O_p J_rev_p (chartSwapBar j) j
                (h1SymbolCone V_s2) W_loc →
              h4IsOpModSemiOn (h3Tube V_loc rZ_loc rTh_loc) W_loc W_loc
                h4GermStdModAct h4GermStdModAct id
                (fun w => iso (O_p.modAct 0 j (f1ZAdjoint 0 (ZOp_p j))
                  (FMod_p (chartSwapBar j) j
                    (opModSecConj (FMod_pbar j (chartSwapBar j) (opModSecConj (isoInv w))))))))

end ProjectiveTwistorEinsteinGerms.Cards

end
