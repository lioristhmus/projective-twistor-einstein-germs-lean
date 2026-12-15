module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_contact_readout_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

private theorem angle_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private theorem tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q
    simp [h3Tube]
    tauto
  rw [hEq]
  exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) :
    h1SymbolAxis q ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  refine ⟨⟨one_ne_zero, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [angle_eta] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / 1‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / 1‖ < rθ
    simpa using hrθ

private theorem coord_phase_inverse {t : ℂ} (ht : t ≠ 0) (y : P9Pt) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext j
  fin_cases j <;> simp [f1PhaseToContact, f1ContactToPhase, ht, mul_div_cancel_left₀]

private theorem project_analytic (z : F1PhasePt) (hz : z.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact z := by
  have hy (j : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.1 j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) j).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z
  have hp (j : Fin 3) : AnalyticAt ℂ (fun p : F1PhasePt => p.2 j) z :=
    ((ContinuousLinearMap.proj (R := ℂ) j).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hz
  · exact (hp 2).div (hp 0) hz
  · exact hy 2

private theorem pure_analytic {U : Set F1PhasePt} (m : ℤ) (f : F1PhasePt → ℂ)
    (ho : IsOpen U) (hc : f1IsConic U) (ha : AnalyticOnNhd ℂ f U) (hh : f1IsHomog m U f) :
    f1ZIsAnalytic m U (f1OfDrop m (f1DropQ0 f)) := by
  have hDrop : f1ToDrop m (f1OfDrop m (f1DropQ0 f)) = f1DropQ0 f := by
    funext r y p
    have hle : m - (r : ℤ) ≤ m := by omega
    simp [f1ToDrop, f1OfDrop, hle]
  refine ⟨fun d hd q _ => by simp [f1OfDrop, not_le.mpr hd], ?_⟩
  rw [hDrop]
  refine ⟨ho, hc, fun r => ?_, fun K hK hKU => ?_⟩
  · cases r with
    | zero =>
      have h0 : f1Piece (f1DropQ0 f) 0 = f := by
        funext z
        simp [f1Piece, f1DropQ0]
      rw [h0]
      simpa using And.intro ha hh
    | succ r =>
      have hzero : f1Piece (f1DropQ0 f) (r + 1) = fun _ => (0 : ℂ) := by
        funext z
        simp [f1Piece, f1DropQ0]
      rw [hzero]
      exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (ha.mono hKU).continuousOn
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r z hz => ?_⟩
    cases r with
    | zero => simpa [f1DropQ0] using (hM z hz).trans (le_max_left M 0)
    | succ r =>
      simp only [f1DropQ0, Nat.succ_ne_zero, ↓reduceIte, norm_zero]
      positivity

private theorem pure_principal (m : ℤ) (f : F1PhasePt → ℂ) (z : F1PhasePt) :
    f1Principal m (f1OfDrop m (f1DropQ0 f)) z = f z := by
  simp [f1Principal, f1OfDrop, f1DropQ0]

private theorem pure_contact {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) (hs : U ⊆ f1ConicSector) (j : Fin 5) :
    f1ZIsAnalytic 0 U (f1OfDrop 0 (f1DropQ0 fun z => f1PhaseToContact z j)) := by
  apply pure_analytic 0 _ ho hc
  · intro z hz
    exact analyticAt_pi_iff.mp (project_analytic z (hs hz)) j
  · intro z _ c hcn
    fin_cases j <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hcn]

private theorem pure_y {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) (j : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY j) := by
  apply pure_analytic 0 _ ho hc
  · intro z _
    exact ((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z
  · intro z _ c _
    simp

private theorem pure_p {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) (j : Fin 3) :
    f1ZIsAnalytic 1 U (f1ZCoordP j) := by
  apply pure_analytic 1 _ ho hc
  · intro z _
    exact ((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt z
  · intro z _ c _
    simp [Pi.smul_apply, smul_eq_mul]

private theorem model_principal (P : F1ZSym) (v : OpModSec) (q : H3ModQ) (t : ℂ) :
    opModPrincipal 0 (opStdModAct 0 0 P v) (q 0,q 1) t =
      f1Principal 0 P (h1SymbolAxis q) * opModPrincipal 0 v (q 0,q 1) t := by
  simp only [opModPrincipal, opStdModAct, opModOfH3Form, add_zero, le_refl, ↓reduceIte,
    sub_self, Int.toNat_zero, h3Act, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, h3SymTaylorCoeff, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero_apply, f1ZPiece,
    Nat.cast_zero, zpow_zero, h3ModIterQ, h3ModPiece, opModToH3Form,
    f1Principal, h1SymbolAxis]

private theorem axis_analytic (q : H3ModQ) : AnalyticAt ℂ h1SymbolAxis q := by
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr
    intro j
    fin_cases j
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt q
    · exact (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt q
  · exact analyticAt_const

theorem S_h_1_relative_sky_contact_readout_v1_projective_v1_v1 : T_h_1_relative_sky_contact_readout_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites A
  dsimp only
  constructor
  · intro s hs l m q
    obtain ⟨i,v,ha,hv⟩ := A.whole_sky s hs l m q
    obtain ⟨c, hi, hc⟩ := A.rootCore_covers i (s,v) hv
    exact ⟨c,v,hc,hi.symm ▸ ha⟩
  intro c
  let B := H1PassivePointV1 k
  let X := A.rootAtlas.X c
  let W := A.rootAtlas.V c
  let i := A.rootAtlas.index c
  let old := fun p : B × H3ModQ =>
    let o := O p.1.1.1 p.1.1.2
    atlasCoord o.phiY (o.Q p.1.2 (o.modPatch i).1 (o.modPatch i).2 (p.2 0,p.2 1)) i
  let den := fun p : B × H3ModQ =>
    opModPrincipal 0 (A.rootAtlas.standard c p.1 (A.localGenerator c p.1)) (p.2 0,p.2 1) 1
  let num := fun j (p : B × H3ModQ) =>
    opModPrincipal 0 (A.rootAtlas.standard c p.1
      ((O p.1.1.1 p.1.1.2).modAct p.1.2 i
        (f1OfDrop 0 (f1DropQ0 fun z => f1PhaseToContact z j)) (A.localGenerator c p.1)))
      (p.2 0,p.2 1) 1
  have hOpen : IsOpen (X ×ˢ W) := (A.rootAtlas.open_base c).prod (A.rootAtlas.open_angle c)
  have hObj (s : B) (hs : s ∈ X) :
      IsIndependentOperatorObjectV2 (L s.1.1 s.1.2) (O s.1.1 s.1.2) :=
    A.fibre s.1 (A.pointParent_subset (A.rootParent_inside c hs)).1
  have hBase (q : H3ModQ) (hq : q ∈ W) :
      ((q 0,q 1),(1 : ℂ)) ∈ h1SymbolCone W :=
    ⟨by simpa only [angle_eta] using hq, one_ne_zero⟩
  have hden : AnalyticOnNhd ℂ den (X ×ˢ W) := by
    intro p hp
    have han := (A.localGenerator_joint c).2.1 0 (p.1,(p.2,1)) ⟨hp.1,hp.2,one_ne_zero⟩
    have hin : AnalyticAt ℂ (fun z : B × H3ModQ => (z.1,(z.2,(1 : ℂ)))) p :=
      analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
    simpa [den, opModPrincipal, opModToH3Form, Function.comp_def] using han.comp_of_eq hin rfl
  have hNz (p : B × H3ModQ) (hp : p ∈ X ×ˢ W) : den p ≠ 0 :=
    A.localGenerator_nonzero c p.1 hp.1 p.2 hp.2
  have hAction (p : B × H3ModQ) (hp : p ∈ X ×ˢ W) (j : Fin 5) :
      num j p = old p j * den p := by
    let o := O p.1.1.1 p.1.1.2
    obtain ⟨q₀,rZ,rθ,phase,straight,inv,hCh⟩ := A.atlas_standard c p.1 hp.1
    obtain ⟨hv,_,_,hz,hθ,hdom,_,hmaps,_,_,haxis,hop,hlaws⟩ := hCh
    have hUo := ((hObj p.1 hp.1).1.1 i).1
    have hUc := ((hObj p.1 hp.1).1.1 i).2
    have hUs : o.UOp i ⊆ f1ConicSector := (hObj p.1 hp.1).2.2.2.2.1 i |>.1
    have hTube := axis_mem hp.2 hz hθ
    obtain ⟨t, ht, hAt⟩ := haxis _ hTube
    have hPhase : f1PhaseToContact (phase (h1SymbolAxis p.2)) = old p := by
      rw [hAt]
      simpa [old, h1SymbolAxis, h3BaseQ] using
        coord_phase_inverse ht (old p)
    have hLoc := hop (o.UOp i) (h3Tube W rZ rθ) hUo hUc Subset.rfl
      (tube_open hv rZ rθ) (tube_conic W rZ rθ) Subset.rfl hmaps
    let P := f1OfDrop 0 (f1DropQ0 fun z => f1PhaseToContact z j)
    have hP : f1ZIsAnalytic 0 (o.UOp i) P := pure_contact hUo hUc hUs j
    have hPrincipal := (hLoc.2.2.2.2.1 0 P hP).2 _ hTube.1
    have hDomEq : {z ∈ o.modDom p.1.2 i | (![z.1.1,z.1.2] : H3ModQ) ∈ W}
        = h1SymbolCone W := by
      ext z
      constructor
      · rintro ⟨hz', hw⟩
        exact ⟨hw, (((A.locally_standard p.1 (A.rootParent_inside c hp.1)).1 i).2 z hz').1⟩
      · intro hz'
        exact ⟨hdom _ hz'.1 _ hz'.2, hz'.1⟩
    have action := (hlaws W hv Subset.rfl).2.2.2.2.2
      (o.UOp i) rZ rθ hz le_rfl hθ le_rfl hUo hUc Subset.rfl hmaps
    rw [hDomEq] at action
    have he := action 0 0 P (A.localGenerator c p.1) hP
      (A.localGenerator_actual c p.1 hp.1) 0 ((p.2 0,p.2 1),1) (hBase p.2 hp.2)
    change num j p = opModPrincipal 0
      (opStdModAct 0 0 (straight P) (A.rootAtlas.standard c p.1 (A.localGenerator c p.1)))
      (p.2 0,p.2 1) 1 at he
    rw [he, model_principal, hPrincipal]
    dsimp only [P]
    rw [pure_principal, hPhase]
  change (_ ∧ (AnalyticOnNhd ℂ den (X ×ˢ W) ∧
      ∀ p ∈ X ×ˢ W, den p ≠ 0 ∧ ∀ j, num j p / den p = old p j) ∧ _)
  refine ⟨?_, ⟨hden, ?_⟩, ?_⟩
  · intro S J classify angle eval hClass hAngle hEval hm hEq
    have hMapAn : AnalyticOnNhd ℂ (fun p : B × H3ModQ => (classify p.1, angle p)) (X ×ˢ W) :=
      fun p hp =>
        ((hClass p.1 hp.1).comp ((ContinuousLinearMap.fst ℂ B H3ModQ).analyticAt p)).prod
          (hAngle p hp)
    exact AnalyticOnNhd.congr hOpen (hEval.comp hMapAn hm) hEq
  · intro p hp
    exact ⟨hNz p hp, fun j => by rw [hAction p hp j, mul_div_cancel_right₀ _ (hNz p hp)]⟩
  · intro T straight hAxis hCoord hChoose
    let phaseRead : B × H3ModQ → F1PhasePt := fun p =>
      (fun j => f1Principal 0 (straight p.1 (f1ZCoordY j)) (h1SymbolAxis p.2),
       fun j => f1Principal 1 (straight p.1 (f1ZCoordP j)) (h1SymbolAxis p.2))
    have hRead : AnalyticOnNhd ℂ phaseRead (X ×ˢ W) := by
      intro p hp
      have hin : AnalyticAt ℂ (fun t : B × H3ModQ => (t.1,h1SymbolAxis t.2)) p :=
        analyticAt_fst.prod ((axis_analytic p.2).comp analyticAt_snd)
      apply AnalyticAt.prod
      · apply analyticAt_pi_iff.mpr
        intro j
        have han := (((hCoord.1 j).1).2.2.2.2 0).1 (p.1, h1SymbolAxis p.2) ⟨hp.1, hAxis p.2 hp.2⟩
        simpa [phaseRead, f1Principal, Function.comp_def] using han.comp_of_eq hin rfl
      · apply analyticAt_pi_iff.mpr
        intro j
        have han := (((hCoord.2 j).1).2.2.2.2 0).1 (p.1, h1SymbolAxis p.2) ⟨hp.1, hAxis p.2 hp.2⟩
        simpa [phaseRead, f1Principal, Function.comp_def] using han.comp_of_eq hin rfl
    have hproj (p : B × H3ModQ) (hp : p ∈ X ×ˢ W) :
        (phaseRead p).2 0 ≠ 0 ∧ f1PhaseToContact (phaseRead p) = old p := by
      let o := O p.1.1.1 p.1.1.2
      obtain ⟨q₀,rZ,rθ,phase,inv,hCh,_⟩ := hChoose p.1 hp.1
      obtain ⟨hv,_,_,hz,hθ,_,_,hmaps,_,_,haxis,hop,_⟩ := hCh
      have hUo := ((hObj p.1 hp.1).1.1 i).1
      have hUc := ((hObj p.1 hp.1).1.1 i).2
      have hTube := axis_mem hp.2 hz hθ
      obtain ⟨t,ht,hAt⟩ := haxis _ hTube
      have hLoc := hop (o.UOp i) (h3Tube W rZ rθ) hUo hUc Subset.rfl
        (tube_open hv rZ rθ) (tube_conic W rZ rθ) Subset.rfl hmaps
      have hReadEq : phaseRead p = phase (h1SymbolAxis p.2) := by
        apply Prod.ext
        · funext j
          exact ((hLoc.2.2.2.2.1 0 (f1ZCoordY j) (pure_y hUo hUc j)).2 _ hTube.1).trans
            (pure_principal 0 _ _)
        · funext j
          exact ((hLoc.2.2.2.2.1 1 (f1ZCoordP j) (pure_p hUo hUc j)).2 _ hTube.1).trans
            (pure_principal 1 _ _)
      rw [hReadEq,hAt]
      refine ⟨ht, ?_⟩
      simpa [old, h1SymbolAxis, h3BaseQ] using coord_phase_inverse ht (old p)
    have hOld : AnalyticOnNhd ℂ old (X ×ˢ W) :=
      AnalyticOnNhd.congr hOpen (fun p hp => (project_analytic _ (hproj p hp).1).comp (hRead p hp))
        (fun p hp => (hproj p hp).2)
    refine ⟨hOld, fun j => ?_⟩
    exact AnalyticOnNhd.congr hOpen
      (fun p hp => (analyticAt_pi_iff.mp (hOld p hp) j).mul (hden p hp))
      (fun p hp => (hAction p hp j).symm)

end ProjectiveTwistorEinsteinGerms.Cards

end
