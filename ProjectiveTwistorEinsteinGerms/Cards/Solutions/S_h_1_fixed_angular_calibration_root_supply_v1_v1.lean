module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_fixed_angular_calibration_root_supply_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_germ_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_invert_chosen_straight_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem radial_mem {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : OpModDomLiftsInto O x i U W) {q : ℂ × ℂ} {t s : ℂ}
    (hp : (q,t) ∈ W) (hs : s ≠ 0) : (q,s) ∈ W := by
  obtain ⟨ht, hscale⟩ := hW.2.2.2.2.1 (q,t) hp
  simpa only [div_mul_cancel₀ s ht] using hscale (s / t) (div_ne_zero hs ht)

private theorem radial_principal {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (y : P9Pt) {t s : ℂ} (ht : t ≠ 0) (hs : s ≠ 0)
    (h : f1ContactToPhase y t ∈ U) :
    f1Principal 0 P (f1ContactToPhase y s) = f1Principal 0 P (f1ContactToPhase y t) := by
  have hhom : f1IsHomog 0 U (f1Principal 0 P) := (hP.2.2.2.1 0).2
  have hscale :
      ((f1ContactToPhase y t).1, (s / t) • (f1ContactToPhase y t).2) = f1ContactToPhase y s := by
    have hst : (s / t) * t = s := div_mul_cancel₀ s ht
    refine Prod.ext ?_ ?_
    · rfl
    · funext k
      fin_cases k
      · exact hst
      · change (s / t) * (t * y 2) = s * y 2
        rw [← mul_assoc, hst]
      · change (s / t) * (t * y 3) = s * y 3
        rw [← mul_assoc, hst]
  rw [← hscale]
  simpa only [zpow_zero, one_mul] using hhom _ h (s / t) (div_ne_zero hs ht)

private theorem fibre_rel_radial {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : OpModDomLiftsInto O x i U W) {q : ℂ × ℂ} {t s : ℂ}
    (hp : (q,t) ∈ W) (hs : s ≠ 0) {a b : H1SymbolSection W}
    (h : H1SymbolFiberRel O x i U W (q,t) a b) :
    H1SymbolFiberRel O x i U W (q,s) a b := by
  cases h with
  | agree h => exact .agree h
  | lower v hv ha => exact .lower v hv ha
  | balance P hP v w ha hb =>
    have hU : h1SymbolSkyLift O x i (q,t) ∈ U := (hW.2.2.2.2.2.2 (q,t) hp).2
    have ht := (hW.2.2.2.2.1 (q,t) hp).1
    have huv : f1Principal 0 P (h1SymbolSkyLift O x i (q,s)) =
        f1Principal 0 P (h1SymbolSkyLift O x i (q,t)) :=
      radial_principal hP _ ht hs hU
    exact .balance P hP v w ha (by rwa [huv])

private def fibre_map {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : OpModDomLiftsInto O x i U W) {q : ℂ × ℂ} {t s : ℂ}
    (hp : (q,t) ∈ W) (hs : s ≠ 0) :
    H1SymbolFiber O x i U W (q,t) → H1SymbolFiber O x i U W (q,s) :=
  Quot.lift (fun a => Quot.mk _ a) (fun _ _ h => Quot.sound (fibre_rel_radial hW hp hs h))

private def fibre_equiv {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : OpModDomLiftsInto O x i U W) {q : ℂ × ℂ} {t s : ℂ}
    (hp : (q,t) ∈ W) (hs : s ≠ 0) :
    H1SymbolFiber O x i U W (q,t) ≃ H1SymbolFiber O x i U W (q,s) where
  toFun := fibre_map hW hp hs
  invFun := fibre_map hW (radial_mem hW hp hs) (hW.2.2.2.2.1 (q,t) hp).1
  left_inv a := Quot.inductionOn a (fun _ => rfl)
  right_inv a := Quot.inductionOn a (fun _ => rfl)

private def germ_rep_scale {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q : ℂ × ℂ} {t s : ℂ}
    (hs : s ≠ 0) (a : H1RootGermRepV1 O x i (q,t)) :
    H1RootGermRepV1 O x i (q,s) :=
  ⟨a.U,a.W,a.lift,radial_mem a.lift a.at_point hs,a.rep⟩

private theorem germ_rel_scale {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q : ℂ × ℂ} {t s : ℂ}
    (hs : s ≠ 0) {a b : H1RootGermRepV1 O x i (q,t)}
    (h : H1RootGermRelV1 a b) :
    H1RootGermRelV1 (germ_rep_scale hs a) (germ_rep_scale hs b) := by
  obtain ⟨U,W,hW,hp,hUa,hUb,hWa,hWb,v,w,hv,hw,he⟩ := h
  exact ⟨U,W,hW,radial_mem hW hp hs,hUa,hUb,hWa,hWb,v,w,hv,hw,
    congrArg (fibre_map hW hp hs) he⟩

private def germ_map {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q : ℂ × ℂ} {t s : ℂ} (hs : s ≠ 0) :
    H1RootGermV1 O x i (q,t) → H1RootGermV1 O x i (q,s) :=
  Quot.lift (fun a => Quot.mk _ (germ_rep_scale hs a))
    (fun _ _ h => Quot.sound (germ_rel_scale hs h))

private theorem germ_rep_scale_back {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q : ℂ × ℂ} {s t : ℂ} (ht : t ≠ 0) (hs : s ≠ 0)
    (a : H1RootGermRepV1 O x i (q,t)) :
    germ_rep_scale ht (germ_rep_scale hs a) = a := by cases a; rfl

private def germ_equiv {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} (q : ℂ × ℂ) (t s : ℂ) (ht : t ≠ 0) (hs : s ≠ 0) :
    H1RootGermV1 O x i (q,t) ≃ H1RootGermV1 O x i (q,s) where
  toFun := germ_map hs
  invFun := germ_map ht
  left_inv a := Quot.inductionOn a (fun v => congrArg (Quot.mk _) (germ_rep_scale_back ht hs v))
  right_inv a := Quot.inductionOn a (fun v => congrArg (Quot.mk _) (germ_rep_scale_back hs ht v))

private structure FixedWindow {ι : Type} (Q : IndependentOperatorTuple ι)
    (i : ι) (q : ℂ × ℂ) where
  V : Set H3ModQ
  rZ : ℝ
  rTheta : ℝ
  phase : F1PhasePt → F1PhasePt
  straight : F1ZSym → F1ZSym
  iso : OpModSec → OpModSec
  inv : OpModSec → OpModSec
  chosen : H1ChosenStraighteningV1 Q 0 i q V rZ rTheta phase straight iso inv
  phaseInverse : H1ChosenStraighteningPhaseInverseV1 V rZ rTheta phase
  operatorInverse : H1ChosenStraighteningOperatorInverseV1 phaseInverse straight
  lift : OpModDomLiftsInto Q 0 i phaseInverse.U (h1SymbolCone V)

private theorem angle_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private def mul_line (a : ℂ) (ha : a ≠ 0) : ℂ ≃ₗ[ℂ] ℂ where
  toFun := (a * ·)
  invFun := (a⁻¹ * ·)
  left_inv z := by
    change a⁻¹ * (a * z) = z
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  right_inv z := by
    change a * (a⁻¹ * z) = z
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  map_add' x y := mul_add a x y
  map_smul' c x := by change a * (c * x) = c * (a * x); ring

private theorem cone_mem_dom {ι : Type} {Q : IndependentOperatorTuple ι}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 Q 0)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ Q.modDom 0 i) :
    h1SymbolCone V = {p ∈ Q.modDom 0 i | (![p.1.1,p.1.2] : H3ModQ) ∈ V} := by
  ext p
  exact ⟨fun hp => ⟨hDom _ hp.1 p.2 hp.2, hp.1⟩,
    fun hp => ⟨hp.2, ((hStd.1 i).2 p hp.1).1⟩⟩

private theorem h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private theorem h4c2_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by
      change IsOpen ((fun p : H3ModPt => ((p.1 0,p.1 1),p.2)) ⁻¹' W)
      exact hWo.preimage (((continuous_apply 0).comp continuous_fst).prodMk
        ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd),
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ?_, fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun r qt _ => ?_⟩⟩
  · refine ⟨?_, fun qt _ c hc => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hEq]; exact fun _ _ => analyticAt_const
      · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
        rw [hEq]; exact fun _ _ => analyticAt_const
    · by_cases hr : r = 0
      · subst hr; simp [h3ModPiece, opModToH3Form, opModGen0]
      · simp [h3ModPiece, opModToH3Form, opModGen0, hr]
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero, one_mul, one_pow]
      positivity

private def fixed_frame {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    (A : H1FixedAngularSymbolCalibrationV1 Λ Q) (i : ι) {V : Set H3ModQ}
    (hV : IsOpen V) (ell : H3ModQ → ℂ) (he : AnalyticOnNhd ℂ ell V)
    (hn : ∀ q ∈ V, ell q ≠ 0)
    (hsquare : ∀ q ∈ V, A.squareCoord i q ≠ 0 ∧ AnalyticAt ℂ (A.squareCoord i) q) :
    H1RelativeProjectiveFrameV1 (univ : Set MPt) V := by
  let line := fun w : MPt × H3ModQ =>
    if h : ell w.2 ≠ 0 then mul_line (ell w.2) h else LinearEquiv.refl ℂ ℂ
  have hline (w : MPt × H3ModQ) (hw : w.2 ∈ V) : line w 1 = ell w.2 := by
    rw [show line w = mul_line (ell w.2) (hn w.2 hw) by simp [line, hn w.2 hw]]
    exact mul_one _
  refine { line := line
           line_analytic := ?_
           relativeSquare := fun w => A.squareCoord i w.2
           relativeSquare_analytic := ?_
           relativeSquare_ne := fun w hw => (hsquare w.2 hw.2).1
           baseFrame := fun _ => A.baseFrame i
           baseFrame_analytic := fun _ _ => analyticAt_const
           baseFrame_ne := fun _ _ => A.baseFrame_ne i }
  · intro w hw
    have hNear : ∀ᶠ v : MPt × H3ModQ in 𝓝 w, v.2 ∈ V :=
      continuous_snd.continuousAt.tendsto.eventually (hV.mem_nhds hw.2)
    exact ((he w.2 hw.2).comp ((ContinuousLinearMap.snd ℂ MPt H3ModQ).analyticAt w)).congr
      (hNear.mono fun v hv => (hline v hv).symm)
  · intro w hw
    exact ((hsquare w.2 hw.2).2).comp ((ContinuousLinearMap.snd ℂ MPt H3ModQ).analyticAt w)

private theorem fixed_frame_reads {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    (A : H1FixedAngularSymbolCalibrationV1 Λ Q) (i : ι) {V : Set H3ModQ}
    (hV : IsOpen V) (ell : H3ModQ → ℂ) (he : AnalyticOnNhd ℂ ell V)
    (hn : ∀ q ∈ V, ell q ≠ 0)
    (hsquare : ∀ q ∈ V, A.squareCoord i q ≠ 0 ∧ AnalyticAt ℂ (A.squareCoord i) q)
    (s : MPt) {a : H3ModQ} (ha : a ∈ V) (v : ℂ) :
    (fixed_frame A i hV ell he hn hsquare).line (s,a) v = ell a * v := by
  change (if h : ell a ≠ 0 then mul_line (ell a) h else LinearEquiv.refl ℂ ℂ) v = _
  rw [dite_eq_left (hn a ha)]
  rfl

theorem S_h_1_fixed_angular_calibration_root_supply_v1_v1
    (hModel : T_h_1_chosen_straightening_germ_model_v1)
    (hInvert : T_h_4c2b_invert_chosen_straight_v1) :
    T_h_1_fixed_angular_calibration_root_supply_v1 := by
  classical
  intro ι Λ Q A
  let anchor (i : ι) (p : (ℂ × ℂ) × ℂ) (ht : p.2 ≠ 0) :
      H1RootGermV1 Q 0 i p ≃ H1RootGermV1 Q 0 i (p.1,1) :=
    germ_equiv p.1 p.2 1 ht one_ne_zero
  have hAnchor i p ht (v : H1RootGermRepV1 Q 0 i p) :
      ∃ h : (p.1,(1 : ℂ)) ∈ v.W,
        anchor i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U,v.W,v.lift,h,v.rep⟩ := by
    rcases p with ⟨q,t⟩
    exact ⟨radial_mem v.lift v.at_point one_ne_zero,rfl⟩
  refine ⟨anchor,hAnchor,?_⟩
  obtain ⟨_,_,_,_,hPhase,_,_,_,_,_,_,_,_,hOldLoc,_⟩ := A.original
  obtain ⟨D,hDn,_,hStdAt,_,hRoot,_,_,_,_,_,_,_,_,_,_,hFlat⟩ := hOldLoc
  have hD : (0 : MPt) ∈ D := mem_of_mem_nhds hDn
  have hStd := hStdAt 0 hD
  obtain ⟨flat,hFlatIso,_,hFlatAt⟩ := hFlat
  let α := Σ i : ι, {q : ℂ × ℂ // (q,(1 : ℂ)) ∈ Q.modDom 0 i}
  have hWin (c : α) : Nonempty (FixedWindow Q c.1 c.2.val) := by
    obtain ⟨V,rZ,rTh,phase,straight,iso,inv,hSt⟩ :=
      hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.1 (c.2.val,1) c.2.property
    obtain ⟨V',rZ',rTh',U,phaseInv,straightInv,hV,hleZ,hleTh,hVo,hConn,hq',hrZ,hrTh,_,hUo,hUc,_,hLift,
      _,hPhaseInv,hMap,hMapInv,hLeft,hRight,_,hInvScale,_,_,hOp,hOpInv,hOpLeft,hOpRight,_⟩ :=
      hInvert (fun i => (hPhase i).1) hStd c.1 c.2.val V rZ rTh phase straight iso inv hSt
    let S : H1ChosenStraighteningPhaseInverseV1 V' rZ' rTh' phase :=
      ⟨U,phaseInv,hUo,hUc,hPhaseInv,hMap,hMapInv,hLeft,hRight,hInvScale⟩
    let R : H1ChosenStraighteningOperatorInverseV1 S straight :=
      ⟨straightInv,hOp,hOpInv,hOpLeft,hOpRight⟩
    obtain ⟨_,_,_,_,_,hDom,hAnalytic,hMaps,hScale,hLiouville,hAxis,hMapOp,hMod⟩ := hSt
    have hTube : h3Tube V' rZ' rTh' ⊆ h3Tube V rZ rTh :=
      fun _ hp => ⟨hp.1,hV hp.2.1,hp.2.2.1.trans_le hleZ,
        hp.2.2.2.1.trans_le hleTh,hp.2.2.2.2.trans_le hleTh⟩
    have hChosen : H1ChosenStraighteningV1 Q 0 c.1 c.2.val V' rZ' rTh' phase straight iso inv := by
      refine ⟨hVo,hConn,hq',hrZ,hrTh,(fun w hw => hDom w (hV hw)),hAnalytic.mono hTube,
        hMaps.mono_left hTube,(fun w hw => hScale w (hTube hw)),(fun w hw => hLiouville w (hTube hw)),
        (fun w hw => hAxis w ⟨hTube hw.1,hw.2⟩),?_,?_⟩
      · intro W₁ W₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇
        exact hMapOp W₁ W₂ h₁ h₂ h₃ h₄ h₅ (h₆.trans hTube) h₇
      · intro W hWo hW
        obtain ⟨hEq,hAdd,hSm,hAn,hInverse,hAction⟩ := hMod W hWo (hW.trans hV)
        refine ⟨hEq,hAdd,hSm,hAn,hInverse,?_⟩
        intro N aZ aTh haZ haZ' haTh haTh' hNo hNc hN hMaps
        exact hAction N aZ aTh haZ (haZ'.trans hleZ) haTh (haTh'.trans hleTh) hNo hNc hN hMaps
    exact ⟨⟨V',rZ',rTh',phase,straight,iso,inv,hChosen,S,R,hLift⟩⟩
  let C : (c : α) → FixedWindow Q c.1 c.2.val := fun c => Classical.choice (hWin c)
  let V (c : α) := (C c).V
  let W (c : α) := h1SymbolCone (V c)
  have hDom (c : α) := (C c).chosen.2.2.2.2.2.1
  have hC (c : α) := (C c).chosen.1
  have hStdMaps (c : α) := (C c).chosen.2.2.2.2.2.2.2.2.2.2.2.2 (V c) (hC c) (fun _ h => h)
  have hStdMaps' (c : α) := by
    have h := hStdMaps c
    rw [← cone_mem_dom hStd (hDom c)] at h
    exact h
  have hGen (c : α) := h4c2_opModGen0_analytic (C c).lift.2.2.2.1 (C c).lift.2.2.2.2.1
  let e (c : α) : H1SymbolSection (W c) :=
    ⟨(C c).inv opModGen0, ((hStdMaps' c).2.2.2.1 0 opModGen0 (hGen c)).2⟩
  have hModelAt (c : α) := hModel c.2.val (V c) (C c).rZ (C c).rTheta (C c).phase
    (C c).straight (C c).iso (C c).inv hStd (C c).chosen (C c).phaseInverse
    (C c).operatorInverse (C c).lift
  let model (c : α) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W c) :=
    (hModelAt c p hp).choose
  have hModelEval (c : α) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W c)
      (v : H1RootGermRepV1 Q 0 c.1 p) :
      model c p hp (Quot.mk _ v) = opModPrincipal 0 ((C c).iso v.rep.val) p.1 p.2 :=
    (hModelAt c p hp).choose_spec v
  have hScaledGen (c : α) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W c) (m : ℂ) :
      opModPrincipal 0 ((C c).iso (opModSmul m (e c).val)) p.1 p.2 = m := by
    have hP := (hStdMaps' c).2.2.1 0 m (e c).val (e c).property
    have hE := ((hStdMaps' c).2.2.2.2.1 0 opModGen0 (hGen c)).2
    change (C c).iso (opModSmul m (e c).val) 0 p.1 p.2 = m
    rw [hP.1 0 p hp]
    change m * (C c).iso ((C c).inv opModGen0) 0 p.1 p.2 = m
    rw [hE 0 p hp]
    simp [opModGen0]
  have hHol (c : α) := A.read_holomorphic c.1 (C c).phaseInverse.U (V c) (C c).lift (e c)
  let ell (c : α) : H3ModQ → ℂ := (hHol c).choose
  have hEll (c : α) : AnalyticOnNhd ℂ (ell c) (V c) := (hHol c).choose_spec.1
  have hEllEq (c : α) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W c) :
      ell c (h1ProjectiveAngleV1 p) =
        A.read c.1 p.1 (h1FixedAnchorGermV1 (C c).lift p.1 hp.1 (e c)) :=
    (hHol c).choose_spec.2 (h1ProjectiveAngleV1 p) (by simpa [h1ProjectiveAngleV1] using hp.1)
  have hEllNe (c : α) (w : H3ModQ) (hw : w ∈ V c) : ell c w ≠ 0 := by
    let q : ℂ × ℂ := (w 0,w 1)
    have hq : (![q.1,q.2] : H3ModQ) ∈ V c := by simpa [q,angle_eta] using hw
    have hp : (q,(1 : ℂ)) ∈ W c := ⟨hq,one_ne_zero⟩
    let a : H1RootGermRepV1 Q 0 c.1 (q,1) :=
      ⟨(C c).phaseInverse.U,W c,(C c).lift,hp,e c⟩
    let b (m : ℂ) : H1RootGermRepV1 Q 0 c.1 (q,1) :=
      ⟨a.U,a.W,a.lift,a.at_point,⟨opModSmul m a.rep.val,h4c2_opModIsAnalytic_smul m a.rep.property⟩⟩
    have hEq (m : ℂ) := A.read_smul c.1 q a m (b m).rep.property
    have hEval (m : ℂ) : model c (q,1) hp (Quot.mk _ (b m)) = m :=
      (hModelEval c (q,1) hp (b m)).trans (hScaledGen c (q,1) hp m)
    have hRead : ell c w = A.read c.1 q (Quot.mk _ a) := (hHol c).choose_spec.2 w hq
    intro hz
    have hBoth : A.read c.1 q (Quot.mk _ (b 0)) = A.read c.1 q (Quot.mk _ (b 1)) := by
      rw [hEq 0,hEq 1,← hRead,hz,zero_mul,mul_zero]
    have hSame := (A.read_bijective c.1 q ((C c).lift.2.2.2.2.2.1 hp)).1 hBoth
    exact zero_ne_one ((hEval 0).symm.trans ((congrArg (model c (q,1) hp) hSame).trans (hEval 1)))
  have hSq (c : α) (w : H3ModQ) (hw : w ∈ V c) :
      A.squareCoord c.1 w ≠ 0 ∧ AnalyticAt ℂ (A.squareCoord c.1) w := by
    simpa [h1ProjectiveAngleV1,angle_eta] using
      A.square_local c.1 ((w 0,w 1),1) (hDom c w hw 1 one_ne_zero)
  let line (c : α) : H1SlitProjectiveGermLineV1 (fun _ : MPt => Q) (fun _ => 0)
      c.1 univ (V c) (fun _ => (C c).iso) :=
    { frame := fixed_frame A c.1 (hC c) (ell c) (hEll c) (hEllNe c) (hSq c)
      model := fun _ _ p hp => model c p hp
      model_reads := fun _ _ p hp v _ => hModelEval c p hp v }
  have hPull (c : α) (s : MPt) (hs : s ∈ (univ : Set MPt)) (p : (ℂ × ℂ) × ℂ)
      (hp : p ∈ W c) (v : H1RootGermV1 Q 0 c.1 p) :
      h1GermAngularReadV1 (line c) s hs p hp v =
        A.read c.1 p.1 (anchor c.1 p hp.2 v) := by
    let m := model c p hp v
    let eₘ : H1SymbolSection (W c) :=
      ⟨opModSmul m (e c).val, h4c2_opModIsAnalytic_smul m (e c).property⟩
    let vₘ : H1RootGermRepV1 Q 0 c.1 p :=
      ⟨(C c).phaseInverse.U,W c,(C c).lift,hp,eₘ⟩
    have heq : v = Quot.mk _ vₘ := (model c p hp).injective
      ((hModelEval c p hp vₘ).trans (hScaledGen c p hp m)).symm
    obtain ⟨h₁, hv₁⟩ := hAnchor c.1 p hp.2 vₘ
    have he₁ := A.read_smul c.1 p.1
      ⟨(C c).phaseInverse.U,W c,(C c).lift,⟨hp.1,one_ne_zero⟩,e c⟩ m eₘ.property
    have hFrame : (line c).frame.line (s,h1ProjectiveAngleV1 p) m =
        ell c (h1ProjectiveAngleV1 p) * m :=
      fixed_frame_reads A c.1 (hC c) (ell c) (hEll c) (hEllNe c) (hSq c) s hp.1 m
    have hTransport : anchor c.1 p hp.2 v =
        Quot.mk _ ⟨(C c).phaseInverse.U,W c,(C c).lift,⟨hp.1,one_ne_zero⟩,eₘ⟩ :=
      (congrArg (anchor c.1 p hp.2).toFun heq).trans hv₁
    have hScalarRead := (congrArg (A.read c.1 p.1) hTransport).trans he₁
    have hCoeff := congrArg (· * m) (hEllEq c p hp)
    exact hFrame.trans (hCoeff.trans ((mul_comm _ _).trans hScalarRead.symm))
  let R : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) (fun _ => (0 : MPt)) :=
    { index := fun c => c.1
      X := fun _ => univ
      V := V
      open_base := fun _ => isOpen_univ
      open_angle := hC
      standard := fun c _ => (C c).iso
      line := line
      lift := fun c _ _ => ⟨(C c).phaseInverse.U,(C c).lift⟩
      flat := fun _ => flat 0
      flat_iso := fun _ _ => hFlatIso 0 hD
      square := by
        intro a b s _ p hp σ τ qa qb qb' _ _
        have hr := hRoot a.1 b.1 (Q.modPatch a.1).1 (Q.modPatch a.1).2 0 hD p.1
          hp.2.2.2.1 hp.2.2.2.2.1
        exact ⟨hr.2.2.1,A.square_transition a.1 b.1 p hp,
          A.baseFrame_transition a.1 b.1,hr.2.2.2⟩
      angular := by
        intro a b s hsa hsb Ua Ub Wa Wb hOv La Lb _ _ pa pb hAng ha hb ra rb v hv
        rw [hPull a s hsa pa ra,hPull b s hsb pb rb]
        obtain ⟨hia,hiaEq⟩ := hAnchor a.1 pa ra.2
          ⟨Ua,Wa,La,ha,⟨Q.tauMod 0 a.1 b.1 v.val,hv⟩⟩
        obtain ⟨hib,hibEq⟩ := hAnchor b.1 pb rb.2 ⟨Ub,Wb,Lb,hb,v⟩
        rw [hiaEq,hibEq]
        rcases pb with ⟨qb,tb⟩
        change p1p1Coord (Q.modPatch a.1) (Q.modPatch b.1) pa.1 = qb at hAng
        subst qb
        exact A.angular_transition a.1 b.1 Ua Ub Wa Wb La Lb hOv pa.1 hia hib v hv }
  refine ⟨α,R,?_,?_,hFlatAt 0 hD,?_,?_⟩
  · intro c _
    exact ⟨c.2.val,V c,(C c).rZ,(C c).rTheta,(C c).phase,(C c).straight,(C c).inv,
      Subset.rfl,(C c).chosen⟩
  · intro a b q
    obtain ⟨i,h₁,h₂,hi⟩ := hStd.2.2.2.1 a b q
    let w := p1p1Coord (a,b) (Q.modPatch i) q
    have hw : (w, (1 : ℂ)) ∈ Q.modDom 0 i :=
      (hStd.2.1 i w 1).2 ⟨one_ne_zero,hi⟩
    let c : α := ⟨i,⟨w,hw⟩⟩
    exact ⟨c,mem_univ _,h₁,h₂,(C c).chosen.2.2.1⟩
  · intro c s hs p hp v
    change h1GermAngularReadV1 (line c) s hs p hp v = _ ∧ _ ∧ _
    rw [hPull c s hs p hp v]
    exact ⟨rfl,rfl,rfl⟩
  · intro c I z _ _ hs p hp v
    change h1GermAngularReadV1 (line c) 0 hs p hp v * _ = _
    rw [hPull c 0 hs p hp v]

end ProjectiveTwistorEinsteinGerms.Cards

end
