module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_representative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_constant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

open scoped Topology BigOperators Matrix Classical Nat

private lemma chosen_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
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
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma chosen_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private lemma h4c2_h3Act_eq_g1Act : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act, g1Act, h1, h2, h3, h4]

private theorem chosen_mod_sym_congr (hG1 : T_g_1_local_model_v1)
    {V : Set H3ModQ} {rz rθ : ℝ} (hV : IsOpen V) (hz : 0 < rz) (hθ : 0 < rθ)
    {m d : ℤ} {P Q : F1ZSym} {v w : OpModSec}
    (hPQ : f1ZEqOn (h3Tube V rz rθ) P Q) (hvw : opModEqOn (h1SymbolCone V) v w) :
    opModEqOn (h1SymbolCone V) (opStdModAct m d P v) (opStdModAct m d Q w) := by
  have hForm : g1ModEqOn (g1ConeDom V) (opModToH3Form d v) (opModToH3Form d w) := by
    intro r qt hqt
    have he : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := funext fun j => by fin_cases j <;> rfl
    exact hvw (d - r) ((qt.1 0, qt.1 1), qt.2) ⟨by rw [he]; exact hqt.1, hqt.2⟩
  have hG := (hG1.2.2.2.1 V rz rθ hV hz hθ).2.1 m P Q _ _ hPQ hForm
  intro k pt hpt
  by_cases hk : k ≤ m + d
  · simp only [opStdModAct, opModOfH3Form, h4c2_h3Act_eq_g1Act, ite_eq_left hk]
    exact hG (m + d - k).toNat (![pt.1.1, pt.1.2], pt.2) hpt
  · simp [opStdModAct, opModOfH3Form, hk]

private theorem chosen_principal_product (P : F1ZSym) (v : OpModSec)
    (q : ℂ × ℂ) (t : ℂ) :
    opModPrincipal 0 (opStdModAct 0 0 P v) q t =
      f1Principal 0 P (h1SymbolAxis ![q.1, q.2]) * opModPrincipal 0 v q t := by
  simp only [opModPrincipal, opStdModAct, opModOfH3Form, add_zero, le_refl, ↓reduceIte,
    sub_self, Int.toNat_zero, h3Act, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, h3SymTaylorCoeff, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero_apply, f1ZPiece,
    Nat.cast_zero, zpow_zero, h3ModIterQ, h3ModPiece, opModToH3Form,
    f1Principal, h1SymbolAxis]

private theorem chosen_lift_act (hG : T_g_1_local_model_v1) {V : Set H3ModQ} {r rθ : ℝ}
    (hV : IsOpen V) (hr : 0 < r) (hrθ : 0 < rθ)
    (hOne : f1ZIsAnalytic 0 (h3Tube V r rθ) f1ZOne)
    {m : OpModSec} (hm : opModIsAnalytic 0 (h1SymbolCone V) m) :
    let Q := g1FormToSym 0 (opModToH3Form 0 m)
    f1ZIsAnalytic 0 (h3Tube V r rθ) Q ∧
      opModEqOn (h1SymbolCone V) (opStdModAct 0 0 Q opModGen0) m := by
  intro Q
  have hGeo : opModToH3Set (h1SymbolCone V) = g1ConeDom V := by
    ext p
    have he : (![p.1 0, p.1 1] : H3ModQ) = p.1 := funext fun i => by fin_cases i <;> rfl
    change ((![p.1 0, p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0) ↔ (p.1 ∈ V ∧ p.2 ≠ 0)
    rw [he]
  have hForm : g1ModIsAnalytic 0 (g1ConeDom V) (opModToH3Form 0 m) := hGeo ▸ hm.2
  have hEl := hG.2.2.1 V r rθ 0 f1ZOne hV hr hrθ
  have hCyc := (hEl hOne).2.2.2.2.2.2.1 _ hForm
  refine ⟨hCyc.1, ?_⟩
  have hGen : opModToH3Form 0 opModGen0 = g1ModGen := by
    funext j q t
    simp [opModToH3Form, opModGen0, g1ModGen]
  intro d p hp
  by_cases hd : d ≤ 0
  · have hz : (0 : ℤ) - (↑((0 - d).toNat) : ℤ) = d := by omega
    have hEq := hCyc.2 (0 - d).toNat (![p.1.1, p.1.2], p.2) hp
    simpa only [opStdModAct, add_zero, opModOfH3Form, h4c2_h3Act_eq_g1Act, hGen,
      ite_eq_left hd, opModToH3Form, Matrix.cons_val_zero, Matrix.cons_val_one, hz] using hEq
  · simp [opStdModAct, opModOfH3Form, hd, hm.1 d (lt_of_not_ge hd) p hp]

private lemma h4c2_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)


private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private lemma h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private lemma h4c2_h3ToOpPt_symm_apply (pt : (ℂ × ℂ) × ℂ) :
    h4c2_h3ToOpPt.symm pt = (![pt.1.1, pt.1.2], pt.2) := by
  change (![pt.1.1, pt.1.2], pt.2) = _; rfl

private lemma h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]


private lemma h4c2_opModIsAnalytic_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen W1)
    (h1c : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hsub : W1 ⊆ W2) (hv : opModIsAnalytic d W2 v) : opModIsAnalytic d W1 v := by
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4c2_opModToH3Set_eq]; exact h1o.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => (h1c _ hqt).2 c hc,
    fun qt hqt => (h1c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩

private theorem chosen_mod_principal_scale {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModIsAnalytic 0 W v) {p : (ℂ × ℂ) × ℂ} (hp : p ∈ W) (ht : p.2 ≠ 0)
    {s : ℂ} (hs : s ≠ 0) :
    opModPrincipal 0 v p.1 s = opModPrincipal 0 v p.1 p.2 := by
  have he := (hv.2.2.2.2.1 0).2 (![p.1.1, p.1.2], p.2) hp (s / p.2) (div_ne_zero hs ht)
  simpa [opModPrincipal, h3ModPiece, opModToH3Form, div_mul_cancel₀ s ht] using he

private theorem chosen_cone_module_eq {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) :
    h1SymbolCone V = {p ∈ O.modDom x i | (![p.1.1, p.1.2] : H3ModQ) ∈ V} := by
  ext p
  constructor
  · intro hp
    exact ⟨hDom _ hp.1 p.2 hp.2, hp.1⟩
  · rintro ⟨hp, hq⟩
    exact ⟨hq, ((hStd.1 i).2 p hp).1⟩

private theorem chosen_lift_principal (v : OpModSec) (q : ℂ × ℂ) (t : ℂ) :
    f1Principal 0 (g1FormToSym 0 (opModToH3Form 0 v))
      (h1ChosenStraighteningAxisV1 ![q.1, q.2] t) = opModPrincipal 0 v q t := by
  simp [f1Principal, g1FormToSym, f1OfDrop, opModToH3Form,
    h1ChosenStraighteningAxisV1, opModPrincipal]

theorem S_h_1_chosen_straightening_representative_v1_v1
    (hConst : T_h_1_chosen_straightening_constant_v1)
    (hPhase : T_h_1_chosen_straightening_phase_v1)
    (hG : T_g_1_local_model_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1) : T_h_1_chosen_straightening_representative_v1 := by
  intro ι O x i q0 Vs Vt rs rθs rt rθt phiS phiT stS stT isoS isoSInv isoT isoTInv
    hStd hS hT S T hUS s t q0v
  obtain ⟨r, hr, hRs, hRθs, hRt, hRθt, hSub, hTs, hTt, hMapsS, hMapsT, hLift, he, hg, c, hc, hSame⟩ :=
    hConst i q0 Vs Vt rs rθs rt rθt phiS phiT stS stT isoS isoSInv isoT isoTInv hStd hS hT S T hUS s t
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hAxis, _⟩ :=
    hPhase i q0 Vs Vt rs rθs rt rθt phiS phiT stS stT isoS isoSInv isoT isoTInv hS hT S T
  let V := Metric.ball q0v r
  let W := h1SymbolCone V
  let U := S.U ∩ T.U
  let e := isoSInv opModGen0
  let g := isoT e
  have hV : IsOpen V := Metric.isOpen_ball
  have hVs : V ⊆ Vs := fun _ hq => (hSub hq).1
  have hVt : V ⊆ Vt := fun _ hq => (hSub hq).2
  have hWS : W ⊆ h1SymbolCone Vs := fun _ hp => ⟨hVs hp.1, hp.2⟩
  obtain ⟨hVso, _, _, hrs, hrθs, hDomS, _, _, _, _, _, _, hSmod⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hTE, hTmod⟩ := hT
  have hConeS := chosen_cone_module_eq (O := O) (x := x) (i := i) hStd hDomS
  have hCone := chosen_cone_module_eq (O := O) (x := x) (i := i) hStd (fun q hq => hDomS q (hVs hq))
  have hsBig := hSmod Vs hVso (fun _ h => h)
  have hs := hSmod V hV hVs
  have ht := hTmod V hV hVt
  rw [← hConeS] at hsBig
  rw [← hCone] at hs ht
  have hSmallO := chosen_isOpen_h3Tube hV r r
  have hSmallC := chosen_isConic_h3Tube V r r
  have hSrcO := chosen_isOpen_h3Tube hVso rs rθs
  have hSrcC := chosen_isConic_h3Tube Vs rs rθs
  have hUo : IsOpen U := hLift.1
  have hUc : f1IsConic U := hLift.2.1
  have hUSmall : U ⊆ S.U := inter_subset_left
  have hOne := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hSrcO hSrcC).1
  have hGen := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 W hLift.2.2.2.1 hLift.2.2.2.2.1
  refine ⟨r, hr, hSub, c, hc, ?_⟩
  intro v hv p hp
  have hvW : opModIsAnalytic 0 W v := h4c2_opModIsAnalytic_mono hLift.2.2.2.1 hLift.2.2.2.2.1 hWS hv
  have hm : opModIsAnalytic 0 (h1SymbolCone Vs) (isoS v) := (hsBig.2.2.2.1 0 v hv).1
  obtain ⟨hQ, hQgen⟩ := chosen_lift_act hG hVso hrs hrθs hOne hm
  let Q := g1FormToSym 0 (opModToH3Form 0 (isoS v))
  let R := s.inv Q
  let vR := O.modAct x i R e
  let B := stT R
  have hQsmall := h4c2_f1ZIsAnalytic_mono hSmallO hSmallC (hTs.trans inter_subset_left) hQ
  have hBack := s.backward (h3Tube Vs rs rθs) U hSrcO hSrcC (fun _ h => h)
    hUo hUc hUSmall (fun _ h => S.into_tube (hUSmall h))
  have hRA := (hBack.2.2.2.2.1 0 Q hQ).1
  have hOut := hTE U (h3Tube V r r) hUo hUc hLift.2.2.1
    hSmallO hSmallC (hTt.trans inter_subset_left) hMapsT
  have hB := hOut.2.2.2.2.1 0 R hRA
  have hInvQ := s.right_inv (h3Tube V r r) hSmallO hSmallC (hTs.trans inter_subset_left) 0 Q hQsmall
  have hInvE := (hs.2.2.2.2.1 0 opModGen0 hGen).2
  have hvR : opModIsAnalytic 0 W vR := by
    simpa using hStd.2.2.2.2.2.1 i U W 0 0 R e hLift hRA he
  have hSInt := hs.2.2.2.2.2 U r r hr hRs hr hRθs hUo hUc hLift.2.2.1 hMapsS 0 0 R e hRA he
  have hSource : opModEqOn W (isoS vR) (isoS v) := by
    have hCong := chosen_mod_sym_congr (m := 0) (d := 0) hG hV hr hr hInvQ hInvE
    intro d z hz
    exact (hSInt d z hz).trans ((hCong d z hz).trans (hQgen d z (hWS hz)))
  have hSourceInv := (hs.1 0 _ _ (hs.2.2.2.1 0 vR hvR).1 (hs.2.2.2.1 0 v hvW).1 hSource).2
  have hpEq : opModEqOn W v vR := fun d z hz =>
    ((hs.2.2.2.2.1 0 v hvW).1 d z hz).symm.trans
      ((hSourceInv d z hz).symm.trans ((hs.2.2.2.2.1 0 vR hvR).1 d z hz))
  have hTargetEq := (ht.1 0 v vR hvW hvR hpEq).1
  have hTInt := ht.2.2.2.2.2 U r r hr hRt hr hRθt hUo hUc hLift.2.2.1 hMapsT 0 0 R e hRA he
  let q : H3ModQ := ![p.1.1, p.1.2]
  let a := h1ChosenStraighteningAxisV1 q 1
  have ha := (chosen_axis_mem hp.1 hr hr (one_ne_zero : (1 : ℂ) ≠ 0)).1
  obtain ⟨hScale, hEqΦ⟩ := hAxis q ⟨hVt hp.1, hVs hp.1⟩
  have hEqΦ := (hEqΦ 1 one_ne_zero).2
  let scale := (S.inv (phiT a)).2 0
  have hSymbol : f1Principal 0 B a = opModPrincipal 0 (isoS v) p.1 p.2 := by
    calc
      f1Principal 0 B a = f1Principal 0 R (phiT a) := hB.2 a ha
      _ = f1Principal 0 Q (S.inv (phiT a)) := (hBack.2.2.2.2.1 0 Q hQ).2 _ (hMapsT ha)
      _ = f1Principal 0 Q (h1ChosenStraighteningAxisV1 q scale) := by
        rw [show S.inv (phiT a) = h1ChosenStraighteningAxisV1 q scale from by simpa [a, scale] using hEqΦ]
      _ = opModPrincipal 0 (isoS v) p.1 scale := chosen_lift_principal (isoS v) p.1 scale
      _ = opModPrincipal 0 (isoS v) p.1 p.2 := chosen_mod_principal_scale hm (hWS hp) hp.2 hScale
  calc
    opModPrincipal 0 (isoT v) p.1 p.2 =
        opModPrincipal 0 (opStdModAct 0 0 B g) p.1 p.2 :=
      (hTargetEq 0 p hp).trans (hTInt 0 p hp)
    _ = f1Principal 0 B a * opModPrincipal 0 g p.1 p.2 := chosen_principal_product B g p.1 p.2
    _ = c * opModPrincipal 0 (isoS v) p.1 p.2 := by rw [hSymbol, hSame p hp, mul_comm]

end ProjectiveTwistorEinsteinGerms.Cards

end
