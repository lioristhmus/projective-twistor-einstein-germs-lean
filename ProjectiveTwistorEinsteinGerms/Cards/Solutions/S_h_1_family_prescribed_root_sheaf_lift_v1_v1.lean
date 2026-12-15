module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_family_prescribed_root_sheaf_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_germ_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_invert_chosen_straight_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_3_moving_modules_and_framing_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem angle_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private def h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private lemma h3ToOpPt_apply (qt : H3ModPt) :
    h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _
  rfl

private lemma opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h3ToOpPt ⁻¹' W := by
  ext qt
  simp [opModToH3Set, h3ToOpPt_apply]

private theorem radial_mem {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : OpModDomLiftsInto O x i U W) {q : ℂ × ℂ} {t s : ℂ}
    (hp : (q, t) ∈ W) (hs : s ≠ 0) : (q, s) ∈ W := by
  obtain ⟨ht, hscale⟩ := hW.2.2.2.2.1 (q, t) hp
  simpa only [div_mul_cancel₀ s ht] using hscale (s / t) (div_ne_zero hs ht)

private theorem radial_principal {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (y : P9Pt) {t s : ℂ} (ht : t ≠ 0) (hs : s ≠ 0)
    (h : f1ContactToPhase y t ∈ U) :
    f1Principal 0 P (f1ContactToPhase y s) = f1Principal 0 P (f1ContactToPhase y t) := by
  have hhom : f1IsHomog 0 U (f1Principal 0 P) := (hP.2.2.2.1 0).2
  have hscale :
      ((f1ContactToPhase y t).1, (s / t) • (f1ContactToPhase y t).2) = f1ContactToPhase y s := by
    have hst : (s / t) * t = s := div_mul_cancel₀ s ht
    refine Prod.ext rfl (funext fun k => ?_)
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
    (hp : (q, t) ∈ W) (hs : s ≠ 0) {a b : H1SymbolSection W}
    (h : H1SymbolFiberRel O x i U W (q, t) a b) :
    H1SymbolFiberRel O x i U W (q, s) a b := by
  cases h with
  | agree h => exact .agree h
  | lower v hv ha => exact .lower v hv ha
  | balance P hP v w ha hb =>
    have hU : h1SymbolSkyLift O x i (q, t) ∈ U := (hW.2.2.2.2.2.2 (q, t) hp).2
    have ht := (hW.2.2.2.2.1 (q, t) hp).1
    have huv : f1Principal 0 P (h1SymbolSkyLift O x i (q, s)) =
        f1Principal 0 P (h1SymbolSkyLift O x i (q, t)) :=
      radial_principal hP _ ht hs hU
    exact .balance P hP v w ha (by rwa [huv])

private def fibre_map {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : OpModDomLiftsInto O x i U W) {q : ℂ × ℂ} {t s : ℂ}
    (hp : (q, t) ∈ W) (hs : s ≠ 0) :
    H1SymbolFiber O x i U W (q, t) → H1SymbolFiber O x i U W (q, s) :=
  Quot.lift (fun a => Quot.mk _ a) (fun _ _ h => Quot.sound (fibre_rel_radial hW hp hs h))

private def germ_rep_scale {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q : ℂ × ℂ} {t s : ℂ}
    (hs : s ≠ 0) (a : H1RootGermRepV1 O x i (q, t)) :
    H1RootGermRepV1 O x i (q, s) :=
  ⟨a.U, a.W, a.lift, radial_mem a.lift a.at_point hs, a.rep⟩

private theorem germ_rel_scale {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q : ℂ × ℂ} {t s : ℂ}
    (hs : s ≠ 0) {a b : H1RootGermRepV1 O x i (q, t)}
    (h : H1RootGermRelV1 a b) :
    H1RootGermRelV1 (germ_rep_scale hs a) (germ_rep_scale hs b) := by
  obtain ⟨U, W, hW, hp, hUa, hUb, hWa, hWb, v, w, hv, hw, he⟩ := h
  exact ⟨U, W, hW, radial_mem hW hp hs, hUa, hUb, hWa, hWb, v, w, hv, hw,
    congrArg (fibre_map hW hp hs) he⟩

private def germ_map {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q : ℂ × ℂ} {t s : ℂ} (hs : s ≠ 0) :
    H1RootGermV1 O x i (q, t) → H1RootGermV1 O x i (q, s) :=
  Quot.lift (fun a => Quot.mk _ (germ_rep_scale hs a))
    (fun _ _ h => Quot.sound (germ_rel_scale hs h))

private theorem germ_rep_scale_back {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q : ℂ × ℂ} {s t : ℂ} (ht : t ≠ 0) (hs : s ≠ 0)
    (a : H1RootGermRepV1 O x i (q, t)) :
    germ_rep_scale ht (germ_rep_scale hs a) = a := by
  cases a
  rfl

private def germ_equiv {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} (q : ℂ × ℂ) (t s : ℂ) (ht : t ≠ 0) (hs : s ≠ 0) :
    H1RootGermV1 O x i (q, t) ≃ H1RootGermV1 O x i (q, s) where
  toFun := germ_map hs
  invFun := germ_map ht
  left_inv a := Quot.inductionOn a (fun v => congrArg (Quot.mk _) (germ_rep_scale_back ht hs v))
  right_inv a := Quot.inductionOn a (fun v => congrArg (Quot.mk _) (germ_rep_scale_back hs ht v))

private lemma isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem cone_conic (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧
      ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private def angleOf (W : Set ((ℂ × ℂ) × ℂ)) : Set H3ModQ :=
  {w | ((w 0, w 1), (1 : ℂ)) ∈ W}

private theorem isOpen_angleOf {W : Set ((ℂ × ℂ) × ℂ)} (hW : IsOpen W) :
    IsOpen (angleOf W) :=
  hW.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)

private theorem cone_angleOf {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : ∀ p ∈ W, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W) :
    h1SymbolCone (angleOf W) = W := by
  ext p
  rcases p with ⟨q, t⟩
  constructor
  · rintro ⟨hp, ht⟩
    have h : (q, (1 : ℂ)) ∈ W := hp
    simpa only [mul_one] using (hW _ h).2 t ht
  · intro hp
    obtain ⟨ht, hscale⟩ := hW _ hp
    refine ⟨?_, ht⟩
    change (q, (1 : ℂ)) ∈ W
    simpa only [inv_mul_cancel₀ ht] using hscale t⁻¹ (inv_ne_zero ht)

private theorem cone_mem_dom {ι : Type} {Q : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 Q x)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ Q.modDom x i) :
    h1SymbolCone V = {p ∈ Q.modDom x i | (![p.1.1, p.1.2] : H3ModQ) ∈ V} := by
  ext p
  exact ⟨fun hp => ⟨hDom _ hp.1 p.2 hp.2, hp.1⟩,
    fun hp => ⟨hp.2, ((hStd.1 i).2 p hp.1).1⟩⟩

private lemma opModIsAnalytic_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen W1)
    (h1c : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hsub : W1 ⊆ W2) (hv : opModIsAnalytic d W2 v) : opModIsAnalytic d W1 v := by
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [opModToH3Set_eq]; exact h1o.preimage h3ToOpPt.continuous,
    fun qt hqt c hc => (h1c _ hqt).2 c hc,
    fun qt hqt => (h1c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub',
      fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩

private theorem standard_section_analytic {V : Set H3ModQ} (hV : IsOpen V)
    (ρ : H3ModQ → ℂ) (hρ : AnalyticOnNhd ℂ ρ V) :
    opModIsAnalytic 0 (h1SymbolCone V) (fun k q _ => if k = 0 then ρ ![q.1, q.2] else 0) := by
  let v : OpModSec := fun k q _ => if k = 0 then ρ ![q.1, q.2] else 0
  change opModIsAnalytic 0 (h1SymbolCone V) v
  have hDom : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
    ext qt
    change (![qt.1 0, qt.1 1] ∈ V ∧ qt.2 ≠ 0) ↔ (qt.1 ∈ V ∧ qt.2 ≠ 0)
    rw [angle_eta]
  have h0 : h3ModPiece (opModToH3Form 0 v) 0 = fun qt => ρ qt.1 := by
    funext qt
    simp [h3ModPiece, opModToH3Form, v, angle_eta]
  have hLower (r : ℕ) (hr : r ≠ 0) : h3ModPiece (opModToH3Form 0 v) r = fun _ => 0 := by
    have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr
    have hneg : (0 : ℤ) - (r : ℤ) ≠ 0 := by simpa using hr'
    funext qt
    simp only [h3ModPiece, opModToH3Form, v, hneg, ite_false]
  refine ⟨fun d hd _ _ => by simp [v, ne_of_gt hd], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hDom]
    exact (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  · rw [hDom]
    exact fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩
  · rw [hDom]
    exact fun _ hqt => hqt.2
  · intro r
    rw [hDom]
    by_cases hr : r = 0
    · subst r
      rw [h0]
      exact ⟨fun qt hqt => (hρ qt.1 hqt.1).comp analyticAt_fst,
        fun _ _ _ _ => by simp⟩
    · rw [hLower r hr]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  · intro K hK hKV
    have hqV : Set.MapsTo Prod.fst K V := by
      intro qt hq
      have hm := hKV hq
      rw [hDom] at hm
      exact hm.1
    have hcont : ContinuousOn (fun qt : H3ModPt => ρ qt.1) K :=
      hρ.continuousOn.comp continuous_fst.continuousOn hqV
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r qt hqt => ?_⟩
    change ‖h3ModPiece (opModToH3Form 0 v) r qt‖ ≤ _
    by_cases hr : r = 0
    · subst r
      rw [h0]
      simpa only [one_pow, mul_one, Nat.factorial_zero, Nat.cast_one] using
        (hM qt hqt).trans (le_max_left M 0)
    · rw [hLower r hr, norm_zero]
      positivity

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
  map_smul' c x := by
    change a * (c * x) = c * (a * x)
    ring

private theorem lift_from_straightening {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q₀ : ℂ × ℂ} {V : Set H3ModQ} {rZ rTh : ℝ}
    {phase : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso inv : OpModSec → OpModSec}
    (hUo : IsOpen (O.UOp i)) (hUc : f1IsConic (O.UOp i))
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hSt : H1ChosenStraighteningV1 O x i q₀ V rZ rTh phase straight iso inv) :
    OpModDomLiftsInto O x i (O.UOp i) (h1SymbolCone V) := by
  refine ⟨hUo, hUc, Subset.rfl, isOpen_opCone hSt.1, cone_conic V,
    fun p hp => hSt.2.2.2.2.2.1 ![p.1.1, p.1.2] hp.1 p.2 hp.2, ?_⟩
  intro pt hpt
  rcases pt with ⟨q, t⟩
  have hDomPt : (q, t) ∈ O.modDom x i := hSt.2.2.2.2.2.1 ![q.1, q.2] hpt.1 t hpt.2
  have hAt : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) i :=
    ((hStd.2.1 i q t).1 hDomPt).2
  refine ⟨hAt, ?_⟩
  let z₀ : F1PhasePt := (![(0 : ℂ), q.1, q.2], ![(1 : ℂ), 0, 0])
  have hBaseQ : h3BaseQ z₀ = ![q.1, q.2] := by
    funext j
    fin_cases j <;> rfl
  have hzTube : z₀ ∈ h3Tube V rZ rTh := by
    refine ⟨one_ne_zero, by simpa only [hBaseQ] using hpt.1, ?_, ?_, ?_⟩
    · simpa [z₀] using hSt.2.2.2.1
    · simpa [z₀] using hSt.2.2.2.2.1
    · simpa [z₀] using hSt.2.2.2.2.1
  have hzLam : z₀ ∈ h3Lambda0Set := ⟨rfl, rfl, rfl, one_ne_zero⟩
  have hInU : phase z₀ ∈ O.UOp i := hSt.2.2.2.2.2.2.2.1 hzTube
  obtain ⟨t', ht', hEq⟩ := hSt.2.2.2.2.2.2.2.2.2.2.1 z₀ ⟨hzTube, hzLam⟩
  have hq2 : (h3BaseQ z₀ 0, h3BaseQ z₀ 1) = q := by
    change (q.1, q.2) = q
    rfl
  rw [hq2] at hEq
  let y : P9Pt := atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) i
  have hInU' : f1ContactToPhase y t' ∈ O.UOp i := hEq ▸ hInU
  have hScale : ((f1ContactToPhase y t').1, (t / t') • (f1ContactToPhase y t').2) =
      f1ContactToPhase y t := by
    have hst : (t / t') * t' = t := div_mul_cancel₀ t ht'
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k
    · exact hst
    · change (t / t') * (t' * y 2) = t * y 2
      rw [← mul_assoc, hst]
    · change (t / t') * (t' * y 3) = t * y 3
      rw [← mul_assoc, hst]
  exact hScale ▸ hUc (f1ContactToPhase y t') hInU' (t / t') (div_ne_zero hpt.2 ht')

private theorem model_from_straightening {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q₀ : ℂ × ℂ} {V : Set H3ModQ} {rZ rTh : ℝ}
    {phase : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso inv : OpModSec → OpModSec}
    (hInvert : T_h_4c2b_invert_chosen_straight_v1)
    (hModel : T_h_1_chosen_straightening_germ_model_v1)
    (hUOp : ∀ j, O.UOp j ⊆ f1ConicSector)
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hSt : H1ChosenStraighteningV1 O x i q₀ V rZ rTh phase straight iso inv)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V) :
    ∃ e : H1RootGermV1 O x i p ≃ ℂ,
      ∀ v : H1RootGermRepV1 O x i p,
        e (Quot.mk _ v) = opModPrincipal 0 (iso v.rep.val) p.1 p.2 := by
  have hSt_p : H1ChosenStraighteningV1 O x i p.1 V rZ rTh phase straight iso inv :=
    ⟨hSt.1, hSt.2.1, hp.1, hSt.2.2.2⟩
  obtain ⟨V', rZ', rTh', U_s, phaseInv, straightInv, hV, hleZ, hleTh, hVo, hConn, hp',
    hrZ, hrTh, hDom, hUo, hUc, _, hLift, hAnalytic, hPhaseInv, hMap, hMapInv, hLeft, hRight,
    hScale, hInvScale, hLiouville, hAxis, hOp, hOpInv, hOpLeft, hOpRight, _⟩ :=
    hInvert hUOp hStd i p.1 V rZ rTh phase straight iso inv hSt_p
  let S : H1ChosenStraighteningPhaseInverseV1 V' rZ' rTh' phase :=
    ⟨U_s, phaseInv, hUo, hUc, hPhaseInv, hMap, hMapInv, hLeft, hRight, hInvScale⟩
  let R : H1ChosenStraighteningOperatorInverseV1 S straight :=
    ⟨straightInv, hOp, hOpInv, hOpLeft, hOpRight⟩
  obtain ⟨_, _, _, _, _, _, _, hMaps, _, _, _, hMapOp, hMod⟩ := hSt_p
  have hTube : h3Tube V' rZ' rTh' ⊆ h3Tube V rZ rTh :=
    fun _ hq => ⟨hq.1, hV hq.2.1, hq.2.2.1.trans_le hleZ,
      hq.2.2.2.1.trans_le hleTh, hq.2.2.2.2.trans_le hleTh⟩
  have hChosen : H1ChosenStraighteningV1 O x i p.1 V' rZ' rTh' phase straight iso inv := by
    refine ⟨hVo, hConn, hp', hrZ, hrTh, hDom, hAnalytic, hMaps.mono_left hTube, hScale,
      hLiouville, hAxis, ?_, ?_⟩
    · intro W₁ W₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇
      exact hMapOp W₁ W₂ h₁ h₂ h₃ h₄ h₅ (h₆.trans hTube) h₇
    · intro B hB hBV
      obtain ⟨hEq, hAdd, hSm, hAn, hInv, hAction⟩ := hMod B hB (hBV.trans hV)
      refine ⟨hEq, hAdd, hSm, hAn, hInv, ?_⟩
      intro N uZ uTh huZ huZ' huTh huTh' hNo hNc hN hMaps'
      exact hAction N uZ uTh huZ (huZ'.trans hleZ) huTh (huTh'.trans hleTh) hNo hNc hN hMaps'
  exact hModel p.1 V' rZ' rTh' phase straight iso inv hStd hChosen S R hLift p ⟨hp', hp.2⟩

private theorem principal_radial_one {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q₀ : ℂ × ℂ} {V : Set H3ModQ} {rZ rTh : ℝ}
    {phase : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso inv : OpModSec → OpModSec}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hSt : H1ChosenStraighteningV1 O x i q₀ V rZ rTh phase straight iso inv)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V) (v : H1RootGermRepV1 O x i p) :
    opModPrincipal 0 (iso v.rep.val) p.1 p.2 = opModPrincipal 0 (iso v.rep.val) p.1 1 := by
  let B := V ∩ angleOf v.W
  have hBo : IsOpen B := hSt.1.inter (isOpen_angleOf v.lift.2.2.2.1)
  have hp1 : (p.1, (1 : ℂ)) ∈ v.W := radial_mem v.lift v.at_point one_ne_zero
  have hsub : h1SymbolCone B ⊆ v.W := fun z hz =>
    cone_angleOf v.lift.2.2.2.2.1 ▸ (show z ∈ h1SymbolCone (angleOf v.W) from ⟨hz.1.2, hz.2⟩)
  have hvB : opModIsAnalytic 0 (h1SymbolCone B) v.rep.val :=
    opModIsAnalytic_mono (isOpen_opCone hBo) (cone_conic B) hsub v.rep.property
  have hDom := cone_mem_dom (Q := O) (x := x) (i := i) (V := B) hStd
    (fun w hw => hSt.2.2.2.2.2.1 w (inter_subset_left hw))
  have hMaps := hSt.2.2.2.2.2.2.2.2.2.2.2.2 B hBo inter_subset_left
  rw [← hDom] at hMaps
  have hIsoAn : opModIsAnalytic 0 (h1SymbolCone B) (iso v.rep.val) :=
    (hMaps.2.2.2.1 0 v.rep.val hvB).1
  have hqt : ((![p.1.1, p.1.2] : H3ModQ), (1 : ℂ)) ∈ opModToH3Set (h1SymbolCone B) := by
    change ((p.1.1, p.1.2), (1 : ℂ)) ∈ h1SymbolCone B
    exact ⟨⟨hp.1, hp1⟩, one_ne_zero⟩
  have hHom := (hIsoAn.2.2.2.2.1 0).2 ((![p.1.1, p.1.2] : H3ModQ), (1 : ℂ)) hqt p.2 hp.2
  change iso v.rep.val (0 - (0 : ℕ)) p.1 (p.2 * 1) =
    p.2 ^ ((0 : ℤ) - (0 : ℕ)) * iso v.rep.val (0 - (0 : ℕ)) p.1 1 at hHom
  simpa only [opModPrincipal, Nat.cast_zero, sub_zero, mul_one, zpow_zero, one_mul] using hHom

private def family_frame {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {K : ι → Set (B × H3ModQ)}
    (χ : H1FamilyPrescribedRootSheafCoordinatesV1 P O x K)
    {i : ι} (C : H1FamilyRootSheafChartV1 P O x χ.symbol i) :
    H1RelativeProjectiveFrameV1 C.X C.V where
  line p := if h : C.unit p ≠ 0 then mul_line (C.unit p) h else LinearEquiv.refl ℂ ℂ
  line_analytic := by
    intro p hp
    have hNear : ∀ᶠ z in 𝓝 p, z ∈ C.X ×ˢ C.V := (C.X_open.prod C.V_open).mem_nhds hp
    exact (C.unit_analytic p hp).congr (hNear.mono fun z hz => by
      change C.unit z =
        (if h : C.unit z ≠ 0 then mul_line (C.unit z) h else LinearEquiv.refl ℂ ℂ) 1
      rw [dite_eq_left (C.unit_ne z hz)]
      exact (mul_one (C.unit z)).symm)
  relativeSquare p := (χ.square p.1 i p.2 : ℂ)
  relativeSquare_analytic := by
    intro p hp
    obtain ⟨_, _, _, _, _, hSt⟩ := C.straightening p.1 hp.1
    exact χ.square_analytic i p (C.X_subset hp.1) (hSt.2.2.2.2.2.1 p.2 hp.2 1 one_ne_zero)
  relativeSquare_ne p _ := (χ.square p.1 i p.2).ne_zero
  baseFrame s := (O s).baseCanonFactor χ.baseChart i (x s) * (χ.baseCoordinate s : ℂ)
  baseFrame_analytic :=
    ((χ.baseCanon_analytic χ.baseChart i).mul χ.baseCoordinate_analytic).mono C.X_subset
  baseFrame_ne s hs :=
    mul_ne_zero (χ.baseCanon_ne χ.baseChart i s (C.X_subset hs)) (χ.baseCoordinate s).ne_zero

private theorem family_frame_reads {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {K : ι → Set (B × H3ModQ)}
    (χ : H1FamilyPrescribedRootSheafCoordinatesV1 P O x K)
    {i : ι} (C : H1FamilyRootSheafChartV1 P O x χ.symbol i)
    {s : B} (hs : s ∈ C.X) {a : H3ModQ} (ha : a ∈ C.V) (v : ℂ) :
    (family_frame χ C).line (s, a) v = C.unit (s, a) * v := by
  change (if h : C.unit (s, a) ≠ 0 then mul_line (C.unit (s, a)) h else LinearEquiv.refl ℂ ℂ) v = _
  rw [dite_eq_left (C.unit_ne (s, a) ⟨hs, ha⟩)]
  rfl

private def unitModel {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {symbol : B → ι → (ℂ × ℂ) → OpModSec → ℂ} {i : ι}
    (C : H1FamilyRootSheafChartV1 P O x symbol i) (s : B) : OpModSec :=
  fun k q _ => if k = 0 then (C.unit (s, ![q.1, q.2]))⁻¹ else 0

private def unitGen {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {symbol : B → ι → (ℂ × ℂ) → OpModSec → ℂ} {i : ι}
    (C : H1FamilyRootSheafChartV1 P O x symbol i) (s : B) : OpModSec :=
  C.inverse s (unitModel C s)

private theorem unitGen_props {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : Set B} {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {K : ι → Set (B × H3ModQ)}
    (χ : H1FamilyPrescribedRootSheafCoordinatesV1 P O x K)
    {i : ι} (C : H1FamilyRootSheafChartV1 P O x χ.symbol i) :
    (∀ s ∈ C.X, opModIsAnalytic 0 (h1SymbolCone C.V) (unitGen C s)) ∧
    h4JointModuleFamilyV1 C.X C.V 0 (fun s => C.standard s (unitGen C s)) ∧
    (∀ s ∈ C.X, ∀ q ∈ C.V,
      opModPrincipal 0 (C.standard s (unitGen C s)) (q 0, q 1) 1 ≠ 0) ∧
    (∀ s ∈ C.X, ∀ q ∈ C.V, χ.symbol s i (q 0, q 1) (unitGen C s) = 1) := by
  have hModelAn (s : B) (hs : s ∈ C.X) : opModIsAnalytic 0 (h1SymbolCone C.V) (unitModel C s) := by
    have hρ : AnalyticOnNhd ℂ (fun w : H3ModQ => (C.unit (s, w))⁻¹) C.V := fun w hw => by
      have hInc : AnalyticAt ℂ (fun u : H3ModQ => (s, u)) w :=
        analyticAt_const.prod analyticAt_id
      exact ((C.unit_analytic (s, w) ⟨hs, hw⟩).comp_of_eq hInc rfl).inv (C.unit_ne (s, w) ⟨hs, hw⟩)
    exact standard_section_analytic C.V_open (fun w => (C.unit (s, w))⁻¹) hρ
  have hStdMaps (s : B) (hs : s ∈ C.X) :
      opModIsAnalytic 0 (h1SymbolCone C.V) (unitGen C s) ∧
      opModIsAnalytic 0 (h1SymbolCone C.V) (C.standard s (unitGen C s)) ∧
      opModEqOn (h1SymbolCone C.V) (C.standard s (unitGen C s)) (unitModel C s) := by
    obtain ⟨_, _, _, _, _, hSt⟩ := C.straightening s hs
    have hDom := cone_mem_dom (Q := O s) (x := x s) (i := i) (V := C.V)
      (χ.locally_standard s (C.X_subset hs)) hSt.2.2.2.2.2.1
    have hMaps := hSt.2.2.2.2.2.2.2.2.2.2.2.2 C.V C.V_open Subset.rfl
    rw [← hDom] at hMaps
    have hGenAn : opModIsAnalytic 0 (h1SymbolCone C.V) (unitGen C s) :=
      (hMaps.2.2.2.1 0 (unitModel C s) (hModelAn s hs)).2
    have hIsoAn : opModIsAnalytic 0 (h1SymbolCone C.V) (C.standard s (unitGen C s)) :=
      (hMaps.2.2.2.1 0 (unitGen C s) hGenAn).1
    have hEq : opModEqOn (h1SymbolCone C.V) (C.standard s (unitGen C s)) (unitModel C s) :=
      (hMaps.2.2.2.2.1 0 (unitModel C s) (hModelAn s hs)).2
    exact ⟨hGenAn, hIsoAn, hEq⟩
  have hFormEq (r : ℕ) (z : B × H3ModPt) (hz : z ∈ C.X ×ˢ h3ConeDom C.V) :
      opModToH3Form 0 (C.standard z.1 (unitGen C z.1)) r z.2.1 z.2.2 =
        if r = 0 then (C.unit (z.1, z.2.1))⁻¹ else 0 := by
    have hpt : ((z.2.1 0, z.2.1 1), z.2.2) ∈ h1SymbolCone C.V :=
      ⟨by simpa only [angle_eta] using hz.2.1, hz.2.2⟩
    have he := (hStdMaps z.1 hz.1).2.2 (0 - (r : ℤ)) _ hpt
    change opModToH3Form 0 (C.standard z.1 (unitGen C z.1)) r z.2.1 z.2.2 =
      unitModel C z.1 (0 - (r : ℤ)) (z.2.1 0, z.2.1 1) z.2.2 at he
    rw [he]
    by_cases hr : r = 0
    · subst hr
      simp [unitModel, angle_eta]
    · simp [unitModel, hr]
  have hConeOpen : IsOpen (h3ConeDom C.V) :=
    (C.V_open.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hInvAn : AnalyticOnNhd ℂ (fun z : B × H3ModPt => (C.unit (z.1, z.2.1))⁻¹)
      (C.X ×ˢ h3ConeDom C.V) := by
    intro z hz
    have hProj : AnalyticAt ℂ (fun u : B × H3ModPt => (u.1, u.2.1)) z :=
      ((ContinuousLinearMap.fst ℂ B H3ModPt).prod
        ((ContinuousLinearMap.fst ℂ H3ModQ ℂ).comp (ContinuousLinearMap.snd ℂ B H3ModPt))).analyticAt z
    exact ((C.unit_analytic (z.1, z.2.1) ⟨hz.1, hz.2.1⟩).comp_of_eq hProj rfl).inv
      (C.unit_ne (z.1, z.2.1) ⟨hz.1, hz.2.1⟩)
  have hJoint : h4JointModuleFamilyV1 C.X C.V 0 (fun s => C.standard s (unitGen C s)) := by
    refine ⟨fun s hs => (hStdMaps s hs).2.1, ?_, ?_⟩
    · intro r z hz
      have hNear : ∀ᶠ u in 𝓝 z, u ∈ C.X ×ˢ h3ConeDom C.V :=
        (C.X_open.prod hConeOpen).mem_nhds hz
      by_cases hr : r = 0
      · subst hr
        exact (hInvAn z hz).congr (hNear.mono fun u hu => by
          simpa using (hFormEq 0 u hu).symm)
      · exact (analyticAt_const (x := z) (v := (0 : ℂ))).congr (hNear.mono fun u hu => by
          simpa [hr] using (hFormEq r u hu).symm)
    · intro K_B W_pt hKB hKBsub hWpt hWptsub
      have hCont : ContinuousOn (fun z : B × H3ModPt => (C.unit (z.1, z.2.1))⁻¹) (K_B ×ˢ W_pt) :=
        hInvAn.continuousOn.mono (prod_mono hKBsub hWptsub)
      obtain ⟨M, hM⟩ := (hKB.prod hWpt).exists_bound_of_continuousOn hCont
      refine ⟨max M 0, 1, le_max_right M 0, zero_lt_one, fun μ hμ =>
        ⟨le_max_right M 0, zero_lt_one, fun r qt hqt => ?_⟩⟩
      have hEq := hFormEq r (μ, qt) ⟨hKBsub hμ, hWptsub hqt⟩
      change ‖opModToH3Form 0 (C.standard μ (unitGen C μ)) r qt.1 qt.2‖ ≤ _
      rw [hEq]
      by_cases hr : r = 0
      · subst hr
        simpa only [ite_true, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one] using
          (hM (μ, qt) ⟨hμ, hqt⟩).trans (le_max_left M 0)
      · simp only [hr, ite_false, norm_zero]
        positivity
  have hLead (s : B) (hs : s ∈ C.X) (q : H3ModQ) (hq : q ∈ C.V) :
      opModPrincipal 0 (C.standard s (unitGen C s)) (q 0, q 1) 1 = (C.unit (s, q))⁻¹ := by
    have hpt : ((q 0, q 1), (1 : ℂ)) ∈ h1SymbolCone C.V :=
      ⟨by simpa only [angle_eta] using hq, one_ne_zero⟩
    have he := (hStdMaps s hs).2.2 0 _ hpt
    change opModPrincipal 0 (C.standard s (unitGen C s)) (q 0, q 1) 1 =
      unitModel C s 0 (q 0, q 1) 1 at he
    simpa only [unitModel, ite_true, angle_eta] using he
  refine ⟨fun s hs => (hStdMaps s hs).1, hJoint, fun s hs q hq => ?_, fun s hs q hq => ?_⟩
  · rw [hLead s hs q hq]
    exact inv_ne_zero (C.unit_ne (s, q) ⟨hs, hq⟩)
  · obtain ⟨_, _, _, _, _, hSt⟩ := C.straightening s hs
    have hLift := lift_from_straightening
      (χ.UOp_open s (C.X_subset hs) i) (χ.UOp_conic s (C.X_subset hs) i)
      (χ.locally_standard s (C.X_subset hs)) hSt
    have hq' : (![q 0, q 1] : H3ModQ) ∈ C.V := by simpa only [angle_eta] using hq
    let v : H1RootGermRepV1 (O s) (x s) i ((q 0, q 1), 1) :=
      ⟨(O s).UOp i, h1SymbolCone C.V, hLift, ⟨hq', one_ne_zero⟩,
        ⟨unitGen C s, (hStdMaps s hs).1⟩⟩
    change χ.symbol s i (q 0, q 1) v.rep.val = 1
    rw [C.symbol_reads s hs (q 0, q 1) hq' v, angle_eta, hLead s hs q hq,
      mul_inv_cancel₀ (C.unit_ne (s, q) ⟨hs, hq⟩)]

private lemma compact_nonzero_bounds {E : Type} [TopologicalSpace E]
    {S : Set E} (hS : IsCompact S) {f : E → ℂ}
    (hf : ContinuousOn f S) (hne : ∀ p ∈ S, f p ≠ 0) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ p ∈ S, lo ≤ ‖f p‖ ∧ ‖f p‖ ≤ hi := by
  rcases S.eq_empty_or_nonempty with rfl | hneS
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun _ h => False.elim h⟩
  · have hfn : ContinuousOn (fun p => ‖f p‖) S := continuous_norm.comp_continuousOn hf
    obtain ⟨pMin, hpMin, hMin⟩ := hS.exists_isMinOn hneS hfn
    obtain ⟨pMax, hpMax, hMax⟩ := hS.exists_isMaxOn hneS hfn
    exact ⟨‖f pMin‖, ‖f pMax‖, norm_pos_iff.mpr (hne pMin hpMin), hMin hpMax,
      fun p hp => ⟨hMin hp, hMax hp⟩⟩

private lemma finset_combine_bounds {α : Type} [DecidableEq α]
    (loC hiC : α → ℝ) (hpos : ∀ a, 0 < loC a) :
    ∀ s : Finset α, ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ a ∈ s, lo ≤ loC a ∧ hiC a ≤ hi := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, 1, zero_lt_one, le_rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | insert a s _ ih =>
    obtain ⟨lo, hi, hlo, hlohi, hmem⟩ := ih
    refine ⟨min (loC a) lo, max (hiC a) hi, lt_min (hpos a) hlo,
      (min_le_right _ _).trans (hlohi.trans (le_max_right _ _)), fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (hmem b hbs).1, (hmem b hbs).2.trans (le_max_right _ _)⟩

theorem S_h_1_family_prescribed_root_sheaf_lift_v1_v1
    (hModel : T_h_1_chosen_straightening_germ_model_v1)
    (hInvert : T_h_4c2b_invert_chosen_straight_v1)
    (hFraming : T_g_3_moving_modules_and_framing_v1) :
    T_h_1_family_prescribed_root_sheaf_lift_v1 := by
  classical
  intro B ι _ _ _ P O x K χ
  let anchor (s : B) (i : ι) (p : (ℂ × ℂ) × ℂ) (ht : p.2 ≠ 0) :
      H1RootGermV1 (O s) (x s) i p ≃ H1RootGermV1 (O s) (x s) i (p.1, 1) :=
    germ_equiv p.1 p.2 1 ht one_ne_zero
  have hAnchor (s : B) (i : ι) (p : (ℂ × ℂ) × ℂ) (ht : p.2 ≠ 0)
      (v : H1RootGermRepV1 (O s) (x s) i p) :
      ∃ h : (p.1, (1 : ℂ)) ∈ v.W,
        anchor s i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, v.lift, h, v.rep⟩ := by
    rcases p with ⟨q, t⟩
    exact ⟨radial_mem v.lift v.at_point one_ne_zero, rfl⟩
  -- Construct the holomorphically framed relative cone local-system trivialization on `P`.
  obtain ⟨hBridge, hG4, _, _⟩ := hFraming.2.2.2.2
  obtain ⟨hTrivRel, _, _, _, _, hFramed, _⟩ := hG4 B P χ.parent_open
  have hCalIn : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) :=
    (hBridge ((false, false), false)).1
  have hFrame1 : g4IsWholeParamFrame P (fun _ => ((false, false), false))
      (fun _ => f1CalibratedConePt) (fun s => (O s).coneFrame (x s)) :=
    ⟨fun _ _ => hCalIn, χ.coneFrame_ne, χ.coneFrame_analytic⟩
  have hFrame2 : g4IsWholeParamFrame P (fun _ => ((false, false), false))
      (fun _ => f1CalibratedConePt) (fun _ => (1 : ℂ)) :=
    ⟨fun _ _ => hCalIn, fun _ _ => one_ne_zero, fun _ _ => analyticAt_const⟩
  obtain ⟨flat, hFlatIso, hFlatFrame⟩ :=
    (hFramed (fun s => (O s).coneLocSys (x s)) g4TrivialRelConeLocalSystem
      (fun _ => ((false, false), false)) (fun _ => f1CalibratedConePt)
      (fun s => (O s).coneFrame (x s)) (fun _ => (1 : ℂ))
      χ.flat_transition_joint hTrivRel hFrame1 hFrame2
      (fun _ _ => Eventually.of_forall (fun _ => rfl))).1
  have hFlatAt (s : B) (hs : s ∈ P) :
      flat s ((false, false), false) f1CalibratedConePt = (O s).coneFrame (x s) := by
    simpa only [mul_one] using hFlatFrame s hs
  -- Extract a finite chart cover of each compact `K i` with closed sub-boxes inside `X ×ˢ V`.
  let chartAt (i : ι) (p : ↥(K i)) : H1FamilyRootSheafChartV1 P O x χ.symbol i :=
    (χ.local_chart i p.1 p.2).choose
  have hChartAt (i : ι) (p : ↥(K i)) :
      p.1.1 ∈ (chartAt i p).X ∧ p.1.2 ∈ (chartAt i p).V :=
    (χ.local_chart i p.1 p.2).choose_spec
  have hBoxExists (i : ι) (p : ↥(K i)) :
      ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧
        Metric.closedBall p.1.1 d₁ ⊆ (chartAt i p).X ∧
        Metric.closedBall p.1.2 d₂ ⊆ (chartAt i p).V := by
    obtain ⟨e₁, he₁, hB₁⟩ := Metric.isOpen_iff.mp (chartAt i p).X_open p.1.1 (hChartAt i p).1
    obtain ⟨e₂, he₂, hB₂⟩ := Metric.isOpen_iff.mp (chartAt i p).V_open p.1.2 (hChartAt i p).2
    exact ⟨e₁ / 2, e₂ / 2, half_pos he₁, half_pos he₂,
      (Metric.closedBall_subset_ball (half_lt_self he₁)).trans hB₁,
      (Metric.closedBall_subset_ball (half_lt_self he₂)).trans hB₂⟩
  let d₁ (i : ι) (p : ↥(K i)) : ℝ := (hBoxExists i p).choose
  let d₂ (i : ι) (p : ↥(K i)) : ℝ := (hBoxExists i p).choose_spec.choose
  have hd₁ (i : ι) (p : ↥(K i)) : 0 < d₁ i p := (hBoxExists i p).choose_spec.choose_spec.1
  have hd₂ (i : ι) (p : ↥(K i)) : 0 < d₂ i p := (hBoxExists i p).choose_spec.choose_spec.2.1
  have hCB₁ (i : ι) (p : ↥(K i)) : Metric.closedBall p.1.1 (d₁ i p) ⊆ (chartAt i p).X :=
    (hBoxExists i p).choose_spec.choose_spec.2.2.1
  have hCB₂ (i : ι) (p : ↥(K i)) : Metric.closedBall p.1.2 (d₂ i p) ⊆ (chartAt i p).V :=
    (hBoxExists i p).choose_spec.choose_spec.2.2.2
  let openBox (i : ι) (p : ↥(K i)) : Set (B × H3ModQ) :=
    Metric.ball p.1.1 (d₁ i p) ×ˢ Metric.ball p.1.2 (d₂ i p)
  let closedBox (i : ι) (p : ↥(K i)) : Set (B × H3ModQ) :=
    Metric.closedBall p.1.1 (d₁ i p) ×ˢ Metric.closedBall p.1.2 (d₂ i p)
  have hFinCov (i : ι) : ∃ F : Finset ↥(K i), K i ⊆ ⋃ p ∈ F, openBox i p := by
    refine (χ.core_compact i).elim_finite_subcover (openBox i)
      (fun p => Metric.isOpen_ball.prod Metric.isOpen_ball) ?_
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hd₁ i ⟨q, hq⟩),
      Metric.mem_ball_self (hd₂ i ⟨q, hq⟩)⟩
  let F (i : ι) : Finset ↥(K i) := (hFinCov i).choose
  have hF (i : ι) : K i ⊆ ⋃ p ∈ F i, openBox i p := (hFinCov i).choose_spec
  let α : Type := Σ i : ι, ↥(F i)
  let instFin : Fintype α := inferInstance
  let ch (c : α) : H1FamilyRootSheafChartV1 P O x χ.symbol c.1 := chartAt c.1 c.2.1
  -- Build the model equivalences and `H1SlitProjectiveGermLineV1` on every finite chart `c : α`.
  have hModelEx (c : α) (s : B) (hs : s ∈ (ch c).X) (p : (ℂ × ℂ) × ℂ)
      (hp : p ∈ h1SymbolCone (ch c).V) :
      ∃ e : H1RootGermV1 (O s) (x s) c.1 p ≃ ℂ,
        ∀ v : H1RootGermRepV1 (O s) (x s) c.1 p,
          e (Quot.mk _ v) = opModPrincipal 0 ((ch c).standard s v.rep.val) p.1 p.2 := by
    obtain ⟨_, _, _, _, _, hSt⟩ := (ch c).straightening s hs
    exact model_from_straightening hInvert hModel
      (χ.UOp_sector s ((ch c).X_subset hs)) (χ.locally_standard s ((ch c).X_subset hs)) hSt p hp
  let line (c : α) : H1SlitProjectiveGermLineV1 O x c.1 (ch c).X (ch c).V (ch c).standard :=
    { frame := family_frame χ (ch c)
      model := fun s hs p hp => (hModelEx c s hs p hp).choose
      model_reads := fun s hs p hp v _ => (hModelEx c s hs p hp).choose_spec v }
  have hReadEq (c : α) (s : B) (hs : s ∈ (ch c).X) (p : (ℂ × ℂ) × ℂ)
      (hp : p ∈ h1SymbolCone (ch c).V) (v : H1RootGermRepV1 (O s) (x s) c.1 p) :
      h1GermAngularReadV1 (line c) s hs p hp (Quot.mk _ v) =
        χ.symbol s c.1 p.1 v.rep.val := by
    obtain ⟨_, _, _, _, _, hSt⟩ := (ch c).straightening s hs
    have hModEq : (line c).model s hs p hp (Quot.mk _ v) =
        opModPrincipal 0 ((ch c).standard s v.rep.val) p.1 p.2 :=
      (hModelEx c s hs p hp).choose_spec v
    have hFrame : (line c).frame.line (s, h1ProjectiveAngleV1 p)
        ((line c).model s hs p hp (Quot.mk _ v)) =
        (ch c).unit (s, h1ProjectiveAngleV1 p) *
          opModPrincipal 0 ((ch c).standard s v.rep.val) p.1 p.2 := by
      rw [hModEq]
      exact family_frame_reads χ (ch c) hs hp.1 _
    have hRad : opModPrincipal 0 ((ch c).standard s v.rep.val) p.1 p.2 =
        opModPrincipal 0 ((ch c).standard s v.rep.val) p.1 1 :=
      principal_radial_one (χ.locally_standard s ((ch c).X_subset hs)) hSt p hp v
    let v₁ : H1RootGermRepV1 (O s) (x s) c.1 (p.1, 1) :=
      ⟨v.U, v.W, v.lift, radial_mem v.lift v.at_point one_ne_zero, v.rep⟩
    have hSym := (ch c).symbol_reads s hs p.1 hp.1 v₁
    change (line c).frame.line (s, h1ProjectiveAngleV1 p)
      ((line c).model s hs p hp (Quot.mk _ v)) = χ.symbol s c.1 p.1 v₁.rep.val
    rw [hFrame, hRad, hSym]
    rfl
  let rootCore (c : α) : Set (B × H3ModQ) := K c.1 ∩ closedBox c.1 c.2.1
  have hCoreSub (c : α) : rootCore c ⊆ K c.1 ∩ ((ch c).X ×ˢ (ch c).V) :=
    inter_subset_inter_right (K c.1) (prod_mono (hCB₁ c.1 c.2.1) (hCB₂ c.1 c.2.1))
  have hCoreCompact (c : α) : IsCompact (rootCore c) :=
    (χ.core_compact c.1).inter_right (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
  have hCoreCov (i : ι) (p : B × H3ModQ) (hp : p ∈ K i) :
      ∃ c : α, c.1 = i ∧ p ∈ rootCore c := by
    have hU := hF i hp
    rw [mem_iUnion₂] at hU
    obtain ⟨q, hqF, hqBox⟩ := hU
    exact ⟨⟨i, ⟨q, hqF⟩⟩, rfl, hp,
      Metric.ball_subset_closedBall hqBox.1, Metric.ball_subset_closedBall hqBox.2⟩
  let A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x (fun s i q => (s, q) ∈ K i) :=
    { index := fun c => c.1
      X := fun c => (ch c).X
      V := fun c => (ch c).V
      open_base := fun c => (ch c).X_open
      open_angle := fun c => (ch c).V_open
      standard := fun c => (ch c).standard
      line := line
      lift := fun c s hs => by
        obtain ⟨_, _, _, _, _, hSt⟩ := (ch c).straightening s hs
        exact ⟨(O s).UOp c.1, lift_from_straightening
          (χ.UOp_open s ((ch c).X_subset hs) c.1) (χ.UOp_conic s ((ch c).X_subset hs) c.1)
          (χ.locally_standard s ((ch c).X_subset hs)) hSt⟩
      cover := fun s i q hq => by
        obtain ⟨c, hci, hcCore⟩ := hCoreCov i (s, q) hq
        have hIn := (hCoreSub c hcCore).2
        exact ⟨c, hci, hIn.1, hIn.2⟩
      flat := flat
      flat_iso := fun s hs => by
        obtain ⟨c, hsc⟩ := hs
        exact hFlatIso.1 s ((ch c).X_subset hsc)
      square := by
        intro a b s hs p hp σ τ qa qb qb' _ _
        have hsP : s ∈ P := (ch a).X_subset hs.1
        obtain ⟨hSqId, hTot⟩ := χ.root_square_id s hsP a.1 b.1 p hp
        have hEdge := χ.square_edge s hsP a.1 b.1 p hp
        refine ⟨hSqId, ?_, ?_, hTot⟩
        · change (O s).rootSquareId a.1 b.1 (x s) σ.1 σ.2 p.1 * (χ.square s a.1 qa : ℂ) =
            h1RootRelJacV1 σ τ p.1 * (χ.square s b.1 qb' : ℂ)
          rw [← hSqId, mul_comm]
          exact hEdge
        · change (O s).baseCanonFactor a.1 b.1 (x s) *
            ((O s).baseCanonFactor χ.baseChart a.1 (x s) * (χ.baseCoordinate s : ℂ)) =
            (O s).baseCanonFactor χ.baseChart b.1 (x s) * (χ.baseCoordinate s : ℂ)
          rw [← mul_assoc, mul_comm ((O s).baseCanonFactor a.1 b.1 (x s)),
            χ.baseCanon_cocycle χ.baseChart a.1 b.1 s hsP]
      angular := by
        intro a b s hsa hsb Ua Ub Wa Wb hOv La Lb _ _ pa pb hAng ha hb ra rb v hv
        rw [hReadEq a s hsa pa ra ⟨Ua, Wa, La, ha, ⟨(O s).tauMod (x s) a.1 b.1 v.val, hv⟩⟩,
          hReadEq b s hsb pb rb ⟨Ub, Wb, Lb, hb, v⟩]
        have hpa1 : (pa.1, (1 : ℂ)) ∈ Wa := radial_mem La ha one_ne_zero
        have hEdge := χ.symbol_edge s ((ch a).X_subset hsa) a.1 b.1 Wb Wa hOv pa.1 hpa1 v hv
        simpa only [hAng] using hEdge }
  -- Local inverse-calibrated unit generators and uniform margins on `rootCore`.
  let localGen (c : α) (s : B) : OpModSec := unitGen (ch c) s
  have hGenProps (c : α) := unitGen_props χ (ch c)
  have hChartMargins (c : α) :
      ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
        ∀ p ∈ rootCore c,
          let C := (A.line c).frame
          lo ≤ ‖C.line p 1‖ ∧ ‖C.line p 1‖ ≤ hi ∧
          lo ≤ ‖C.relativeSquare p‖ ∧ ‖C.relativeSquare p‖ ≤ hi ∧
          lo ≤ ‖C.baseFrame p.1‖ ∧ ‖C.baseFrame p.1‖ ≤ hi := by
    have hSub : rootCore c ⊆ (ch c).X ×ˢ (ch c).V := (hCoreSub c).trans inter_subset_right
    obtain ⟨lo1, hi1, hlo1, hle1, hbd1⟩ := compact_nonzero_bounds (hCoreCompact c)
      ((A.line c).frame.line_analytic.continuousOn.mono hSub)
      (fun p hp => by
        have hEq := family_frame_reads χ (ch c) (hSub hp).1 (hSub hp).2 1
        rw [mul_one] at hEq
        change (family_frame χ (ch c)).line (p.1, p.2) 1 ≠ 0
        rw [hEq]
        exact (ch c).unit_ne p (hSub hp))
    obtain ⟨lo2, hi2, hlo2, _, hbd2⟩ := compact_nonzero_bounds (hCoreCompact c)
      ((A.line c).frame.relativeSquare_analytic.continuousOn.mono hSub)
      (fun p hp => (A.line c).frame.relativeSquare_ne p (hSub hp))
    obtain ⟨lo3, hi3, hlo3, _, hbd3⟩ := compact_nonzero_bounds (hCoreCompact c)
      ((A.line c).frame.baseFrame_analytic.continuousOn.comp continuous_fst.continuousOn
        (fun p hp => (hSub hp).1))
      (fun p hp => (A.line c).frame.baseFrame_ne p.1 (hSub hp).1)
    refine ⟨min lo1 (min lo2 lo3), max hi1 (max hi2 hi3),
      lt_min hlo1 (lt_min hlo2 hlo3),
      (min_le_left _ _).trans (hle1.trans (le_max_left _ _)), fun p hp => ?_⟩
    refine ⟨(min_le_left _ _).trans (hbd1 p hp).1, (hbd1 p hp).2.trans (le_max_left _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans (hbd2 p hp).1,
      (hbd2 p hp).2.trans ((le_max_left _ _).trans (le_max_right _ _)),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (hbd3 p hp).1,
      (hbd3 p hp).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hMargins : ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ c p, p ∈ rootCore c →
        let C := (A.line c).frame
        lo ≤ ‖C.line p 1‖ ∧ ‖C.line p 1‖ ≤ hi ∧
        lo ≤ ‖C.relativeSquare p‖ ∧ ‖C.relativeSquare p‖ ≤ hi ∧
        lo ≤ ‖C.baseFrame p.1‖ ∧ ‖C.baseFrame p.1‖ ≤ hi := by
    let loC (c : α) : ℝ := (hChartMargins c).choose
    let hiC (c : α) : ℝ := (hChartMargins c).choose_spec.choose
    have hloC (c : α) : 0 < loC c := (hChartMargins c).choose_spec.choose_spec.1
    have hbdC (c : α) := (hChartMargins c).choose_spec.choose_spec.2.2
    obtain ⟨lo, hi, hlo, hlohi, hAll⟩ := finset_combine_bounds loC hiC hloC Finset.univ
    refine ⟨lo, hi, hlo, hlohi, fun c p hp => ?_⟩
    have hc := hAll c (Finset.mem_univ c)
    have hcp := hbdC c p hp
    exact ⟨hc.1.trans hcp.1, hcp.2.1.trans hc.2,
      hc.1.trans hcp.2.2.1, hcp.2.2.2.1.trans hc.2,
      hc.1.trans hcp.2.2.2.2.1, hcp.2.2.2.2.2.trans hc.2⟩
  refine ⟨anchor, α, instFin, A, rootCore, localGen, hAnchor,
    fun c => (ch c).X_subset, hCoreCompact, hCoreSub, hCoreCov, ?_,
    fun c => (hGenProps c).1, fun c => (hGenProps c).2.1,
    fun c => (hGenProps c).2.2.1, fun c => (hGenProps c).2.2.2,
    hMargins, hFlatIso, hFlatAt, ?_, ?_, ?_⟩
  · intro c s hs
    obtain ⟨q, rZ, rTh, phase, straight, hSt⟩ := (ch c).straightening s hs
    exact ⟨q, rZ, rTh, phase, straight, (ch c).inverse s, hSt⟩
  · intro c s hs p hp v
    refine Quot.inductionOn v fun r => ?_
    obtain ⟨h1, hEq⟩ := hAnchor s c.1 p hp.2 r
    rw [hEq, hReadEq c s hs p hp r,
      hReadEq c s hs (p.1, 1) ⟨hp.1, one_ne_zero⟩ ⟨r.U, r.W, r.lift, h1, r.rep⟩]
  · intro c s hs p hp v
    exact ⟨hReadEq c s hs p hp v, rfl, rfl⟩
  · intro c s hs I z _ _ p hp v
    change h1GermAngularReadV1 (line c) s hs p hp (Quot.mk _ v) *
      h1ProjectiveFlatReadV1 (flat s) I z = _
    rw [hReadEq c s hs p hp v]

end ProjectiveTwistorEinsteinGerms.Cards

end
