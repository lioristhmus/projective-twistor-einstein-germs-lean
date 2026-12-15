module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_constant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_generator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_momentum_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_leading_v1
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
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

private theorem chosen_contact_scale (y : P9Pt) (s t : ℂ) :
    ((f1ContactToPhase y s).1, t • (f1ContactToPhase y s).2) = f1ContactToPhase y (t * s) := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [f1ContactToPhase]; all_goals ring

private theorem h4c2_opModIsAnalytic_drop {W : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec}
    (hm : opModIsAnalytic 0 W m) (h0 : ∀ pt ∈ W, m 0 pt.1 pt.2 = 0) :
    opModIsAnalytic (-1) W m := by
  refine ⟨fun d hd pt hpt => ?_, hm.2.1, hm.2.2.1, hm.2.2.2.1, ?_, ?_⟩
  · by_cases hd0 : d = 0
    · subst hd0; exact h0 pt hpt
    · exact hm.1 d (by omega) pt hpt
  · intro r
    have heq : h3ModPiece (opModToH3Form (-1) m) r = h3ModPiece (opModToH3Form 0 m) (r + 1) := by
      funext qt; simp only [h3ModPiece, opModToH3Form]; congr 1; omega
    have hdeg : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
    rw [heq, hdeg]
    exact hm.2.2.2.2.1 (r + 1)
  · intro K hKc hKsub
    obtain ⟨M, A, hM, hA, hG⟩ := hm.2.2.2.2.2 K hKc hKsub
    refine ⟨2 * M * A, 2 * A, by positivity, by positivity, fun r qt hqt => ?_⟩
    have heq : opModToH3Form (-1) m r qt.1 qt.2 = opModToH3Form 0 m (r + 1) qt.1 qt.2 := by
      simp only [opModToH3Form]; congr 1; omega
    rw [heq]
    have h1 := hG (r + 1) qt hqt
    have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      have : r + 1 ≤ 2 ^ (r + 1) := le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    calc ‖opModToH3Form 0 m (r + 1) qt.1 qt.2‖
        ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
      _ = M * A ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
      _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by
          gcongr
      _ = 2 * M * A * (2 * A) ^ r * (r.factorial : ℝ) := by
          rw [pow_succ, pow_succ, mul_pow]; ring

private lemma h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma h4c2_h3Act_eq_g1Act : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act, g1Act, h1, h2, h3, h4]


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


private lemma h4c2_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by rw [h4c2_opModToH3Set_eq]; exact hWo.preimage h4c2_h3ToOpPt.continuous,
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


theorem S_h_1_chosen_straightening_constant_v1_v1
    (hPhase : T_h_1_chosen_straightening_phase_v1)
    (hOp : T_h_1_chosen_straightening_operator_v1)
    (hGenerator : T_h_1_chosen_straightening_generator_v1)
    (hMomentum : T_h_1_chosen_straightening_momentum_v1)
    (hLeading : T_h_1_chosen_straightening_leading_v1) : T_h_1_chosen_straightening_constant_v1 := by
  intro ι O x i q0 Vs Vt rs rθs rt rθt phiS phiT stS stT isoS isoSInv isoT isoTInv
    hStd hS hT S T hUS s t q0v e g
  have hqS : q0v ∈ Vs := hS.2.2.1
  have hqT : q0v ∈ Vt := hT.2.2.1
  let Ds := h3Tube Vs rs rθs ∩ phiS ⁻¹' T.U
  let Dt := h3Tube Vt rt rθt ∩ phiT ⁻¹' S.U
  let Φ := fun p => S.inv (phiT p)
  let ψ := fun p => stT (s.inv p)
  obtain ⟨hDso, hDto, hDsc, hDtc, hΦmap, _, _, _, _, _, _, _, _, _, hAxis, hSmallT⟩ :=
    hPhase i q0 Vs Vt rs rθs rt rθt phiS phiT stS stT isoS isoSInv isoT isoTInv hS hT S T
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSmallS⟩ :=
    hPhase i q0 Vt Vs rt rθt rs rθs phiT phiS stT stS isoT isoTInv isoS isoSInv hT hS T S
  obtain ⟨rS, hrS, hballS, hTubeS⟩ := hSmallS q0v ⟨hqS, hqT⟩
  obtain ⟨rT, hrT, hballT, hTubeT⟩ := hSmallT q0v ⟨hqT, hqS⟩
  have hrs : 0 < rs := hS.2.2.2.1
  have hrθs : 0 < rθs := hS.2.2.2.2.1
  have hrt : 0 < rt := hT.2.2.2.1
  have hrθt : 0 < rθt := hT.2.2.2.2.1
  let r := min (min rS rT) (min (min rs rθs) (min rt rθt))
  have hSmall_le_S : r ≤ rS := (min_le_left _ _).trans (min_le_left _ _)
  have hSmall_le_T : r ≤ rT := (min_le_left _ _).trans (min_le_right _ _)
  have hRs : r ≤ rs := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hRθs : r ≤ rθs := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hRt : r ≤ rt := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRθt : r ≤ rθt := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let V := Metric.ball q0v r
  let W := h1SymbolCone V
  let U := S.U ∩ T.U
  have hr : 0 < r := lt_min (lt_min hrS hrT) (lt_min (lt_min hrs hrθs) (lt_min hrt hrθt))
  have hV : IsOpen V := Metric.isOpen_ball
  have hVpc : IsPreconnected V := (convex_ball _ _).isPreconnected
  have hV0 : q0v ∈ V := Metric.mem_ball_self hr
  have hVs : V ⊆ Vs := fun _ hq => (hballS (Metric.ball_subset_ball hSmall_le_S hq)).1
  have hVt : V ⊆ Vt := fun _ hq => (hballT (Metric.ball_subset_ball hSmall_le_T hq)).1
  have hTs : h3Tube V r r ⊆ Ds := fun p hp => hTubeS
    ⟨hp.1, Metric.ball_subset_ball hSmall_le_S hp.2.1, hp.2.2.1.trans_le hSmall_le_S,
      hp.2.2.2.1.trans_le hSmall_le_S, hp.2.2.2.2.trans_le hSmall_le_S⟩
  have hTt : h3Tube V r r ⊆ Dt := fun p hp => hTubeT
    ⟨hp.1, Metric.ball_subset_ball hSmall_le_T hp.2.1, hp.2.2.1.trans_le hSmall_le_T,
      hp.2.2.2.1.trans_le hSmall_le_T, hp.2.2.2.2.trans_le hSmall_le_T⟩
  have hSubS : h3Tube V r r ⊆ h3Tube Vs rs rθs := hTs.trans inter_subset_left
  have hSubT : h3Tube V r r ⊆ h3Tube Vt rt rθt := hTt.trans inter_subset_left
  have hUs : IsOpen U := S.open_U.inter T.open_U
  have hUc : f1IsConic U := fun p hp c hc => ⟨S.conic_U p hp.1 c hc, T.conic_U p hp.2 c hc⟩
  have hMapsS : Set.MapsTo phiS (h3Tube V r r) U := fun p hp => ⟨S.into_U (hSubS hp), (hTs hp).2⟩
  have hMapsT : Set.MapsTo phiT (h3Tube V r r) U := fun p hp => ⟨(hTt hp).2, T.into_U (hSubT hp)⟩
  have hSD := hS
  have hTD := hT
  obtain ⟨_, _, _, _, _, hDomS, _, _, _, _, hAxisS, _, hIsoS⟩ := hSD
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hIsoT⟩ := hTD
  have hWS : W ⊆ O.modDom x i := fun _ hp => hDomS _ (hVs hp.1) _ hp.2
  have hWo : IsOpen W := h4c2_isOpen_opCone hV
  have hWc : ∀ p ∈ W, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W :=
    fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
  have hLift : OpModDomLiftsInto O x i U W := by
    refine ⟨hUs, hUc, inter_subset_left.trans hUS, hWo, hWc, hWS, ?_⟩
    intro p hp
    let q : H3ModQ := ![p.1.1, p.1.2]
    have hchart := ((hStd.2.1 i p.1 p.2).mp (hWS hp)).2
    refine ⟨hchart, ?_⟩
    have hz := chosen_axis_mem hp.1 hr hr hp.2
    obtain ⟨u, hu, heq⟩ := hAxisS (h1ChosenStraighteningAxisV1 q p.2)
      ⟨hSubS hz.1, hz.2⟩
    have hy := hMapsS hz.1
    rw [heq] at hy
    have hScale := hUc _ hy (p.2 / u) (div_ne_zero hp.2 hu)
    rw [chosen_contact_scale, div_mul_cancel₀ _ hu] at hScale
    exact hScale
  have hOps := (hOp S T s t).1
  have hTo := chosen_isOpen_h3Tube hV r r
  have hTc := chosen_isConic_h3Tube V r r
  have hΦsmall : Set.MapsTo Φ (h3Tube V r r) Ds := fun _ hp => hΦmap (hTt hp)
  have hLocal := hOps Ds (h3Tube V r r) hDso hDsc (fun _ hp => hp) hTo hTc hTt hΦsmall
  obtain ⟨hB, hC, hCoord, hComm⟩ := hMomentum Ds V r r Φ ψ hDso hDsc hV hr hr hΦsmall hLocal
    (fun q hq t ht => ⟨_, ((hAxis q ⟨hVt hq, hVs hq⟩).2 t ht).2⟩)
  obtain ⟨he, hg, hAnnih⟩ := hGenerator i q0 Vs Vt rs rθs rt rθt phiS phiT stS stT isoS isoSInv isoT isoTInv
    hStd hS hT S s V U r r r r hV hVs hVt hUs hUc inter_subset_left hr hRs hr hRθs hr hRt hr hRθt
    hMapsS hMapsT hLift
  have hEta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q := funext fun i => by fin_cases i <;> rfl
  have hDomEq : opModToH3Set W = g1ConeDom V := by
    ext p
    change ((![p.1 0, p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0) ↔ (p.1 ∈ V ∧ p.2 ≠ 0)
    rw [hEta]
  have hgA : g1ModIsAnalytic 0 (g1ConeDom V) (opModToH3Form 0 g) := by
    rw [← hDomEq]
    exact hg.2
  have hKill (k : Fin 2) : g1ModEqOn (g1ConeDom V)
      (g1Act 1 (ψ (g1OpDq k)) (opModToH3Form 0 g)) g1ModZero := by
    intro r' p hp
    have hW : ((p.1 0, p.1 1), p.2) ∈ W := by
      exact ⟨by rw [hEta]; exact hp.1, hp.2⟩
    have h := (hAnnih k).2.2.2 (1 - (r' : ℤ)) ((p.1 0, p.1 1), p.2) hW
    have hi : (1 - (r' : ℤ)) ≤ 1 := by omega
    simpa [opStdModAct, opModOfH3Form, h4c2_h3Act_eq_g1Act, g1ModZero,
      hi, hEta, sub_sub_cancel] using h
  have hConst := (hLeading V r r (fun k => ψ (g1OpDq k)) (fun j => ψ (f1ZCoordY j.succ))
    (opModToH3Form 0 g) hV hVpc hr hr hgA hB hC hCoord hKill hComm).2
  let c := opModPrincipal 0 g q0 1
  have hSame : ∀ p ∈ W, opModPrincipal 0 g p.1 p.2 = c := by
    intro p hp
    exact hConst (![p.1.1, p.1.2], p.2) hp (q0v, 1) ⟨hV0, one_ne_zero⟩
  refine ⟨r, hr, hRs, hRθs, hRt, hRθt, fun _ hq => ⟨hVs hq, hVt hq⟩, hTs, hTt,
    hMapsS, hMapsT, hLift, he, hg, c, ?_, hSame⟩
  intro hc
  have hDrop : opModIsAnalytic (-1) W g := h4c2_opModIsAnalytic_drop hg fun p hp => (hSame p hp).trans hc
  have hWsEq : W = {p ∈ O.modDom x i | (![p.1.1, p.1.2] : H3ModQ) ∈ V} := by
    ext p
    constructor
    · intro hp
      exact ⟨hWS hp, hp.1⟩
    · rintro ⟨hp, hq⟩
      exact ⟨hq, ((hStd.1 i).2 p hp).1⟩
  have hs := hIsoS V hV hVs
  have ht := hIsoT V hV hVt
  rw [← hWsEq] at hs ht
  have hNeg := (ht.2.2.2.1 (-1) g hDrop).2
  have hPneg := (hs.2.2.2.1 (-1) (isoTInv g) hNeg).1
  have hLin := (ht.2.2.2.2.1 0 e he).1
  have hTar0 := (ht.2.2.2.1 0 g hg).2
  have hSAgreement := (hs.1 0 (isoTInv g) e hTar0 he hLin).1
  have hgen := h4c2_opModGen0_analytic (W := W) hWo hWc
  have hSGen := (hs.2.2.2.2.1 0 opModGen0 hgen).2
  have hp : (q0, (1 : ℂ)) ∈ W := ⟨hV0, one_ne_zero⟩
  have hzer := hPneg.1 0 (by decide) (q0, 1) hp
  have hone := (hSAgreement 0 (q0, 1) hp).trans (hSGen 0 (q0, 1) hp)
  rw [hzer] at hone
  simp [opModGen0] at hone

end ProjectiveTwistorEinsteinGerms.Cards

end
