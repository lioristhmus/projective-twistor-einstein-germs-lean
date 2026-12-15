module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_overlap_tau_root_ratio_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_overlap_standard_tau_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b1_faithfulness_and_biholo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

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

private theorem chosen_contact_scale (y : P9Pt) (s t : ℂ) :
    ((f1ContactToPhase y s).1, t • (f1ContactToPhase y s).2) = f1ContactToPhase y (t * s) := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [f1ContactToPhase]; all_goals ring

private theorem h4c2_principal_lift_scale {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (y : P9Pt) {t s : ℂ} (ht : t ≠ 0) (hs : s ≠ 0)
    (h : f1ContactToPhase y t ∈ U) :
    f1Principal 0 P (f1ContactToPhase y s) = f1Principal 0 P (f1ContactToPhase y t) := by
  have hhom : f1IsHomog 0 U (f1Principal 0 P) := by
    intro q hq c hc
    simpa only [f1Principal, f1Piece, f1ToDrop, Nat.cast_zero, sub_zero] using
      (hP.2.2.2.1 0).2 q hq c hc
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

private lemma h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem chosen_small_tube {D : Set F1PhasePt} {V : Set H3ModQ}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hVo : IsOpen V) {q : H3ModQ}
    (hVq : q ∈ V) (hq : h1ChosenStraighteningAxisV1 q 1 ∈ D) :
    ∃ r > 0, Metric.ball q r ⊆ V ∧ h3Tube (Metric.ball q r) r r ⊆ D := by
  obtain ⟨rD, hrD, hD⟩ := Metric.isOpen_iff.mp hDo _ hq
  obtain ⟨rV, hrV, hV⟩ := Metric.isOpen_iff.mp hVo _ hVq
  let r := min rD rV
  have hr : 0 < r := lt_min hrD hrV
  refine ⟨r, hr, (Metric.ball_subset_ball (min_le_right _ _)).trans hV, ?_⟩
  intro p hp
  have hdist : dist (p.1, (p.2 0)⁻¹ • p.2) (h1ChosenStraighteningAxisV1 q 1) < rD := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simpa [h1ChosenStraighteningAxisV1] using hp.2.2.1.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 0).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 1).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simp [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.1, hrD]
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.1.trans_le (min_le_left _ _)
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.2.trans_le (min_le_left _ _)
  have hnorm := hD hdist
  have hscaled := hDc _ hnorm (p.2 0) hp.1
  change (p.1, p.2 0 • ((p.2 0)⁻¹ • p.2)) ∈ D at hscaled
  rwa [smul_smul, mul_inv_cancel₀ hp.1, one_smul] at hscaled

private theorem fixed_root_read
    (hG : T_g_1_local_model_v1) (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {q0 : ℂ × ℂ} {V : Set H3ModQ} {rZ rθ : ℝ}
    {phase : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hChosen : H1ChosenStraighteningV1 O x i q0 V rZ rθ phase st iso isoInv)
    (S : H1ChosenStraighteningPhaseInverseV1 V rZ rθ phase)
    (s : H1ChosenStraighteningOperatorInverseV1 S st)
    (hLift : OpModDomLiftsInto O x i S.U (h1SymbolCone V))
    (K : H1GradedRootCalibrationV1 O) (hx : x ∈ K.base)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V)
    (v : H1SymbolSection (h1SymbolCone V))
    (he : opModIsAnalytic 0 (h1SymbolCone V) (isoInv opModGen0)) :
    let B := K.chart x hx i S.U (h1SymbolCone V) p hLift hp
    B.rootRead (Quot.mk _ v) =
      B.rootRead (Quot.mk _ ⟨isoInv opModGen0, he⟩) * opModPrincipal 0 (iso v.val) p.1 p.2 := by
  intro B
  let W := h1SymbolCone V
  let e0 := isoInv opModGen0
  let e : H1SymbolSection W := ⟨e0, he⟩
  obtain ⟨hV, _, _, hrZ, hrθ, hDom, _, _, _, _, hAxis, _, hChart⟩ := hChosen
  have hIso := hChart V hV (fun _ h => h)
  rw [← chosen_cone_module_eq hStd hDom] at hIso
  have hTubeO := chosen_isOpen_h3Tube hV rZ rθ
  have hTubeC := chosen_isConic_h3Tube V rZ rθ
  have hOne := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hTubeO hTubeC).1
  have hGen := h4c2_opModGen0_analytic hLift.2.2.2.1 hLift.2.2.2.2.1
  have hv := v.property
  have hFormat := (hIso.2.2.2.1 0 v.val hv).1
  let Q := g1FormToSym 0 (opModToH3Form 0 (iso v.val))
  obtain ⟨hQA, hQgen⟩ := chosen_lift_act hG hV hrZ hrθ hOne hFormat
  let R := s.inv Q
  let y := O.modAct x i R e0
  have hBack := s.backward _ _ hTubeO hTubeC (fun _ h => h)
    S.open_U S.conic_U (fun _ h => h) S.into_tube
  have hRA := (hBack.2.2.2.2.1 0 Q hQA).1
  have hQinv := s.right_inv _ hTubeO hTubeC (fun _ h => h) 0 Q hQA
  have heInv := (hIso.2.2.2.2.1 0 opModGen0 hGen).2
  have hy : opModIsAnalytic 0 W y := by
    simpa using hStd.2.2.2.2.2.1 i S.U W 0 0 R e0 hLift hRA he
  have hySemi := hIso.2.2.2.2.2 S.U rZ rθ hrZ le_rfl hrθ le_rfl S.open_U S.conic_U
    hLift.2.2.1 S.into_U 0 0 R e0 hRA he
  have hCong := chosen_mod_sym_congr (m := 0) (d := 0) hG hV hrZ hrθ hQinv heInv
  have hWhole : opModEqOn W (iso y) (iso v.val) := fun k z hz =>
    (hySemi k z hz).trans ((hCong k z hz).trans (hQgen k z hz))
  have hInverse := (hIso.1 0 _ _ (hIso.2.2.2.1 0 y hy).1 hFormat hWhole).2
  have hy_eq : opModEqOn W y v.val := fun k z hz =>
    ((hIso.2.2.2.2.1 0 y hy).1 k z hz).symm.trans
      ((hInverse k z hz).trans ((hIso.2.2.2.2.1 0 v.val hv).1 k z hz))
  let q : H3ModQ := ![p.1.1, p.1.2]
  let a := h1ChosenStraighteningAxisV1 q 1
  have ha := chosen_axis_mem hp.1 hrZ hrθ (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨u, hun, hAxisEq⟩ := hAxis a ha
  have hIn := S.into_U ha.1
  have hPr : f1Principal 0 R (h1SymbolSkyLift O x i p) = opModPrincipal 0 (iso v.val) p.1 p.2 := by
    let z := atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 p.1) i
    have hAxisLift : phase a = f1ContactToPhase z u := hAxisEq
    rw [hAxisLift] at hIn
    have hPull := (hBack.2.2.2.2.1 0 Q hQA).2 (phase a) (S.into_U ha.1)
    have hInv := S.left_inv a ha.1
    calc
      f1Principal 0 R (h1SymbolSkyLift O x i p) = f1Principal 0 R (phase a) := by
        rw [hAxisLift]
        exact h4c2_principal_lift_scale hRA z hun hp.2 hIn
      _ = f1Principal 0 Q a := hPull.trans (congrArg (f1Principal 0 Q) hInv)
      _ = opModPrincipal 0 (iso v.val) p.1 1 := chosen_lift_principal _ _ _
      _ = opModPrincipal 0 (iso v.val) p.1 p.2 := chosen_mod_principal_scale hFormat hp hp.2 one_ne_zero
  let b := f1Principal 0 R (h1SymbolSkyLift O x i p)
  let z : H1SymbolSection W := ⟨opModSmul 0 e0, h4c2_opModIsAnalytic_smul 0 he⟩
  let w : H1SymbolSection W := ⟨opModSmul b e0, h4c2_opModIsAnalytic_smul b he⟩
  have hBal : Quot.mk (H1SymbolFiberRel O x i S.U W p) v = Quot.mk _ w := by
    apply Quot.sound (H1SymbolFiberRel.balance R hRA e z ?_ ?_)
    · intro k pt hpt
      change v.val k pt.1 pt.2 = 0 * e0 k pt.1 pt.2 + y k pt.1 pt.2
      simpa only [zero_mul, zero_add] using (hy_eq k pt hpt).symm
    · intro k pt hpt
      change b * e0 k pt.1 pt.2 = 0 * e0 k pt.1 pt.2 + b * e0 k pt.1 pt.2
      rw [zero_mul, zero_add]
  have heB := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone B.standard.isOpen_base)
    (fun pt hpt => ⟨hpt.2, fun s hs => ⟨hpt.1, mul_ne_zero hs hpt.2⟩⟩)
    B.standard.cone_subset he
  have hMul := B.standard.iso_smul 0 b e0 heB 0 p B.standard.mem_cone
  calc
    _ = B.rootRead (Quot.mk _ w) := congrArg B.rootRead hBal
    _ = B.standardToRoot * opModPrincipal 0 (B.standard.iso w.val) p.1 p.2 := B.reads w
    _ = B.standardToRoot * (b * opModPrincipal 0 (B.standard.iso e.val) p.1 p.2) :=
      congrArg (B.standardToRoot * ·) hMul
    _ = B.rootRead (Quot.mk _ e) * b := by rw [B.reads e]; ring
    _ = _ := congrArg (B.rootRead (Quot.mk _ e) * ·) hPr

private theorem root_unit_from_germ
    (hG : T_g_1_local_model_v1) (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {q0 : ℂ × ℂ} {V : Set H3ModQ} {rZ rθ : ℝ}
    {phase : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hChosen : H1ChosenStraighteningV1 O x i q0 V rZ rθ phase st iso isoInv)
    (S : H1ChosenStraighteningPhaseInverseV1 V rZ rθ phase)
    (s : H1ChosenStraighteningOperatorInverseV1 S st)
    (hLift : OpModDomLiftsInto O x i S.U (h1SymbolCone V))
    (K : H1GradedRootCalibrationV1 O) (hx : x ∈ K.base)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V)
    (he : opModIsAnalytic 0 (h1SymbolCone V) (isoInv opModGen0))
    (hSurj : Function.Surjective (h1RootGermReadV1 K hx i p)) :
    (K.chart x hx i S.U (h1SymbolCone V) p hLift hp).rootRead
      (Quot.mk _ ⟨isoInv opModGen0, he⟩) ≠ 0 := by
  obtain ⟨germ, hgerm⟩ := hSurj 1
  revert hgerm
  refine Quot.inductionOn germ ?_
  intro w hgerm
  change (K.chart x hx i w.U w.W p w.lift w.at_point).rootRead (Quot.mk _ w.rep) = 1 at hgerm
  let q : H3ModQ := ![p.1.1, p.1.2]
  let W := h1SymbolCone V
  let D := h3Tube V rZ rθ ∩ phase ⁻¹' w.U
  have hCopy := hChosen
  obtain ⟨hV, _, _, hrZ, hrθ, hDom, hφA, hφInto, hφHom, hφL, hφAxis, hSt, hIso⟩ := hCopy
  have hTubeO := chosen_isOpen_h3Tube hV rZ rθ
  have hTubeC := chosen_isConic_h3Tube V rZ rθ
  have hDo : IsOpen D := hφA.continuousOn.isOpen_inter_preimage hTubeO w.lift.1
  have hDc : f1IsConic D := by
    intro z hz c hc
    refine ⟨hTubeC _ hz.1 c hc, ?_⟩
    change phase (z.1, c • z.2) ∈ w.U
    rw [hφHom z hz.1 c hc]
    exact w.lift.2.1 _ hz.2 c hc
  have hAxis := chosen_axis_mem hp.1 hrZ hrθ (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨t', ht', hφEq⟩ := hφAxis (h1ChosenStraighteningAxisV1 q 1) hAxis
  have hRay : h1ChosenStraighteningAxisV1 q 1 ∈ D := by
    refine ⟨hAxis.1, ?_⟩
    change phase (h1ChosenStraighteningAxisV1 q 1) ∈ w.U
    rw [hφEq]
    have hy := (w.lift.2.2.2.2.2.2 p w.at_point).2
    have h := w.lift.2.1 _ hy (t' / p.2) (div_ne_zero ht' hp.2)
    rw [chosen_contact_scale, div_mul_cancel₀ _ hp.2] at h
    exact h
  obtain ⟨r0, hr0, hB0, hD0⟩ := chosen_small_tube hDo hDc hV hp.1 hRay
  let Wang : Set H3ModQ := {u | ((u 0, u 1), p.2) ∈ w.W}
  have hWC : Continuous (fun u : H3ModQ => ((u 0, u 1), p.2)) :=
    ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const
  have hWO : IsOpen Wang := w.lift.2.2.2.1.preimage hWC
  have hWq : q ∈ Wang := w.at_point
  obtain ⟨rW, hrW, hBW⟩ := Metric.isOpen_iff.mp hWO q hWq
  let r := min (min r0 rW) (min rZ rθ)
  have hr : 0 < r := lt_min (lt_min hr0 hrW) (lt_min hrZ hrθ)
  have hr0_le : r ≤ r0 := (min_le_left _ _).trans (min_le_left _ _)
  have hrW_le : r ≤ rW := (min_le_left _ _).trans (min_le_right _ _)
  have hRZ : r ≤ rZ := (min_le_right _ _).trans (min_le_left _ _)
  have hRθ : r ≤ rθ := (min_le_right _ _).trans (min_le_right _ _)
  let B := Metric.ball q r
  let W' := h1SymbolCone B
  let tube := h3Tube B r r
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBV : B ⊆ V := (Metric.ball_subset_ball hr0_le).trans hB0
  have hTD : tube ⊆ D := fun z hz => hD0
    ⟨hz.1, Metric.ball_subset_ball hr0_le hz.2.1, hz.2.2.1.trans_le hr0_le,
      hz.2.2.2.1.trans_le hr0_le, hz.2.2.2.2.trans_le hr0_le⟩
  have hTV : tube ⊆ h3Tube V rZ rθ := hTD.trans inter_subset_left
  have hTO := chosen_isOpen_h3Tube hBo r r
  have hTC := chosen_isConic_h3Tube B r r
  have hWD : W' ⊆ W := fun _ h => ⟨hBV h.1, h.2⟩
  have hWp : p ∈ W' := ⟨Metric.mem_ball_self hr, hp.2⟩
  have hWW : W' ⊆ w.W := by
    intro y hy
    let u : H3ModQ := ![y.1.1,y.1.2]
    have hW : u ∈ Wang := hBW (Metric.ball_subset_ball hrW_le hy.1)
    have hScale := (w.lift.2.2.2.2.1 ((y.1.1, y.1.2), p.2) hW).2
      (y.2 / p.2) (div_ne_zero hy.2 hp.2)
    rw [div_mul_cancel₀ _ hp.2] at hScale
    exact hScale
  let U' := S.U ∩ S.inv ⁻¹' tube
  have hUo : IsOpen U' := S.analytic.continuousOn.isOpen_inter_preimage S.open_U hTO
  have hUc : f1IsConic U' := by
    intro y hy c hc
    refine ⟨S.conic_U _ hy.1 c hc, ?_⟩
    change S.inv (y.1, c • y.2) ∈ tube
    rw [S.homogeneous _ hy.1 c hc]
    exact hTC _ hy.2 c hc
  have hUsub : U' ⊆ w.U := by
    intro y hy
    rw [← S.right_inv y hy.1]
    exact (hTD hy.2).2
  let S' : H1ChosenStraighteningPhaseInverseV1 B r r phase :=
    ⟨U', S.inv, hUo, hUc, S.analytic.mono inter_subset_left,
      fun z hz => ⟨S.into_U (hTV hz), by change S.inv (phase z) ∈ tube; rw [S.left_inv z (hTV hz)]; exact hz⟩,
      fun _ hy => hy.2, fun z hz => S.left_inv z (hTV hz),
      fun z hz => S.right_inv z hz.1, fun z hz => S.homogeneous z hz.1⟩
  let s' : H1ChosenStraighteningOperatorInverseV1 S' st := {
    inv := s.inv
    forward := fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hMap =>
      s.forward U1 U2 hU1o hU1c (hU1s.trans inter_subset_left) hU2o hU2c (hU2s.trans hTV) hMap
    backward := fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hMap =>
      s.backward U1 U2 hU1o hU1c (hU1s.trans hTV) hU2o hU2c (hU2s.trans inter_subset_left) hMap
    left_inv := fun U1 hU1o hU1c hU1s => s.left_inv U1 hU1o hU1c (hU1s.trans inter_subset_left)
    right_inv := fun U2 hU2o hU2c hU2s => s.right_inv U2 hU2o hU2c (hU2s.trans hTV) }
  have hChosen' : H1ChosenStraighteningV1 O x i p.1 B r r phase st iso isoInv := by
    refine ⟨hBo, (convex_ball q r).isPreconnected, Metric.mem_ball_self hr, hr, hr,
      fun u hu => hDom u (hBV hu), hφA.mono hTV, fun z hz => hφInto (hTV hz),
      fun z hz => hφHom z (hTV hz), fun z hz => hφL z (hTV hz),
      fun z hz => hφAxis z ⟨hTV hz.1, hz.2⟩, ?_, ?_⟩
    · intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hMap
      exact hSt U1 U2 hU1o hU1c hU1s hU2o hU2c (hU2s.trans hTV) hMap
    · intro A hAo hAB
      have hOld := hIso A hAo (hAB.trans hBV)
      refine ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1, ?_⟩
      intro U r1 r2 hr1 hR1 hr2 hR2 hUo hUc hUst hMap
      exact hOld.2.2.2.2.2 U r1 r2 hr1 (hR1.trans hRZ) hr2 (hR2.trans hRθ)
        hUo hUc hUst hMap
  have hW'o : IsOpen W' := h4c2_isOpen_opCone hBo
  have hW'c : ∀ y ∈ W', y.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (y.1, c * y.2) ∈ W' :=
    fun _ h => ⟨h.2, fun c hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
  have hLift' : OpModDomLiftsInto O x i U' W' := by
    refine ⟨hUo, hUc, inter_subset_left.trans hLift.2.2.1, hW'o, hW'c,
      hWD.trans hLift.2.2.2.2.2.1, ?_⟩
    intro y hy
    let k : H3ModQ := ![y.1.1,y.1.2]
    have hChart := (hLift.2.2.2.2.2.2 y (hWD hy)).1
    refine ⟨hChart, ?_⟩
    have h := chosen_axis_mem hy.1 hr hr hy.2
    obtain ⟨u, hu, heq⟩ := hφAxis (h1ChosenStraighteningAxisV1 k y.2) ⟨hTV h.1, h.2⟩
    have hIn := S'.into_U h.1
    rw [heq] at hIn
    have hScale := hUc _ hIn (y.2 / u) (div_ne_zero hy.2 hu)
    rw [chosen_contact_scale, div_mul_cancel₀ _ hu] at hScale
    exact hScale
  have hv' := h4c2_opModIsAnalytic_mono hW'o hW'c hWW w.rep.property
  have he' := h4c2_opModIsAnalytic_mono hW'o hW'c hWD he
  let v' : H1SymbolSection W' := ⟨w.rep.val, hv'⟩
  let e' : H1SymbolSection W' := ⟨isoInv opModGen0, he'⟩
  have hVRead := K.restrict_read x hx i w.U U' w.W W' p w.lift hLift' w.at_point hWp
    hUsub hWW w.rep v' (fun _ _ _ => rfl)
  have heRead := K.restrict_read x hx i S.U U' W W' p hLift hLift' hp hWp
    inter_subset_left hWD ⟨isoInv opModGen0, he⟩ e' (fun _ _ _ => rfl)
  have hFact :
      (K.chart x hx i U' W' p hLift' hWp).rootRead (Quot.mk _ v') =
        (K.chart x hx i U' W' p hLift' hWp).rootRead (Quot.mk _ e') *
          opModPrincipal 0 (iso v'.val) p.1 p.2 :=
    fixed_root_read hG hA hStd hChosen' S' s' hLift' K hx p hWp v' he'
  intro hZero
  have h0 : (K.chart x hx i U' W' p hLift' hWp).rootRead (Quot.mk _ e') = 0 :=
    heRead.symm.trans hZero
  rw [h0, zero_mul] at hFact
  have hImpossible : (1 : ℂ) = 0 := hgerm.symm.trans (hVRead.trans hFact)
  exact one_ne_zero hImpossible

theorem S_h_1_actual_overlap_tau_root_ratio_v1_v1
    (hActual : T_h_1_actual_overlap_standard_tau_v1)
    (hSchur : T_h_4c2b1_faithfulness_and_biholo_v1)
    (hG : T_g_1_local_model_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_1_actual_overlap_tau_root_ratio_v1 := by
  intro ι O x i j q_s q_t V_s V_t rs rθs rt rθt φs φt sts stt isoS isoSInv isoT isoTInv
    hStd hS hT S T s t U_t hUT Ws Wt Φij hLiftS hLiftT hOv hOvInv hOverlap hΦ hφOp ψ P Q J
    hQ hJN hJ
  obtain ⟨hP, τInv, hLeft, hRight, hInvCong, hInvSmul⟩ :=
    hActual i j q_s q_t V_s V_t rs rθs rt rθt φs φt sts stt isoS isoSInv isoT isoTInv
      hStd hS hT S T s t U_t hUT hLiftS hLiftT hOv hOvInv hOverlap hΦ hφOp
  let PInv := fun w => isoS (τInv (isoTInv w))
  have hVs : IsOpen V_s := hS.1
  have hVsc : IsPreconnected V_s := hS.2.1
  have hVsn : V_s.Nonempty := ⟨![q_s.1,q_s.2], hS.2.2.1⟩
  have hrs : 0 < rs := hS.2.2.2.1
  have hrθs : 0 < rθs := hS.2.2.2.2.1
  have hVt : IsOpen V_t := hT.1
  have hS0 : (q_s, (1 : ℂ)) ∈ Ws := ⟨hS.2.2.1, one_ne_zero⟩
  have hT0 : (q_t, (1 : ℂ)) ∈ Wt := ⟨hT.2.2.1, one_ne_zero⟩
  have hGen := h4c2_opModGen0_analytic hLiftS.2.2.2.1 hLiftS.2.2.2.2.1
  have hPGen := hP.2.2.2.1 0 opModGen0 hGen
  have hTop : ∃ p ∈ Wt, opModPrincipal 0 (P opModGen0) p.1 p.2 ≠ 0 := by
    by_contra hNot
    have hZero : ∀ p ∈ Wt, opModPrincipal 0 (P opModGen0) p.1 p.2 = 0 := by
      intro p hp
      by_contra hn
      exact hNot ⟨p, hp, hn⟩
    have hLower := h4c2_opModIsAnalytic_drop hPGen hZero
    have hInvLower := (hRight (-1) (P opModGen0) hLower).1
    have hZeroS := hInvLower.1 0 (by decide) (q_s, 1) hS0
    have hOneS := hLeft 0 opModGen0 hGen 0 (q_s, 1) hS0
    rw [hZeroS] at hOneS
    simp [opModGen0] at hOneS
  obtain ⟨b, hRatio⟩ := hSchur.1.2.1 V_s V_t rs rθs ψ P Q PInv
    hVs hVsc hVsn hVt hrs hrθs hP hQ hLeft hRight hInvCong hInvSmul hTop
  have hb : b ≠ 0 := by
    intro hz
    have h := hRatio 0 opModGen0 hGen 0 (q_t, 1) hT0
    have hQzero : opModPrincipal 0 (Q opModGen0) q_t 1 = 0 := by
      simpa [hz, opModPrincipal, opModSmul] using h
    exact (hJN _ hT0.1) ((hJ (q_t, 1) hT0).symm.trans hQzero)
  have hCompar : ∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt (P v) (opModSmul b⁻¹ (Q v)) := by
    intro d v hv k p hp
    have h := hRatio d v hv k p hp
    change (Q v) k p.1 p.2 = b * (P v) k p.1 p.2 at h
    change (P v) k p.1 p.2 = b⁻¹ * (Q v) k p.1 p.2
    rw [h, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  have hPrincipal (p : (ℂ × ℂ) × ℂ) (hp : p ∈ Wt) :
      opModPrincipal 0 (P opModGen0) p.1 p.2 = b⁻¹ * J ![p.1.1, p.1.2] := by
    have h := hCompar 0 opModGen0 hGen 0 p hp
    change opModPrincipal 0 (P opModGen0) p.1 p.2 = b⁻¹ * opModPrincipal 0 (Q opModGen0) p.1 p.2 at h
    exact h.trans (congrArg (fun z : ℂ => b⁻¹ * z) (hJ p hp))
  refine ⟨b⁻¹, inv_ne_zero hb, hCompar, hPrincipal, ?_⟩
  intro K hx I_t I_s z hIt hIs hSlit p_t p_s ht hs e_t e_s
  have hSC := hS
  have hTC := hT
  obtain ⟨hVoS, _, _, _, _, hDomS, _, _, _, _, _, _, hChartS⟩ := hSC
  obtain ⟨hVoT, _, _, _, _, hDomT, _, hPhiInto, _, _, _, _, hChartT⟩ := hTC
  have hChartS := hChartS V_s hVoS (fun _ h => h)
  have hChartT := hChartT V_t hVoT (fun _ h => h)
  rw [← chosen_cone_module_eq hStd hDomS] at hChartS
  rw [← chosen_cone_module_eq hStd hDomT] at hChartT
  have heS : opModIsAnalytic 0 Ws e_s := (hChartS.2.2.2.1 0 opModGen0 hGen).2
  have hGenT := h4c2_opModGen0_analytic hLiftT.2.2.2.1 hLiftT.2.2.2.2.1
  have heT : opModIsAnalytic 0 Wt e_t := (hChartT.2.2.2.1 0 opModGen0 hGenT).2
  have hStd' := hStd
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hTau, _, _, _, _, _, _, _⟩ := hStd'
  have hTauA := (hTau i j Ws Wt hOv).2.2.2 0 e_s heS
  refine ⟨heT, heS, ?_⟩
  intro readT readS r Jt
  let eT : H1SymbolSection Wt := ⟨e_t, heT⟩
  let vT : H1SymbolSection Wt := ⟨O.tauMod x i j e_s, hTauA⟩
  let d_t := (K.chart x hx i U_t Wt p_t hLiftT ht).rootRead (Quot.mk _ eT)
  let d_s := (K.chart x hx j S.U Ws p_s hLiftS hs).rootRead (Quot.mk _ ⟨e_s, heS⟩)
  have hParentU : T.U ⊆ O.UOp i := by
    intro y hy
    rw [← T.right_inv y hy]
    exact hPhiInto (T.into_tube hy)
  have hParentLift : OpModDomLiftsInto O x i T.U Wt := by
    refine ⟨T.open_U, T.conic_U, hParentU, hLiftT.2.2.2.1, hLiftT.2.2.2.2.1,
      hLiftT.2.2.2.2.2.1, ?_⟩
    intro p hp
    obtain ⟨hChart, hPhase⟩ := hLiftT.2.2.2.2.2.2 p hp
    exact ⟨hChart, hUT hPhase⟩
  have hRead := fixed_root_read hG hA hStd hT T t hParentLift K hx p_t ht vT heT
  have hRestr (w : H1SymbolSection Wt) :=
    K.restrict_read x hx i T.U U_t Wt Wt p_t hParentLift hLiftT ht ht hUT
      (fun _ h => h) w w (fun _ _ _ => rfl)
  have hOverlapRead := K.overlap_read x hx i j I_t I_s z U_t S.U Wt Ws
    hIt hIs hSlit hOv hLiftT hLiftS ht hs ⟨e_s, heS⟩ hTauA
  let g := O.coneLocSys x I_t I_s z
  have hRel : d_t * (b⁻¹ * Jt) = (r * g) * d_s := by
    calc
      _ = d_t * opModPrincipal 0 (P opModGen0) p_t.1 p_t.2 :=
        congrArg (d_t * ·) (hPrincipal p_t ht).symm
      _ = (K.chart x hx i T.U Wt p_t hParentLift ht).rootRead (Quot.mk _ eT) *
          opModPrincipal 0 (P opModGen0) p_t.1 p_t.2 :=
        congrArg (· * opModPrincipal 0 (P opModGen0) p_t.1 p_t.2) (hRestr eT).symm
      _ = (K.chart x hx i T.U Wt p_t hParentLift ht).rootRead (Quot.mk _ vT) := hRead.symm
      _ = (K.chart x hx i U_t Wt p_t hLiftT ht).rootRead (Quot.mk _ vT) := hRestr vT
      _ = _ := hOverlapRead
  refine ⟨hRel, ?_, ?_⟩
  · intro hTsurj hSsurj
    have hTunit := root_unit_from_germ hG hA hStd hT T t hParentLift K hx p_t ht heT hTsurj
    have hSunit := root_unit_from_germ hG hA hStd hS S s hLiftS K hx p_s hs heS hSsurj
    exact ⟨fun hzero => hTunit ((hRestr eT).trans hzero), hSunit⟩
  · intro M hAngles hJSq hRootSq
    let ft := M.flat I_t z
    let fs := M.flat I_s z
    let B_t := K.squareCoord x i p_t.1
    let B_s := K.squareCoord x j p_s.1
    let c := b⁻¹
    have hcn : c ≠ 0 := inv_ne_zero hb
    have hJn : Jt ≠ 0 := hJN _ ht.1
    have hfn : fs ≠ 0 := M.flat_iso.2.1 I_s z hSlit.2
    have hftn : ft ≠ 0 := M.flat_iso.2.1 I_t z hSlit.1
    have hFlat : ft = g * fs := by
      simpa [ft, fs, g, f1TrivialConeLocalSystem] using M.flat_iso.2.2 I_t I_s z hSlit
    have hfnprod : g * fs ≠ 0 := by rwa [← hFlat]
    have hgn : g ≠ 0 := (mul_ne_zero_iff.mp hfnprod).1
    have hFlatRel : (d_t / ft) * (c * Jt) = r * (d_s / fs) := by
      calc
        _ = (d_t * (c * Jt)) / ft := by ring
        _ = ((r * g) * d_s) / ft := by rw [hRel]
        _ = _ := by rw [hFlat]; field_simp [hfn, hgn]
    have hWindow : p_t ∈ opModDomOv O x i j := hOv.2.2.2.2.2.1 ht
    have hSquare : r ^ 2 * B_t = Jt ^ 2 * B_s := by
      rw [hRootSq, hJSq]
      simpa [B_t, B_s, hAngles] using K.square x hx i j p_t.1 p_t.2 hWindow
    have hCancel : ((d_t / ft) ^ 2 * B_t) * c ^ 2 = (d_s / fs) ^ 2 * B_s := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hJn)
      calc
        _ = ((d_t / ft) * (c * Jt)) ^ 2 * B_t := by ring
        _ = (r * (d_s / fs)) ^ 2 * B_t := by rw [hFlatRel]
        _ = (d_s / fs) ^ 2 * (r ^ 2 * B_t) := by ring
        _ = (d_s / fs) ^ 2 * (Jt ^ 2 * B_s) := by rw [hSquare]
        _ = _ := by ring
    exact (eq_div_iff (pow_ne_zero 2 hcn)).2 hCancel

end ProjectiveTwistorEinsteinGerms.Cards

end
