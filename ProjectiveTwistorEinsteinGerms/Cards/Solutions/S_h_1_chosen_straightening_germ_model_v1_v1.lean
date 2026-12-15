module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_germ_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_retained_gr0_cyclic_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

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

private theorem std_drop (P : F1ZSym) (v : OpModSec)
    (q : ℂ × ℂ) (t : ℂ) :
    opModPrincipal 0 (opStdModAct 0 0 P v) q t =
      f1Principal 0 P (h1SymbolAxis ![q.1, q.2]) * opModPrincipal 0 v q t := by
  simp only [opModPrincipal, opStdModAct, opModOfH3Form, add_zero, le_refl, ↓reduceIte,
    sub_self, Int.toNat_zero, h3Act, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, h3SymTaylorCoeff, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero_apply, f1ZPiece,
    Nat.cast_zero, zpow_zero, h3ModIterQ, h3ModPiece, opModToH3Form,
    f1Principal, h1SymbolAxis]

private theorem rp_analytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (hv2 : opModIsAnalytic d W v2) :
    opModIsAnalytic d W (opModAdd v1 v2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hv1.1 k hk pt hpt, hv2.1 k hk pt hpt],
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).add ((hv2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change h3ModPiece (opModToH3Form d v1) r (qt.1, s * qt.2) +
          h3ModPiece (opModToH3Form d v2) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (h3ModPiece (opModToH3Form d v1) r qt +
            h3ModPiece (opModToH3Form d v2) r qt)
        rw [(hv1.2.2.2.2.1 r).2 qt hqt s hs, (hv2.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hv1.2.2.2.2.2 K hKc hKW
      obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hv2.2.2.2.2.2 K hKc hKW
      let A := max A1 A2
      refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      change ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖ ≤ _
      have h1 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _)
      have h2 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _)
      calc ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖
          ≤ ‖opModToH3Form d v1 r qt.1 qt.2‖ + ‖opModToH3Form d v2 r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hbd1 r qt hqt) (hbd2 r qt hqt)
        _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
        _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring⟩
private theorem chosen_restrict_germ
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {q0 : ℂ × ℂ} {V : Set H3ModQ} {rZ rθ : ℝ}
    {phase : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (_hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hChosen : H1ChosenStraighteningV1 O x i q0 V rZ rθ phase st iso isoInv)
    (S : H1ChosenStraighteningPhaseInverseV1 V rZ rθ phase)
    (s : H1ChosenStraighteningOperatorInverseV1 S st)
    (hLift : OpModDomLiftsInto O x i S.U (h1SymbolCone V))
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V)
    (w : H1RootGermRepV1 O x i p) :
    ∃ (B : Set H3ModQ) (r : ℝ)
      (S' : H1ChosenStraighteningPhaseInverseV1 B r r phase)
      (_s' : H1ChosenStraighteningOperatorInverseV1 S' st),
      H1ChosenStraighteningV1 O x i p.1 B r r phase st iso isoInv ∧
      S'.U ⊆ S.U ∧ S'.U ⊆ w.U ∧
      h1SymbolCone B ⊆ h1SymbolCone V ∧ h1SymbolCone B ⊆ w.W ∧
      OpModDomLiftsInto O x i S'.U (h1SymbolCone B) ∧ p ∈ h1SymbolCone B := by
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
  exact ⟨B,r,S',s',hChosen',inter_subset_left,hUsub,hWD,hWW,hLift',hWp⟩

private def chosen_model_chart
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {q₀ : ℂ × ℂ} {V : Set H3ModQ} {rZ rΘ : ℝ}
    {phase : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso inv : OpModSec → OpModSec}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hChosen : H1ChosenStraighteningV1 O x i q₀ V rZ rΘ phase st iso inv)
    (S : H1ChosenStraighteningPhaseInverseV1 V rZ rΘ phase)
    (hL : OpModDomLiftsInto O x i S.U (h1SymbolCone V))
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V) :
    H1SymbolStdChart O x i S.U (h1SymbolCone V) p := by
  obtain ⟨hV,_,_,hrZ,hrΘ,hDom,_,_,_,_,hAxis,hOp,hLoc⟩ := hChosen
  have hLaws := hLoc V hV Subset.rfl
  rw [← chosen_cone_module_eq hStd hDom] at hLaws
  refine ⟨V,rZ,rΘ,phase,st,iso,inv,hV,hrZ,hrΘ,hp,Subset.rfl,S.into_U,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q hq
    simpa [h1SymbolAxis,h1ChosenStraighteningAxisV1,h1SymbolSkyLift,h3BaseQ] using
      hAxis (h1ChosenStraighteningAxisV1 q 1) (chosen_axis_mem hq hrZ hrΘ one_ne_zero)
  · exact hOp S.U _ S.open_U S.conic_U hL.2.2.1
      (chosen_isOpen_h3Tube hV rZ rΘ) (chosen_isConic_h3Tube V rZ rΘ) Subset.rfl S.into_U
  · exact fun d a b ha hb he => (hLaws.1 d a b ha hb he).1
  · exact fun d a b ha hb => (hLaws.2.1 d a b ha hb).1
  · exact fun d c a ha => (hLaws.2.2.1 d c a ha).1
  · exact hLaws.2.2.2.1
  · exact hLaws.2.2.2.2.1
  · exact hLaws.2.2.2.2.2 S.U rZ rΘ hrZ le_rfl hrΘ le_rfl S.open_U S.conic_U hL.2.2.1 S.into_U

private theorem analytic_symbol_mono {U W : Set F1PhasePt} {P : F1ZSym}
    (hWo : IsOpen W) (hWc : f1IsConic W) (hSub : W ⊆ U) (hP : f1ZIsAnalytic 0 U P) :
    f1ZIsAnalytic 0 W P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hSub hq),hWo,hWc,?_,?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hSub,fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩
  · exact fun K hK hKW => hP.2.2.2.2 K hK (hKW.trans hSub)

private theorem model_leading
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {q₀ : ℂ × ℂ} {V : Set H3ModQ} {rZ rΘ : ℝ}
    {phase : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso inv : OpModSec → OpModSec}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hChosen : H1ChosenStraighteningV1 O x i q₀ V rZ rΘ phase st iso inv)
    (S : H1ChosenStraighteningPhaseInverseV1 V rZ rΘ phase)
    (hL : OpModDomLiftsInto O x i S.U (h1SymbolCone V))
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone V)
    (P : F1ZSym) (v : OpModSec) (hP : f1ZIsAnalytic 0 S.U P)
    (hv : opModIsAnalytic 0 (h1SymbolCone V) v) :
    opModPrincipal 0 (iso (O.modAct x i P v)) p.1 p.2 =
      f1Principal 0 P (h1SymbolSkyLift O x i p) * opModPrincipal 0 (iso v) p.1 p.2 := by
  let A := chosen_model_chart hStd hChosen S hL p hp
  have he := A.intertwines 0 0 P v hP hv 0 p hp
  change opModPrincipal 0 (iso (O.modAct x i P v)) p.1 p.2 =
    opModPrincipal 0 (opStdModAct 0 0 (st P) (iso v)) p.1 p.2 at he
  rw [he,std_drop]
  let q : H3ModQ := ![p.1.1,p.1.2]
  have ha := (chosen_axis_mem (q := q) hp.1 A.pos_rZ A.pos_rTheta one_ne_zero).1
  have hPull := (A.straight_local.2.2.2.2.1 0 P hP).2 _ ha
  change f1Principal 0 (st P) (h1SymbolAxis q) = f1Principal 0 P (phase (h1SymbolAxis q)) at hPull
  obtain ⟨a,ha',hAxis⟩ := A.axis_mapsTo q hp.1
  have hAxis' : phase (h1SymbolAxis q) = h1SymbolSkyLift O x i (p.1,a) := by
    change phase (h1SymbolAxis q) = h1SymbolSkyLift O x i ((q 0,q 1),a) at hAxis
    simpa only [q,Matrix.cons_val_zero,Matrix.cons_val_one] using hAxis
  have hLift := (hL.2.2.2.2.2.2 p hp).2
  have hScale := h4c2_principal_lift_scale hP _
    hp.2 ha' hLift
  rw [hPull,hAxis']
  simpa [q, h1SymbolSkyLift] using congrArg (fun b => b * opModPrincipal 0 (iso v) p.1 p.2) hScale

private theorem chosen_fiber_read
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {q₀ : ℂ × ℂ} {V : Set H3ModQ} {rZ rΘ : ℝ}
    {phase : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso inv : OpModSec → OpModSec}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hChosen : H1ChosenStraighteningV1 O x i q₀ V rZ rΘ phase st iso inv)
    (S : H1ChosenStraighteningPhaseInverseV1 V rZ rΘ phase)
    (hL : OpModDomLiftsInto O x i S.U (h1SymbolCone V))
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone V)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} (hU : S.U ⊆ U) (hW : h1SymbolCone V ⊆ W) :
    ∀ {a b : H1SymbolSection W}, H1SymbolFiberRel O x i U W p a b →
      opModPrincipal 0 (iso a.val) p.1 p.2 = opModPrincipal 0 (iso b.val) p.1 p.2 := by
  let A := chosen_model_chart hStd hChosen S hL p hp
  have hMono {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d W v) :
      opModIsAnalytic d (h1SymbolCone V) v :=
    h4c2_opModIsAnalytic_mono hL.2.2.2.1 hL.2.2.2.2.1 hW hv
  intro a b hab
  have haa := hMono a.property
  have hbb := hMono b.property
  cases hab with
  | agree he =>
    exact A.iso_congr 0 _ _ haa hbb (fun k q hq => he k q (hW hq)) 0 p hp
  | lower v hv he =>
    have hv₀ := hMono v.property
    have hv₁ := hMono hv
    have h := A.iso_congr 0 _ _ haa (rp_analytic_add hbb hv₀)
      (fun k q hq => he k q (hW hq)) 0 p hp
    have hsum := A.iso_add 0 _ _ hbb hv₀ 0 p hp
    have hzero := (A.iso_analytic (-1) _ hv₁).1.1 0 (by norm_num) p hp
    change A.iso a.val 0 p.1 p.2 = A.iso b.val 0 p.1 p.2
    exact h.trans (hsum.trans (by simp [opModAdd,hzero]))
  | balance P hP v w ha hb =>
    have hPa := analytic_symbol_mono S.open_U S.conic_U hU hP
    have hv := hMono v.property
    have hw := hMono w.property
    let z := O.modAct x i P v.val
    let c := f1Principal 0 P (h1SymbolSkyLift O x i p)
    have hz : opModIsAnalytic 0 (h1SymbolCone V) z := by
      simpa only [z,add_zero] using hStd.2.2.2.2.2.1 i S.U (h1SymbolCone V) 0 0 P v.val hL hPa hv
    have hc := h4c2_opModIsAnalytic_smul c hv
    have hau := A.iso_congr 0 _ _ haa (rp_analytic_add hw hz)
      (fun k q hq => ha k q (hW hq)) 0 p hp
    have hbu := A.iso_congr 0 _ _ hbb (rp_analytic_add hw hc)
      (fun k q hq => hb k q (hW hq)) 0 p hp
    have hAddA := A.iso_add 0 _ _ hw hz 0 p hp
    have hAddB := A.iso_add 0 _ _ hw hc 0 p hp
    have hLead := model_leading hStd hChosen S hL hp P v.val hPa hv
    have hSmul := A.iso_smul 0 c v.val hv 0 p hp
    change A.iso a.val 0 p.1 p.2 = A.iso b.val 0 p.1 p.2
    rw [hau,hbu,hAddA,hAddB]
    change A.iso w.val 0 p.1 p.2 + A.iso z 0 p.1 p.2 =
      A.iso w.val 0 p.1 p.2 + A.iso (opModSmul c v.val) 0 p.1 p.2
    exact congrArg (fun z => A.iso w.val 0 p.1 p.2 + z) (hLead.trans hSmul.symm)

theorem S_h_1_chosen_straightening_germ_model_v1_v1
    (hCyc : T_h_1_retained_gr0_cyclic_v1) : T_h_1_chosen_straightening_germ_model_v1 := by
  intro ι O x i q₀ V rZ rΘ phase st iso inv hStd hChosen S s hL p hp
  let A := chosen_model_chart hStd hChosen S hL p hp
  let g := inv opModGen0
  have hFull : H1ChosenStraighteningV1 O x i p.1 V rZ rΘ phase st iso inv :=
    ⟨hChosen.1,hChosen.2.1,hp.1,hChosen.2.2.2⟩
  obtain ⟨hg,hUnit,_⟩ := hCyc.1 A S s hFull hStd rfl hL
  have hRel (a b : H1RootGermRepV1 O x i p) (hab : H1RootGermRelV1 a b) :
      opModPrincipal 0 (iso a.rep.val) p.1 p.2 = opModPrincipal 0 (iso b.rep.val) p.1 p.2 := by
    obtain ⟨U,W,hOld,hpW,haU,hbU,haW,hbW,v,w,hv,hw,he⟩ := hab
    let Lrep : H1RootGermRepV1 O x i p := ⟨U,W,hOld,hpW,v⟩
    obtain ⟨B,r,S',_,hChosen',_,hU',_,hW',hL',hp'⟩ :=
      chosen_restrict_germ hStd hChosen S s hL p hp Lrep
    let A' := chosen_model_chart hStd hChosen' S' hL' p hp'
    let read : H1SymbolFiber O x i U W p → ℂ :=
      Quot.lift (fun b => opModPrincipal 0 (iso b.val) p.1 p.2)
        (fun _ _ h => chosen_fiber_read hStd hChosen' S' hL' hp' hU' hW' h)
    have hCmp := congrArg read he
    have hMono {W₀ : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
        (h : opModIsAnalytic 0 W₀ v) (hSub : h1SymbolCone B ⊆ W₀) :
        opModIsAnalytic 0 (h1SymbolCone B) v :=
      h4c2_opModIsAnalytic_mono hL'.2.2.2.1 hL'.2.2.2.2.1 hSub h
    have hva := A'.iso_congr 0 _ _ (hMono a.rep.property (hW'.trans haW)) (hMono v.property hW')
      (fun k q hq => hv k q (hW' hq)) 0 p hp'
    have hvb := A'.iso_congr 0 _ _ (hMono b.rep.property (hW'.trans hbW)) (hMono w.property hW')
      (fun k q hq => hw k q (hW' hq)) 0 p hp'
    exact hva.trans (hCmp.trans hvb.symm)
  let ev : H1RootGermV1 O x i p → ℂ :=
    Quot.lift (fun a => opModPrincipal 0 (iso a.rep.val) p.1 p.2) hRel
  let rep (c : ℂ) : H1RootGermRepV1 O x i p :=
    ⟨S.U, h1SymbolCone V,hL,hp,⟨opModSmul c g,h4c2_opModIsAnalytic_smul c hg⟩⟩
  have hNormal (a : H1RootGermRepV1 O x i p) :
      Quot.mk _ a = (Quot.mk _ (rep (opModPrincipal 0 (iso a.rep.val) p.1 p.2)) : H1RootGermV1 O x i p) := by
    obtain ⟨B,r,S',s',hChosen',hS',haU,hBV,haW,hL',hp'⟩ :=
      chosen_restrict_germ hStd hChosen S s hL p hp a
    let A' := chosen_model_chart hStd hChosen' S' hL' p hp'
    let a' : H1SymbolSection (h1SymbolCone B) :=
      ⟨a.rep.val,h4c2_opModIsAnalytic_mono hL'.2.2.2.1 hL'.2.2.2.2.1 haW a.rep.property⟩
    obtain ⟨P,hP,_,hc⟩ := (hCyc.1 A' S' s' hChosen' hStd rfl hL').2.2 a'
    obtain ⟨hScaled,hEq,hVal⟩ := hc p hp'
    change opModPrincipal 0 (iso a.rep.val) p.1 p.2 = _ at hVal
    rw [hVal]
    let b' : H1SymbolSection (h1SymbolCone B) := ⟨opModSmul (f1Principal 0 P (h1SymbolSkyLift O x i p)) g,hScaled⟩
    exact Quot.sound ⟨S'.U,h1SymbolCone B,hL',hp',haU,hS',haW,hBV,a',b',
      fun _ _ _ => rfl,fun _ _ _ => rfl,hEq⟩
  have hInj : Function.Injective ev := by
    intro a b
    refine Quot.inductionOn a (fun a' => Quot.inductionOn b (fun b' => ?_))
    intro h
    rw [hNormal a',hNormal b']
    exact congrArg (fun c => Quot.mk _ (rep c)) h
  have hSurj : Function.Surjective ev := by
    intro c
    refine ⟨Quot.mk _ (rep c),?_⟩
    change opModPrincipal 0 (iso (opModSmul c g)) p.1 p.2 = c
    have h := A.iso_smul 0 c g hg 0 p hp
    refine h.trans ?_
    change c * opModPrincipal 0 (iso g) p.1 p.2 = c
    have hG : opModPrincipal 0 (iso g) p.1 p.2 = 1 := hUnit p hp
    rw [hG,mul_one]
  exact ⟨Equiv.ofBijective ev ⟨hInj,hSurj⟩,fun _ => rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
