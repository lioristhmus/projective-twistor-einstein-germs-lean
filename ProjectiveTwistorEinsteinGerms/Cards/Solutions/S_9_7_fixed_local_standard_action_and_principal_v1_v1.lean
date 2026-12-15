module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_fixed_local_standard_action_and_principal_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact old local-τ fields (1) and (2), on the supplied windows without reselection. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

private lemma h4c1_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq),
   hOV, hCV, fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq => (hP.2.2.2.1 r).2 q (hSub hq)⟩,
   fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hSub)⟩

private lemma h4c1_f1ZOne_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by
      dsimp only [f1ZOne, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => (0 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · by_cases hr : r = 0
    · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    · simp only [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, Int.zero_sub, neg_nonpos, Nat.cast_nonneg,
        ↓reduceIte, Int.sub_neg, Int.zero_add, Int.toNat_natCast, hr, norm_zero]
      positivity

private lemma h4c1_f1ToDrop_one : f1ToDrop 0 f1ZOne = f1DropOne := by
  ext r y p; by_cases hr : r = 0 <;> simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]

private lemma h4c1_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hDrop := (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) f1DropOne hP.2 hQ.2
    (h4c1_f1ToDrop_one ▸ (h4c1_f1ZOne_analytic hP.2.1 hP.2.2.1).2)).2.2.2
  refine ⟨fun d hd q _ => by dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)], ?_⟩
  have hEq : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    ext r y p
    have hle : m + n - (r : ℤ) ≤ m + n := by omega
    simp [f1ToDrop, f1ZProd, f1OfDrop, hle]
  rw [hEq]; exact hDrop

private lemma h4c1_h3Tube_open_conic {V : Set H3ModQ} {rZ rTh : ℝ}
    (hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) :
    IsOpen (h3Tube V rZ rTh) ∧ f1IsConic (h3Tube V rZ rTh) ∧ h3Tube V rZ rTh ⊆ f1ConicSector := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := by
    have hcont : Continuous h3BaseQ := continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
    exact hOV.preimage hcont
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt ((continuous_apply 0).comp continuous_fst).norm continuous_const
  have h4 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 1 / pt.2 0‖ < rTh}) := by
    have hcont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      (((continuous_apply 1).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm
    exact hcont.isOpen_inter_preimage h1 isOpen_Iio
  have h5 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 2 / pt.2 0‖ < rTh}) := by
    have hcont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      (((continuous_apply 2).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm
    exact hcont.isOpen_inter_preimage h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 1 / pt.2 0‖ < rTh}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 2 / pt.2 0‖ < rTh}) ∩
      ({pt : F1PhasePt | h3BaseQ pt ∈ V} ∩ {pt : F1PhasePt | ‖pt.1 0‖ < rZ}) := by
    ext pt; simp only [h3Tube, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
  have _ := hrZ; have _ := hrTh
  refine ⟨by rw [hEq]; exact (h4.inter h5).inter (h2.inter h3), fun pt hpt c hc => ?_, fun _ h => h.1⟩
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma h4c1_opModIsAnalytic_of_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOW : IsOpen W) (hCW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hLoc : ∀ pt ∈ W, ∃ W' : Set ((ℂ × ℂ) × ℂ), pt ∈ W' ∧ W' ⊆ W ∧ opModIsAnalytic d W' v) :
    opModIsAnalytic d W v := by
  have hCont_to : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  have hOW3 : IsOpen (opModToH3Set W) := hOW.preimage hCont_to
  refine ⟨fun k hk pt hpt => by
      obtain ⟨W', hpt', _, hA'⟩ := hLoc pt hpt; exact hA'.1 k hk pt hpt',
    hOW3, fun qt hqt c hc => (hCW _ hqt).2 c hc, fun qt hqt => (hCW _ hqt).1, fun r => ⟨?_, ?_⟩, ?_⟩
  · intro qt hqt
    obtain ⟨W', hpt', _, hA'⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
    exact (hA'.2.2.2.2.1 r).1 qt hpt'
  · intro qt hqt c hc
    obtain ⟨W', hpt', _, hA'⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
    exact (hA'.2.2.2.2.1 r).2 qt hpt' c hc
  · intro K hK hKsub
    have hB : ∀ p ∈ K, ∃ r > 0, ∃ W' : Set ((ℂ × ℂ) × ℂ),
        Metric.closedBall p r ⊆ opModToH3Set W' ∧ opModIsAnalytic d W' v := by
      intro p hp
      obtain ⟨W', hp', _, hA'⟩ := hLoc ((p.1 0, p.1 1), p.2) (hKsub hp)
      obtain ⟨r0, hr0_pos, hr0⟩ := Metric.isOpen_iff.mp hA'.2.1 p hp'
      exact ⟨r0 / 2, half_pos hr0_pos, W',
        (Metric.closedBall_subset_ball (half_lt_self hr0_pos)).trans hr0, hA'⟩
    choose rf hrf Wf hWf_sub hWf_ana using hB
    obtain ⟨F, _, hF_cov⟩ := hK.elim_nhds_subcover
      (fun p => if h : p ∈ K then Metric.ball p (rf p h) else ∅)
      (fun p hp => by rw [dite_eq_left hp]; exact Metric.ball_mem_nhds p (hrf p hp))
    let F' : Finset H3ModPt := F.filter (fun p => p ∈ K)
    have hGev_p : ∀ p : {p // p ∈ F'}, ∃ M A : ℝ,
        h3ModHasGevrey (K ∩ Metric.closedBall p.1 (rf p.1 (Finset.mem_filter.mp p.2).2))
          (opModToH3Form d v) M A := by
      intro ⟨p, hp⟩
      have hpK := (Finset.mem_filter.mp hp).2
      exact (hWf_ana p hpK).2.2.2.2.2 _ (hK.inter_right Metric.isClosed_closedBall)
        (Set.inter_subset_right.trans (hWf_sub p hpK))
    choose Mf Af hMAf using hGev_p
    by_cases hF'_ne : F'.Nonempty
    · have hAtt_ne : F'.attach.Nonempty := Finset.attach_nonempty_iff.mpr hF'_ne
      let M : ℝ := max 0 (F'.attach.sup' hAtt_ne fun p => Mf p)
      let A : ℝ := max 1 (F'.attach.sup' hAtt_ne fun p => Af p)
      have hM_nn : 0 ≤ M := le_max_left _ _
      have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨M, A, hM_nn, hA_pos, fun r qt hqt => ?_⟩
      have hmem := hF_cov hqt; simp only [Set.mem_iUnion] at hmem
      obtain ⟨p0, hp0F, hbp0⟩ := hmem
      by_cases hp0K : p0 ∈ K
      · rw [dite_eq_left hp0K] at hbp0
        have hp0F' : p0 ∈ F' := Finset.mem_filter.mpr ⟨hp0F, hp0K⟩
        let p0_sub : {p // p ∈ F'} := ⟨p0, hp0F'⟩
        have hG := hMAf p0_sub
        have hqt_in : qt ∈ K ∩ Metric.closedBall p0 (rf p0 hp0K) := ⟨hqt, Metric.ball_subset_closedBall hbp0⟩
        have hleM : Mf p0_sub ≤ M := (Finset.le_sup' (f := fun p => Mf p) (Finset.mem_attach _ p0_sub)).trans (le_max_right _ _)
        have hleA : Af p0_sub ≤ A := (Finset.le_sup' (f := fun p => Af p) (Finset.mem_attach _ p0_sub)).trans (le_max_right _ _)
        have hPow : (Af p0_sub) ^ r ≤ A ^ r := pow_le_pow_left₀ hG.2.1.le hleA r
        calc ‖opModToH3Form d v r qt.1 qt.2‖
            ≤ Mf p0_sub * (Af p0_sub) ^ r * (r.factorial : ℝ) := hG.2.2 r qt hqt_in
          _ ≤ M * A ^ r * (r.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hleM hPow (pow_nonneg hG.2.1.le r) hM_nn) (Nat.cast_nonneg _)
      · simp [hp0K] at hbp0
    · refine ⟨0, 1, le_rfl, zero_lt_one, fun r qt hqt => ?_⟩
      have hmem := hF_cov hqt; simp only [Set.mem_iUnion] at hmem
      obtain ⟨p0, hp0F, hbp0⟩ := hmem
      by_cases hp0K : p0 ∈ K
      · exact absurd ⟨p0, Finset.mem_filter.mpr ⟨hp0F, hp0K⟩⟩ hF'_ne
      · simp [hp0K] at hbp0

private lemma h4c1_opModIsAnalytic_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOW' : IsOpen W') (hCW' : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W')
    (hSub : W' ⊆ W) (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W' v := by
  have hCont_to : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  have hSub3 : opModToH3Set W' ⊆ opModToH3Set W := fun _ h => hSub h
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hSub hpt),
    hOW'.preimage hCont_to, fun qt hqt c hc => (hCW' _ hqt).2 c hc, fun qt hqt => (hCW' _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSub3, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSub3 hqt) c hc⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSub3)⟩

private lemma h4c1_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) :
    opModIsAnalytic d W v2 := by
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hv1.1 k hk pt hpt,
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · intro qt hqt
    exact ((hv1.2.2.2.2.1 r).1 qt hqt).congr
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hv1.2.1.mem_nhds hqt,
        fun p hp => heq (d - r) ((p.1 0, p.1 1), p.2) hp⟩)
  · intro qt hqt c hc
    have h1 := heq (d - r) ((qt.1 0, qt.1 1), qt.2) hqt
    have h2 := heq (d - r) ((qt.1 0, qt.1 1), c * qt.2) (hv1.2.2.1 qt hqt c hc)
    dsimp only [h3ModPiece, opModToH3Form] at h1 h2 ⊢
    rw [← h1, ← h2]; exact (hv1.2.2.2.2.1 r).2 qt hqt c hc
  · intro K hK hKsub
    obtain ⟨M, A, hM, hA, hG⟩ := hv1.2.2.2.2.2 K hK hKsub
    refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
    have h1 := heq (d - r) ((qt.1 0, qt.1 1), qt.2) (hKsub hqt)
    dsimp only [opModToH3Form] at h1 ⊢; rw [← h1]; exact hG r qt hqt

private lemma h4c1_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (hv2 : opModIsAnalytic d W v2) :
    opModIsAnalytic d W (opModAdd v1 v2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hv1.1 k hk pt hpt, hv2.1 k hk pt hpt],
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · exact (hv1.2.2.2.2.1 r).1.add (hv2.2.2.2.2.1 r).1
  · intro qt hqt c hc
    have h1 := (hv1.2.2.2.2.1 r).2 qt hqt c hc
    have h2 := (hv2.2.2.2.2.1 r).2 qt hqt c hc
    dsimp only [h3ModPiece, opModToH3Form] at h1 h2
    dsimp only [h3ModPiece, opModToH3Form, opModAdd]
    rw [h1, h2]; ring
  · intro K hK hKsub
    obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hv1.2.2.2.2.2 K hK hKsub
    obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hv2.2.2.2.2.2 K hK hKsub
    let A := max A1 A2
    refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
    have h1 : ‖opModToH3Form d v1 r qt.1 qt.2‖ ≤ M1 * A ^ r * (r.factorial : ℝ) :=
      (hG1 r qt hqt).trans (by have := pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r; gcongr)
    have h2 : ‖opModToH3Form d v2 r qt.1 qt.2‖ ≤ M2 * A ^ r * (r.factorial : ℝ) :=
      (hG2 r qt hqt).trans (by have := pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r; gcongr)
    calc ‖opModToH3Form d (opModAdd v1 v2) r qt.1 qt.2‖
        ≤ ‖opModToH3Form d v1 r qt.1 qt.2‖ + ‖opModToH3Form d v2 r qt.1 qt.2‖ := norm_add_le _ _
      _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
      _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring

private lemma h4c1_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {c : ℂ} {v : OpModSec}
    (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · exact analyticOnNhd_const.mul (hv.2.2.2.2.1 r).1
  · intro qt hqt lam hlam
    have h1 := (hv.2.2.2.2.1 r).2 qt hqt lam hlam
    dsimp only [h3ModPiece, opModToH3Form] at h1
    dsimp only [h3ModPiece, opModToH3Form, opModSmul]
    rw [h1]; ring
  · intro K hK hKsub
    obtain ⟨M, A, hM, hA, hG⟩ := hv.2.2.2.2.2 K hK hKsub
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
    calc ‖c * opModToH3Form d v r qt.1 qt.2‖
        = ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖ := norm_mul _ _
      _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hG r qt hqt) (norm_nonneg c)
      _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

private theorem dot0861_old_fixed_standard_action_principal0 (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set ((ℂ × ℂ) × ℂ)} {P : F1ZSym} {v : OpModSec}
    (hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hOW : IsOpen W) (hWV : ∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V)
    (hP : f1ZIsAnalytic 0 (h3Tube V rZ rTh) P) (hv : opModIsAnalytic 0 W v) :
    ∀ pt ∈ W,
      opModPrincipal 0 (h4GermStdModAct P v) pt.1 pt.2 =
        f1Principal 0 P (![0, pt.1.1, pt.1.2], ![1, 0, 0]) * opModPrincipal 0 v pt.1 pt.2 := by
  intro pt hpt
  have hEq := hA.1.2.2 V rZ rTh W 0 0 P v hOV hrZ hrTh hOW hWV hP hv 0 pt hpt
  dsimp only [opModPrincipal]
  rw [hEq]
  simp [opStdModAct, opModOfH3Form, h3Act, h3SymTaylorCoeff, opModToH3Form, h3ModPiece,
    h3ModIterQ, f1ZPiece, f1Principal]

private lemma h4c1_f1ZAdd_analytic {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => by
      have h1 := (hP.2.2.2.1 r).2 q hq c hc
      have h2 := (hQ.2.2.2.1 r).2 q hq c hc
      dsimp only [f1Piece, f1ToDrop] at h1 h2
      dsimp only [f1Piece, f1ToDrop, f1ZAdd]
      rw [h1, h2]; ring⟩,
    fun K hK hKsub => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2.2.2.2 K hK hKsub
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hQ.2.2.2.2 K hK hKsub
  let A := max A1 A2
  refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r q hq => ?_⟩
  have h1 : ‖f1ToDrop m P r q.1 q.2‖ ≤ M1 * A ^ r * (r.factorial : ℝ) :=
    (hG1 r q hq).trans (by have := pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r; gcongr)
  have h2 : ‖f1ToDrop m Q r q.1 q.2‖ ≤ M2 * A ^ r * (r.factorial : ℝ) :=
    (hG2 r q hq).trans (by have := pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r; gcongr)
  calc ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
      ≤ ‖f1ToDrop m P r q.1 q.2‖ + ‖f1ToDrop m Q r q.1 q.2‖ := norm_add_le _ _
    _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
    _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring

private lemma h4c1_f1ZSmul_analytic {m : ℤ} {U : Set F1PhasePt} {c : ℂ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq lam hlam => by
      have h1 := (hP.2.2.2.1 r).2 q hq lam hlam
      dsimp only [f1Piece, f1ToDrop] at h1
      dsimp only [f1Piece, f1ToDrop, f1ZSmul]
      rw [h1]; ring⟩,
    fun K hK hKsub => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKsub
  refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r q hq => ?_⟩
  calc ‖c * f1ToDrop m P r q.1 q.2‖ = ‖c‖ * ‖f1ToDrop m P r q.1 q.2‖ := norm_mul _ _
    _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hG r q hq) (norm_nonneg c)
    _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

private theorem dot0861_old_fixed_standard_action_laws
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1Formal : T_g_1_local_model_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set ((ℂ × ℂ) × ℂ)}
    (hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hOW : IsOpen W) (hCW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hWV : ∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) :
    let U := h3Tube V rZ rTh
    (∀ m d P1 P2 m1 m2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
      opModIsAnalytic d W m1 → opModIsAnalytic d W m2 → f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
      opModEqOn W (h4GermStdModAct P1 m1) (h4GermStdModAct P2 m2)) ∧
    (∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModIsAnalytic (m + d) W (h4GermStdModAct P v)) ∧
    (∀ d v, opModIsAnalytic d W v → opModEqOn W (h4GermStdModAct f1ZOne v) v) ∧
    (∀ m1 m2 d P Q v, f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZProd m1 m2 P Q) v)
        (h4GermStdModAct P (h4GermStdModAct Q v))) ∧
    (∀ m d P1 P2 v, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZAdd P1 P2) v)
        (opModAdd (h4GermStdModAct P1 v) (h4GermStdModAct P2 v))) ∧
    (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZSmul c P) v) (opModSmul c (h4GermStdModAct P v))) ∧
    (∀ m d P m1 m2, f1ZIsAnalytic m U P → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
      opModEqOn W (h4GermStdModAct P (opModAdd m1 m2))
        (opModAdd (h4GermStdModAct P m1) (h4GermStdModAct P m2))) ∧
    (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct P (opModSmul c v)) (opModSmul c (h4GermStdModAct P v))) := by
  intro U
  have hCont_q : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
    continuous_pi fun i => by fin_cases i; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
  have hLoc_ball : ∀ pt ∈ W, ∃ V0 : Set H3ModQ, IsOpen V0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V0 ∧ V0 ⊆ V ∧
      {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0} ⊆ W := by
    intro pt hpt
    have hpt1 : (pt.1, (1 : ℂ)) ∈ W := by
      have h := (hCW pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hCW pt hpt).1)
      rwa [inv_mul_cancel₀ (hCW pt hpt).1] at h
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hOW (pt.1, (1 : ℂ)) hpt1
    obtain ⟨rV, hrV_pos, hrV⟩ := Metric.isOpen_iff.mp hOV ![pt.1.1, pt.1.2] (hWV pt hpt).2
    let ε := min r rV
    have hε_pos : 0 < ε := lt_min hr_pos hrV_pos
    refine ⟨Metric.ball ![pt.1.1, pt.1.2] ε, Metric.isOpen_ball, Metric.mem_ball_self hε_pos,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hrV, fun p ⟨hpV, hpt0⟩ => ?_⟩
    have hp1 : (p.1, (1 : ℂ)) ∈ W := by
      apply hr; rw [Metric.mem_ball, Prod.dist_eq, dist_self]; refine max_lt ?_ hr_pos
      rw [Prod.dist_eq]; refine max_lt ?_ ?_
      · exact ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) ![pt.1.1, pt.1.2] 0).trans_lt (Metric.mem_ball.mp hpV)).trans_le (min_le_left _ _)
      · exact ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) ![pt.1.1, pt.1.2] 1).trans_lt (Metric.mem_ball.mp hpV)).trans_le (min_le_left _ _)
    have h := (hCW _ hp1).2 p.2 hpt0; rwa [mul_one] at h
  have hW_cone_eq : ∀ V0 : Set H3ModQ,
      opModToH3Set {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0} = g1ConeDom V0 := fun V0 => by
    ext ⟨q, t⟩; simp only [opModToH3Set, g1ConeDom, Set.mem_ofPred_eq]
    have hq : (![q 0, q 1] : H3ModQ) = q := by ext i; fin_cases i <;> rfl
    rw [hq]
  have hAct_ana : ∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModIsAnalytic (m + d) W (h4GermStdModAct P v) := by
    intro m d P v hP hv
    refine h4c1_opModIsAnalytic_of_local hOW hCW fun pt hpt => ?_
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hv0 : opModIsAnalytic d W0 v := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hTubeSub0 : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hP0 : f1ZIsAnalytic m (h3Tube V0 rZ rTh) P :=
      h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub0 hP
    have hEq := hA.1.2.2 V0 rZ rTh W0 m d P v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hv0
    have hG0 := (hG1Formal.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).1 m d P (opModToH3Form d v) hP0
      (by rw [← hW_cone_eq V0]; exact hv0.2)
    have hStd : opModIsAnalytic (m + d) W0 (opStdModAct m d P v) := by
      refine ⟨fun k hk _ _ => by simp [opStdModAct, opModOfH3Form, not_le.mpr hk], ?_⟩
      have hForm : opModToH3Form (m + d) (opStdModAct m d P v) = h3Act m P (opModToH3Form d v) := by
        ext r q t; have hle : m + d - (r : ℤ) ≤ m + d := by omega
        have hq : (![q 0, q 1] : H3ModQ) = q := by ext i; fin_cases i <;> rfl
        simp [opModToH3Form, opStdModAct, opModOfH3Form, hle, hq]
      rw [hW_cone_eq V0, hForm]; exact hG0
    exact ⟨W0, ⟨hptV0, (hCW pt hpt).1⟩, hW0sub, h4c1_opModIsAnalytic_congr hStd (fun k p hp => (hEq k p hp).symm)⟩
  have hCong_on : ∀ m d P1 P2 m1 m2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
      opModIsAnalytic d W m1 → opModIsAnalytic d W m2 → f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
      opModEqOn W (h4GermStdModAct P1 m1) (h4GermStdModAct P2 m2) := by
    intro m d P1 P2 m1 m2 hP1 hP2 hm1 hm2 hPe hme k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hE1 := hA.1.2.2 V0 rZ rTh W0 m d P1 m1 hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩)
      (h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP1)
      (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm1) k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE2 := hA.1.2.2 V0 rZ rTh W0 m d P2 m2 hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩)
      (h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP2)
      (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm2) k pt ⟨hptV0, (hCW pt hpt).1⟩
    rw [hE1, hE2]; dsimp only [opStdModAct, opModOfH3Form]; split_ifs with hk
    · exact (hG1Formal.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.1 m P1 P2 (opModToH3Form d m1) (opModToH3Form d m2)
        (fun d' q hq => hPe d' q (hTubeSub hq))
        (fun r qt hqt => hme (d - r) ((qt.1 0, qt.1 1), qt.2) (hW0sub (by rwa [← hW_cone_eq V0] at hqt)))
        _ (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
    · rfl
  refine ⟨hCong_on, hAct_ana, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d v hv k pt hpt
    obtain ⟨V0, hOV0, hptV0, _, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hE := hA.1.2.2 V0 rZ rTh W0 0 d f1ZOne v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩)
      (h4c1_f1ZOne_analytic hT0.1 hT0.2.1) hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    rw [hE]; dsimp only [opStdModAct, opModOfH3Form]; split_ifs with hk
    · have h1 := (hG1Formal.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.1 d (opModToH3Form d v)
        (by rw [← hW_cone_eq V0]; exact hv0.2) (0 + d - k).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
      change g1Act 0 f1ZOne (opModToH3Form d v) (0 + d - k).toNat (![pt.1.1, pt.1.2], pt.2).1 (![pt.1.1, pt.1.2], pt.2).2 = _
      rw [h1]; dsimp only [opModToH3Form]; congr 1; omega
    · exact (hv.1 k (by omega) pt hpt).symm
  · intro m1 m2 d P Q v hP hQ hv k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hP0 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP
    have hQ0 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hQ
    have hPQ0 := h4c1_f1ZProd_analytic hF1 hP0 hQ0
    have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hQv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub (hAct_ana m2 d Q v hQ hv)
    have hE_lhs := hA.1.2.2 V0 rZ rTh W0 (m1 + m2) d (f1ZProd m1 m2 P Q) v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hPQ0 hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE_rhs := hA.1.2.2 V0 rZ rTh W0 m1 (m2 + d) P (h4GermStdModAct Q v) hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hQv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE_Qv := hA.1.2.2 V0 rZ rTh W0 m2 d Q v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hQ0 hv0
    rw [hE_lhs, hE_rhs]; dsimp only [opStdModAct, opModOfH3Form]
    by_cases hk : k ≤ m1 + m2 + d
    · have hk2 : k ≤ m1 + (m2 + d) := by omega
      rw [ite_eq_left hk, ite_eq_left hk2]
      have hidx : (m1 + m2 + d - k).toNat = (m1 + (m2 + d) - k).toNat := by congr 1; omega
      rw [hidx]
      have hG_ass := (hG1Formal.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.2.2.2.2.2.1 m1 m2 d P Q (opModToH3Form d v)
        hP0 hQ0 (by rw [← hW_cone_eq V0]; exact hv0.2) (m1 + (m2 + d) - k).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
      have hG_cg := (hG1Formal.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.1 m1 P P (h3Act m2 Q (opModToH3Form d v))
        (opModToH3Form (m2 + d) (h4GermStdModAct Q v)) (fun _ _ _ => rfl) (fun r qt hqt => by
          have hmem : ((qt.1 0, qt.1 1), qt.2) ∈ W0 := by rwa [← hW_cone_eq V0] at hqt
          have h1 := hE_Qv (m2 + d - r) ((qt.1 0, qt.1 1), qt.2) hmem
          dsimp only [opModToH3Form]; rw [h1]
          have hle : m2 + d - (r : ℤ) ≤ m2 + d := by omega
          have hq : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by ext i; fin_cases i <;> rfl
          simp [opStdModAct, opModOfH3Form, hle, hq])
        (m1 + (m2 + d) - k).toNat (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
      exact hG_ass.trans hG_cg
    · have hk2 : ¬ k ≤ m1 + (m2 + d) := by omega
      rw [ite_eq_right hk, ite_eq_right hk2]
  · intro m d P1 P2 v hP1 hP2 hv k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hP10 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP1
    have hP20 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP2
    have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hEl := hA.1.2.2 V0 rZ rTh W0 m d (f1ZAdd P1 P2) v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) (h4c1_f1ZAdd_analytic hP10 hP20) hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE1 := hA.1.2.2 V0 rZ rTh W0 m d P1 v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP10 hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE2 := hA.1.2.2 V0 rZ rTh W0 m d P2 v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP20 hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    dsimp only [opModAdd]; rw [hEl, hE1, hE2]; dsimp only [opStdModAct, opModOfH3Form]
    split_ifs with hk
    · exact (hG1Formal.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.2.1 m d P1 P2 (opModToH3Form d v)
        hP10 hP20 (by rw [← hW_cone_eq V0]; exact hv0.2) _ (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
    · simp
  · intro m d c P v hP hv k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (p.1, c' * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c' hc' => ⟨hp.1, mul_ne_zero hc' hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hP0 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP
    have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hEl := hA.1.2.2 V0 rZ rTh W0 m d (f1ZSmul c P) v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) (h4c1_f1ZSmul_analytic hP0) hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hEr := hA.1.2.2 V0 rZ rTh W0 m d P v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    dsimp only [opModSmul]; rw [hEl, hEr]; dsimp only [opStdModAct, opModOfH3Form]
    split_ifs with hk
    · exact (hG1Formal.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.2.2.1 m d c P (opModToH3Form d v)
        hP0 (by rw [← hW_cone_eq V0]; exact hv0.2) _ (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
    · simp
  · intro m d P m1 m2 hP hm1 hm2 k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hP0 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP
    have hm10 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm1
    have hm20 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm2
    have hEl := hA.1.2.2 V0 rZ rTh W0 m d P (opModAdd m1 m2) hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 (h4c1_opModIsAnalytic_add hm10 hm20) k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE1 := hA.1.2.2 V0 rZ rTh W0 m d P m1 hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hm10 k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hE2 := hA.1.2.2 V0 rZ rTh W0 m d P m2 hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hm20 k pt ⟨hptV0, (hCW pt hpt).1⟩
    dsimp only [opModAdd]; rw [hEl, hE1, hE2]; dsimp only [opStdModAct, opModOfH3Form]
    split_ifs with hk
    · exact (hG1Formal.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.2.2.2.1 m d P (opModToH3Form d m1) (opModToH3Form d m2)
        hP0 (by rw [← hW_cone_eq V0]; exact hm10.2) (by rw [← hW_cone_eq V0]; exact hm20.2) _ (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
    · simp
  · intro m d c P v hP hv k pt hpt
    obtain ⟨V0, hOV0, hptV0, hV0sub, hW0sub⟩ := hLoc_ball pt hpt
    let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
    have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
    have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (p.1, c' * p.2) ∈ W0 := fun p hp =>
      ⟨hp.2, fun c' hc' => ⟨hp.1, mul_ne_zero hc' hp.2⟩⟩
    have hTubeSub : h3Tube V0 rZ rTh ⊆ U := fun w hw => ⟨hw.1, hV0sub hw.2.1, hw.2.2⟩
    have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ hrTh
    have hP0 := h4c1_f1ZIsAnalytic_mono hT0.1 hT0.2.1 hTubeSub hP
    have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
    have hEl := hA.1.2.2 V0 rZ rTh W0 m d P (opModSmul c v) hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 (h4c1_opModIsAnalytic_smul hv0) k pt ⟨hptV0, (hCW pt hpt).1⟩
    have hEr := hA.1.2.2 V0 rZ rTh W0 m d P v hOV0 hrZ hrTh hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hP0 hv0 k pt ⟨hptV0, (hCW pt hpt).1⟩
    dsimp only [opModSmul]; rw [hEl, hEr]; dsimp only [opStdModAct, opModOfH3Form]
    split_ifs with hk
    · exact (hG1Formal.2.2.2.1 V0 rZ rTh hOV0 hrZ hrTh).2.2.2.2.2.2.1 m d c P (opModToH3Form d v)
        hP0 (by rw [← hW_cone_eq V0]; exact hv0.2) _ (![pt.1.1, pt.1.2], pt.2) ⟨hptV0, (hCW pt hpt).1⟩
    · simp


theorem S_9_7_fixed_local_standard_action_and_principal_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1Formal : T_g_1_local_model_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1) : T_9_7_fixed_local_standard_action_and_principal_v1 :=
  ⟨fun _ _ _ _ hOV hrZ hrTh hOW hCW hWV =>
      dot0861_old_fixed_standard_action_laws hF1 hG1Formal hA hOV hrZ hrTh hOW hCW hWV,
    fun _ _ _ _ _ _ hOV hrZ hrTh hOW hWV hP hv =>
      dot0861_old_fixed_standard_action_principal0 hA hOV hrZ hrTh hOW hWV hP hv⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
