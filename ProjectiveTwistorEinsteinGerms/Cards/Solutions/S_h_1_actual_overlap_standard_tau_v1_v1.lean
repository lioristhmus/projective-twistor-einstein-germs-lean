module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_overlap_standard_tau_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1


import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring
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

private theorem chosen_contact_scale (y : P9Pt) (s t : ℂ) :
    ((f1ContactToPhase y s).1, t • (f1ContactToPhase y s).2) = f1ContactToPhase y (t * s) := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [f1ContactToPhase]; all_goals ring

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

private lemma h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem chosen_analytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) : opModIsAnalytic d W v2 := by
  have hEqH3 : ∀ r, ∀ qt ∈ opModToH3Set W,
      h3ModPiece (opModToH3Form d v2) r qt = h3ModPiece (opModToH3Form d v1) r qt :=
    fun r qt hqt => (heq (d - r) _ hqt).symm
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hv1.1 k hk pt hpt,
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hv1.2.1.mem_nhds hqt,
          fun z hz => (hEqH3 r z hz).symm⟩),
      fun qt hqt c hc => by
        rw [hEqH3 r _ (hv1.2.2.1 qt hqt c hc), hEqH3 r qt hqt]
        exact (hv1.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv1.2.2.2.2.2 K hKc hKW
      exact ⟨M, A, hM, hA, fun r qt hqt => by
        change ‖h3ModPiece (opModToH3Form d v2) r qt‖ ≤ _
        rw [hEqH3 r qt (hKW hqt)]; exact hbd r qt hqt⟩⟩

private theorem chosen_analytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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

private theorem chosen_analytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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

private abbrev ModWindow := Set ((ℂ × ℂ) × ℂ)

private def filteredLinearOn (W Z : ModWindow) (F : OpModSec → OpModSec) : Prop :=
  (∀ d v w, opModIsAnalytic d W v → opModIsAnalytic d W w →
    opModEqOn W v w → opModEqOn Z (F v) (F w)) ∧
  (∀ d v w, opModIsAnalytic d W v → opModIsAnalytic d W w →
    opModEqOn Z (F (opModAdd v w)) (opModAdd (F v) (F w))) ∧
  (∀ d (a : ℂ) v, opModIsAnalytic d W v →
    opModEqOn Z (F (opModSmul a v)) (opModSmul a (F v))) ∧
  (∀ d v, opModIsAnalytic d W v → opModIsAnalytic d Z (F v))

private theorem filteredLinearOn.comp {W Z Y : ModWindow} {F G : OpModSec → OpModSec}
    (hF : filteredLinearOn W Z F) (hG : filteredLinearOn Z Y G) :
    filteredLinearOn W Y (G ∘ F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d v w hv hw heq
    exact hG.1 d _ _ (hF.2.2.2 d v hv) (hF.2.2.2 d w hw) (hF.1 d v w hv hw heq)
  · intro d v w hv hw k p hp
    have hvw := chosen_analytic_add hv hw
    have hFv := hF.2.2.2 d v hv
    have hFw := hF.2.2.2 d w hw
    have hEq := hG.1 d _ _ (hF.2.2.2 d _ hvw) (chosen_analytic_add hFv hFw) (hF.2.1 d v w hv hw)
    exact (hEq k p hp).trans (hG.2.1 d _ _ hFv hFw k p hp)
  · intro d a v hv k p hp
    have hFv := hF.2.2.2 d v hv
    have hEq := hG.1 d _ _ (hF.2.2.2 d _ (chosen_analytic_smul a hv))
      (chosen_analytic_smul a hFv) (hF.2.2.1 d a v hv)
    exact (hEq k p hp).trans (hG.2.2.1 d a _ hFv k p hp)
  · intro d v hv
    exact hG.2.2.2 d _ (hF.2.2.2 d v hv)

private theorem composed_inverse {W Z Y : ModWindow}
    {A AInv B BInv : OpModSec → OpModSec}
    (hA : ∀ d v, opModIsAnalytic d W v → opModIsAnalytic d Z (A v))
    (hAg : ∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w →
      opModEqOn Z v w → opModEqOn W (AInv v) (AInv w))
    (hBi : ∀ d v, opModIsAnalytic d Y v → opModIsAnalytic d Z (BInv v))
    (hB : ∀ d v, opModIsAnalytic d Z v → opModIsAnalytic d Y (B v))
    (hAA : ∀ d v, opModIsAnalytic d W v → opModEqOn W (AInv (A v)) v)
    (hBB : ∀ d v, opModIsAnalytic d Z v → opModEqOn Z (BInv (B v)) v) :
    ∀ d v, opModIsAnalytic d W v → opModEqOn W (AInv (BInv (B (A v)))) v := by
  intro d v hv k p hp
  have hAv := hA d v hv
  have hBA := hB d _ hAv
  exact (hAg d _ _ (hBi d _ hBA) hAv (hBB d _ hAv) k p hp).trans (hAA d v hv k p hp)

theorem S_h_1_actual_overlap_standard_tau_v1_v1
    (hB : T_h_4b2_intertwiner_and_witnesses_v1)
    (hG : T_g_1_local_model_v1) : T_h_1_actual_overlap_standard_tau_v1 := by
  intro ι O x i j q_s q_t V_s V_t rs rθs rt rθt φs φt sts stt isoS isoSInv isoT isoTInv
    hStd hStdS hStdT S T s t U_t hUT Ws Wt Φij hLiftS hLiftT hOv hOvInv hOverlap hΦ hφOp ψ P
  obtain ⟨hVs, _, _, hrs, hrθs, hDomS, _, _, _, _, _, _, hChartS⟩ := hStdS
  obtain ⟨hVt, _, _, hrt, hrθt, hDomT, hφTAn, _, hφTHom, _, hAxisT, _, hChartT⟩ := hStdT
  have hS := hChartS V_s hVs (fun _ h => h)
  have hT := hChartT V_t hVt (fun _ h => h)
  rw [← chosen_cone_module_eq hStd hDomS] at hS
  rw [← chosen_cone_module_eq hStd hDomT] at hT
  have hStdForCone := hStd
  obtain ⟨_, _, _, _, _, hActAna, _, _, _, _, _, _, _, _, hTau, hTauInv, hTauSemi, _, _, _, _, _⟩ := hStd
  obtain ⟨τInv, hInv⟩ := hTauInv i j
  have hτ := hTau i j Ws Wt hOv
  have hτI := hInv Ws Wt hOv hOvInv
  let τ := O.tauMod x i j
  let PInv := fun v => isoS (τInv (isoTInv v))
  have hSForward : filteredLinearOn Ws Ws isoS :=
    ⟨fun d v w hv hw heq => (hS.1 d v w hv hw heq).1,
      fun d v w hv hw => (hS.2.1 d v w hv hw).1,
      fun d a v hv => (hS.2.2.1 d a v hv).1,
      fun d v hv => (hS.2.2.2.1 d v hv).1⟩
  have hSBack : filteredLinearOn Ws Ws isoSInv :=
    ⟨fun d v w hv hw heq => (hS.1 d v w hv hw heq).2,
      fun d v w hv hw => (hS.2.1 d v w hv hw).2,
      fun d a v hv => (hS.2.2.1 d a v hv).2,
      fun d v hv => (hS.2.2.2.1 d v hv).2⟩
  have hTForward : filteredLinearOn Wt Wt isoT :=
    ⟨fun d v w hv hw heq => (hT.1 d v w hv hw heq).1,
      fun d v w hv hw => (hT.2.1 d v w hv hw).1,
      fun d a v hv => (hT.2.2.1 d a v hv).1,
      fun d v hv => (hT.2.2.2.1 d v hv).1⟩
  have hTBack : filteredLinearOn Wt Wt isoTInv :=
    ⟨fun d v w hv hw heq => (hT.1 d v w hv hw heq).2,
      fun d v w hv hw => (hT.2.1 d v w hv hw).2,
      fun d a v hv => (hT.2.2.1 d a v hv).2,
      fun d v hv => (hT.2.2.2.1 d v hv).2⟩
  have hτForward : filteredLinearOn Ws Wt τ := hτ
  have hτBack : filteredLinearOn Wt Ws τInv := ⟨hτI.1, hτI.2.1, hτI.2.2.1, hτI.2.2.2.1⟩
  have hPf : filteredLinearOn Ws Wt P := (hSBack.comp hτForward).comp hTForward
  have hPb : filteredLinearOn Wt Ws PInv := (hTBack.comp hτBack).comp hSForward
  have hPleft : ∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (PInv (P v)) v :=
    composed_inverse (A := isoSInv) (AInv := isoS) (B := isoT ∘ τ) (BInv := τInv ∘ isoTInv)
      hSBack.2.2.2 hSForward.1 (hTBack.comp hτBack).2.2.2 (hτForward.comp hTForward).2.2.2
      (fun d v hv => (hS.2.2.2.2.1 d v hv).2)
      (composed_inverse (A := τ) (AInv := τInv) (B := isoT) (BInv := isoTInv)
        hτForward.2.2.2 hτBack.1 hTBack.2.2.2 hTForward.2.2.2
        hτI.2.2.2.2.1 (fun d w hw => (hT.2.2.2.2.1 d w hw).1))
  have hPright : ∀ d w, opModIsAnalytic d Wt w → opModEqOn Wt (P (PInv w)) w :=
    composed_inverse (A := isoTInv) (AInv := isoT) (B := isoS ∘ τInv) (BInv := τ ∘ isoSInv)
      hTBack.2.2.2 hTForward.1 (hSBack.comp hτForward).2.2.2 (hτBack.comp hSForward).2.2.2
      (fun d w hw => (hT.2.2.2.2.1 d w hw).2)
      (composed_inverse (A := τInv) (AInv := τ) (B := isoS) (BInv := isoSInv)
        hτBack.2.2.2 hτForward.1 hSBack.2.2.2 hSForward.2.2.2
        hτI.2.2.2.2.2 (fun d v hv => (hS.2.2.2.2.1 d v hv).1))
  refine ⟨⟨hPf.1, hPf.2.1, hPf.2.2.1, hPf.2.2.2, ?_⟩, τInv, hPleft,
    fun d w hw => ⟨hPb.2.2.2 d w hw, hPright d w hw⟩, hPb.1, hPb.2.2.1⟩
  intro m d Q v hQ hv
  let R := s.inv Q
  let R' := O.phiOp i j R
  let u := isoSInv v
  have hu := hSBack.2.2.2 d v hv
  have hτu := hτForward.2.2.2 d u hu
  have hPv := hPf.2.2.2 d v hv
  have hTubeSo := chosen_isOpen_h3Tube hVs rs rθs
  have hTubeSc := chosen_isConic_h3Tube V_s rs rθs
  have hTubeTo := chosen_isOpen_h3Tube hVt rt rθt
  have hTubeTc := chosen_isConic_h3Tube V_t rt rθt
  have hRA := (s.backward _ _ hTubeSo hTubeSc (fun _ h => h)
    S.open_U S.conic_U (fun _ h => h) S.into_tube).2.2.2.2.1 m Q hQ |>.1
  have hR'A := (hφOp.2.2.2.2.1 m R hRA).1
  have hQinv := s.right_inv _ hTubeSo hTubeSc (fun _ h => h) m Q hQ
  have huInv := (hS.2.2.2.2.1 d v hv).2
  let y := O.modAct x j R u
  have hy := hActAna j S.U Ws m d R u hLiftS hRA hu
  have hIsoY := hS.2.2.2.2.2 S.U rs rθs hrs le_rfl hrθs le_rfl
    S.open_U S.conic_U hLiftS.2.2.1 S.into_U m d R u hRA hu
  have hGermS := hB.1.2.2 V_s rs rθs Ws m d Q v hVs hrs hrθs hLiftS.2.2.2.1
    (fun p hp => ⟨hp.2, hp.1⟩) hQ hv
  have hStdQ := chosen_mod_sym_congr (m := m) (d := d) hG hVs hrs hrθs hQinv huInv
  have hyGerm : opModEqOn Ws (isoS y) (h4GermStdModAct Q v) := fun k p hp =>
    (hIsoY k p hp).trans ((hStdQ k p hp).trans (hGermS k p hp).symm)
  have hGermA := chosen_analytic_congr (hSForward.2.2.2 (m + d) y hy) hyGerm
  have hSource := hSBack.1 (m + d) _ _ (hSForward.2.2.2 (m + d) y hy) hGermA hyGerm
  have hRecover : opModEqOn Ws (isoSInv (h4GermStdModAct Q v)) y := fun k p hp =>
    (hSource k p hp).symm.trans ((hS.2.2.2.2.1 (m + d) y hy).1 k p hp)
  have hApplyTau := hτForward.1 (m + d) _ _ (hSBack.2.2.2 (m + d) _ hGermA) hy hRecover
  have hSemiTau := hTauSemi i j S.U U_t Ws Wt hOv hLiftS hLiftT hOverlap hΦ m d R u hRA hu
  let y' := O.modAct x i R' (τ u)
  have hy' := hActAna i U_t Wt m d R' (τ u) hLiftT hR'A hτu
  have hTauGerm : opModEqOn Wt (τ (isoSInv (h4GermStdModAct Q v))) y' := fun k p hp =>
    (hApplyTau k p hp).trans (hSemiTau k p hp)
  have hApplyTarget := hTForward.1 (m + d) _ _ (hτForward.2.2.2 (m + d) _
    (hSBack.2.2.2 (m + d) _ hGermA)) hy' hTauGerm
  intro k p hp
  let q : H3ModQ := ![p.1.1, p.1.2]
  let a := h1ChosenStraighteningAxisV1 q 1
  let D := h3Tube V_t rt rθt ∩ φt ⁻¹' U_t
  have hOpenU := hLiftT.1
  have hConicU := hLiftT.2.1
  have hDo : IsOpen D := hφTAn.continuousOn.isOpen_inter_preimage hTubeTo hOpenU
  have hDc : f1IsConic D := by
    intro z hz c hc
    refine ⟨hTubeTc _ hz.1 c hc, ?_⟩
    change φt (z.1, c • z.2) ∈ U_t
    rw [hφTHom z hz.1 c hc]
    exact hConicU _ hz.2 c hc
  have ha := chosen_axis_mem hp.1 hrt hrθt (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨scale, hScaleNe, heq⟩ := hAxisT a ha
  have hAxisMem : a ∈ D := by
    refine ⟨ha.1, ?_⟩
    change φt a ∈ U_t
    rw [heq]
    let z := atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 p.1) i
    have hz : f1ContactToPhase z p.2 ∈ U_t := (hLiftT.2.2.2.2.2.2 p hp).2
    have hScale := hConicU _ hz (scale / p.2) (div_ne_zero hScaleNe hp.2)
    rw [chosen_contact_scale, div_mul_cancel₀ _ hp.2] at hScale
    exact hScale
  obtain ⟨r0, hr0, hBall0, hSmall0⟩ := chosen_small_tube hDo hDc hVt hp.1 hAxisMem
  let r := min r0 (min rt rθt)
  have hr := lt_min hr0 (lt_min hrt hrθt)
  have hr0_le : r ≤ r0 := min_le_left _ _
  have hr_le : r ≤ rt := (min_le_right _ _).trans (min_le_left _ _)
  have hrθ_le : r ≤ rθt := (min_le_right _ _).trans (min_le_right _ _)
  let B := Metric.ball q r
  let Z := h1SymbolCone B
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBV : B ⊆ V_t := (Metric.ball_subset_ball hr0_le).trans hBall0
  have hSmall : h3Tube B r r ⊆ D := fun z hz => hSmall0
    ⟨hz.1, Metric.ball_subset_ball hr0_le hz.2.1, hz.2.2.1.trans_le hr0_le,
      hz.2.2.2.1.trans_le hr0_le, hz.2.2.2.2.trans_le hr0_le⟩
  have hSmallO := chosen_isOpen_h3Tube hBo r r
  have hSmallC := chosen_isConic_h3Tube B r r
  have hSmallMap : Set.MapsTo φt (h3Tube B r r) U_t := fun _ hz => (hSmall hz).2
  have hψA := (t.forward U_t _ hOpenU hConicU hUT
    hSmallO hSmallC (hSmall.trans inter_subset_left) hSmallMap).2.2.2.2.1 m R' hR'A |>.1
  have hZsub : Z ⊆ Wt := fun _ hz => ⟨hBV hz.1, hz.2⟩
  have hZo : IsOpen Z := h4c2_isOpen_opCone hBo
  have hZc : ∀ pt ∈ Z, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Z :=
    fun _ hz => ⟨hz.2, fun c hc => ⟨hz.1, mul_ne_zero hc hz.2⟩⟩
  have hPZv := h4c2_opModIsAnalytic_mono hZo hZc hZsub hPv
  have hτZu := h4c2_opModIsAnalytic_mono hZo hZc hZsub hτu
  have hTlocal := hChartT B hBo hBV
  rw [← chosen_cone_module_eq hStdForCone (fun q hq => hDomT q (hBV hq))] at hTlocal
  have hIsoTgt := hTlocal.2.2.2.2.2 U_t r r hr hr_le hr hrθ_le
    hOpenU hConicU hLiftT.2.2.1 hSmallMap m d R' (τ u) hR'A hτZu
  have hGermT := hB.1.2.2 B r r Z m d (ψ Q) (P v) hBo hr hr hZo
    (fun p hp => ⟨hp.2, hp.1⟩) hψA hPZv
  have hPZ : p ∈ Z := ⟨Metric.mem_ball_self hr, hp.2⟩
  exact (hApplyTarget k p hp).trans ((hIsoTgt k p hPZ).trans (hGermT k p hPZ).symm)

end ProjectiveTwistorEinsteinGerms.Cards

end
