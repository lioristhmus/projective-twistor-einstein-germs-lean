module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_realized_module_coordinate_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_equal_axis_transfer_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_realized_inverse_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_invert_chosen_straight_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_germ_model_v1
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix

/- Elementary restrictions and gluing in the H.1 sheaf convention.
These calculations use the zero-angle standard-cone chart throughout. -/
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

private theorem chosen_axis_scale (q : H3ModQ) (t : ℂ) :
    ((h1ChosenStraighteningAxisV1 q 1).1, t • (h1ChosenStraighteningAxisV1 q 1).2) =
      h1ChosenStraighteningAxisV1 q t := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [h1ChosenStraighteningAxisV1]

private theorem h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem monoTube {V W : Set H3ModQ} {r t r' t' : ℝ}
    (hV : V ⊆ W) (hr : r ≤ r') (ht : t ≤ t') : h3Tube V r t ⊆ h3Tube W r' t' :=
  fun _ hp => ⟨hp.1,hV hp.2.1,hp.2.2.1.trans_le hr,hp.2.2.2.1.trans_le ht,hp.2.2.2.2.trans_le ht⟩

private theorem vector_eta (z : H3ModQ) : (![z 0,z 1] : H3ModQ) = z :=
  funext fun k => by fin_cases k <;> rfl

private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem initial_cone_hom (V : Set H3ModQ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V) :
    p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ h1SymbolCone V :=
  ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩

private theorem h4c2_opModIsAnalytic_mono {d : ℤ} {B : Set H3ModQ} {W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0})
    (hsub : {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} ⊆ W2)
    (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} v := by
  let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0}
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4c2_opModToH3Set_eq]; exact h1o.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩


private theorem h4c2_opModIsAnalytic_of_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hloc : ∀ q0 : ℂ × ℂ, (q0, (1 : ℂ)) ∈ W →
      ∃ (V_q : Set H3ModQ) (m_q : OpModSec),
        IsOpen V_q ∧ (![q0.1, q0.2] : H3ModQ) ∈ V_q ∧
        opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} m_q ∧
        opModEqOn ({pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W) m m_q) :
    opModIsAnalytic d W m := by
  have hq1 : ∀ pt ∈ W, (pt.1, (1 : ℂ)) ∈ W := fun pt hpt => by
    have h1 := (hWc pt hpt).2 pt.2⁻¹ (inv_ne_zero (hWc pt hpt).1)
    rwa [inv_mul_cancel₀ (hWc pt hpt).1] at h1
  have hH3o : IsOpen (opModToH3Set W) :=
    hWo.preimage (Continuous.prodMk
      (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst))
      continuous_snd)
  have hH3c : h3ModIsConic (opModToH3Set W) := fun qt hqt c hc => (hWc _ hqt).2 c hc
  have hH3ne : ∀ qt ∈ opModToH3Set W, qt.2 ≠ 0 := fun qt hqt => (hWc _ hqt).1
  refine ⟨fun k hk pt hpt => ?_, hH3o, hH3c, hH3ne, fun r => ⟨?_, ?_⟩, fun K hKc hKsub => ?_⟩
  · obtain ⟨V_q, m_q, _, hqV, hm_q, heq⟩ := hloc pt.1 (hq1 pt hpt)
    rw [heq k pt ⟨⟨hqV, (hWc pt hpt).1⟩, hpt⟩]
    exact hm_q.1 k hk pt ⟨hqV, (hWc pt hpt).1⟩
  · intro qt hqt
    obtain ⟨V_q, m_q, hVqo, hqV, hm_q, heq⟩ := hloc (qt.1 0, qt.1 1) (hq1 _ hqt)
    have hV_set : IsOpen (opModToH3Set ({pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W)) :=
      ((h4c2_isOpen_opCone hVqo).inter hWo).preimage (Continuous.prodMk
        (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst))
        continuous_snd)
    have hqt_mem : qt ∈ opModToH3Set ({pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W) :=
      ⟨⟨hqV, hH3ne qt hqt⟩, hqt⟩
    have hmq_an : AnalyticAt ℂ (h3ModPiece (opModToH3Form d m_q) r) qt :=
      (hm_q.2.2.2.2.1 r).1 qt hqt_mem.1
    refine hmq_an.congr ?_
    filter_upwards [hV_set.mem_nhds hqt_mem] with z hz
    exact (heq (d - r) _ hz).symm
  · intro qt hqt c hc
    obtain ⟨V_q, m_q, _, hqV, hm_q, heq⟩ := hloc (qt.1 0, qt.1 1) (hq1 _ hqt)
    have hqt1 : ((qt.1 0, qt.1 1), qt.2) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W :=
      ⟨⟨hqV, hH3ne qt hqt⟩, hqt⟩
    have hqt2 : ((qt.1 0, qt.1 1), c * qt.2) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W :=
      ⟨⟨hqV, mul_ne_zero hc (hH3ne qt hqt)⟩, (hWc _ hqt).2 c hc⟩
    change m (d - r) (qt.1 0, qt.1 1) (c * qt.2) = c ^ (d - r) * m (d - r) (qt.1 0, qt.1 1) qt.2
    rw [heq (d - r) _ hqt2, heq (d - r) _ hqt1]
    exact (hm_q.2.2.2.2.1 r).2 qt hqt1.1 c hc
  · have hcov : ∀ qt ∈ K, ∃ (r_q : ℝ) (M_q A_q : ℝ), 0 < r_q ∧ 0 ≤ M_q ∧ 0 < A_q ∧
        ∀ r : ℕ, ∀ z ∈ K, z.1 ∈ Metric.ball qt.1 r_q →
          ‖opModToH3Form d m r z.1 z.2‖ ≤ M_q * A_q ^ r * (r.factorial : ℝ) := by
      intro qt hqtK
      have hqt := hKsub hqtK
      obtain ⟨V_q, m_q, hVqo, hqV, hm_q, heq⟩ := hloc (qt.1 0, qt.1 1) (hq1 _ hqt)
      have hqv : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := funext fun j => by fin_cases j <;> rfl
      rw [hqv] at hqV
      obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hVqo qt.1 hqV
      let K_loc : Set H3ModPt := K ∩ (Metric.closedBall qt.1 (ε / 2) ×ˢ Set.univ)
      have hK_loc_c : IsCompact K_loc :=
        hKc.inter_right (Metric.isClosed_closedBall.prod isClosed_univ)
      have hK_loc_sub : K_loc ⊆ opModToH3Set {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} := by
        intro z ⟨hzK, hzB, _⟩
        have hzv : (![z.1 0, z.1 1] : H3ModQ) = z.1 := funext fun j => by fin_cases j <;> rfl
        refine ⟨?_, hH3ne z (hKsub hzK)⟩
        rw [hzv]
        exact hε_sub (Metric.closedBall_subset_ball (half_lt_self hε) hzB)
      obtain ⟨M_q, A_q, hMq, hAq, hGq⟩ := hm_q.2.2.2.2.2 K_loc hK_loc_c hK_loc_sub
      refine ⟨ε / 2, M_q, A_q, half_pos hε, hMq, hAq, fun r z hzK hzB => ?_⟩
      have hz_loc : z ∈ K_loc := ⟨hzK, Metric.ball_subset_closedBall hzB, trivial⟩
      have heq_z := heq (d - r) ((z.1 0, z.1 1), z.2) ⟨hK_loc_sub hz_loc, hKsub hzK⟩
      change ‖m (d - r) (z.1 0, z.1 1) z.2‖ ≤ _
      rw [heq_z]
      exact hGq r z hz_loc
    choose r_q M_q A_q hr_q hM_q hA_q hG_q using hcov
    by_cases hKne : K.Nonempty
    · let U_cov : K → Set H3ModPt := fun p => Metric.ball p.1.1 (r_q p.1 p.2) ×ˢ Set.univ
      have hfin := hKc.elim_finite_subcover U_cov
        (fun p => Metric.isOpen_ball.prod isOpen_univ)
        (fun qt hqt => Set.mem_iUnion.mpr ⟨⟨qt, hqt⟩, Metric.mem_ball_self (hr_q qt hqt), trivial⟩)
      obtain ⟨t, ht⟩ := hfin
      have htne : t.Nonempty := by
        obtain ⟨qt0, hqt0⟩ := hKne
        have hmem := ht hqt0
        simp only [Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨p, hp, _⟩ := hmem
        exact ⟨p, hp⟩
      let M : ℝ := t.sup' htne (fun p => M_q p.1 p.2)
      let A : ℝ := t.sup' htne (fun p => A_q p.1 p.2)
      obtain ⟨p0, hp0⟩ := htne
      have hM0 : 0 ≤ M := (hM_q p0.1 p0.2).trans (Finset.le_sup' (f := fun p : K => M_q p.1 p.2) hp0)
      have hA0 : 0 < A := (hA_q p0.1 p0.2).trans_le (Finset.le_sup' (f := fun p : K => A_q p.1 p.2) hp0)
      refine ⟨M, A, hM0, hA0, fun r z hzK => ?_⟩
      have hmem := ht hzK
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨p, hp, hzB, _⟩ := hmem
      have hMp : M_q p.1 p.2 ≤ M := Finset.le_sup' (f := fun q : K => M_q q.1 q.2) hp
      have hAp : A_q p.1 p.2 ≤ A := Finset.le_sup' (f := fun q : K => A_q q.1 q.2) hp
      have hpow : (A_q p.1 p.2) ^ r ≤ A ^ r := pow_le_pow_left₀ (hA_q p.1 p.2).le hAp r
      calc ‖opModToH3Form d m r z.1 z.2‖
          ≤ M_q p.1 p.2 * (A_q p.1 p.2) ^ r * (r.factorial : ℝ) := hG_q p.1 p.2 r z hzK hzB
        _ ≤ M * A ^ r * (r.factorial : ℝ) := by
            have hAn : 0 ≤ (A_q p.1 p.2) ^ r := pow_nonneg (hA_q p.1 p.2).le r
            gcongr
    · refine ⟨0, 1, le_refl 0, zero_lt_one, fun r z hzK => absurd ⟨z, hzK⟩ hKne⟩


private theorem small_bounded {D : Set F1PhasePt} {V : Set H3ModQ} {q : H3ModQ} {r θ : ℝ}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hVo : IsOpen V) (hq : q ∈ V)
    (hD : h1ChosenStraighteningAxisV1 q 1 ∈ D) (hr : 0 < r) (hθ : 0 < θ) :
    ∃ b > 0, b ≤ r ∧ b ≤ θ ∧ Metric.ball q b ⊆ V ∧ h3Tube (Metric.ball q b) b b ⊆ D := by
  obtain ⟨b,hb,hbV,hbD⟩ := chosen_small_tube hDo hDc hVo hq hD
  let c := min b (min r θ)
  have hc : c ≤ b := min_le_left _ _
  have hcr : c ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hcθ : c ≤ θ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,lt_min hb (lt_min hr hθ),hcr,hcθ,(Metric.ball_subset_ball hc).trans hbV,?_⟩
  exact (monoTube (Metric.ball_subset_ball hc) hc hc).trans hbD

private theorem cone_mono {V W : Set H3ModQ} (h : V ⊆ W) : h1SymbolCone V ⊆ h1SymbolCone W :=
  fun _ hp => ⟨h hp.1,hp.2⟩

private theorem eqMod_trans {W : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (h : opModEqOn W a b) (h' : opModEqOn W b c) : opModEqOn W a c :=
  fun n p hp => (h n p hp).trans (h' n p hp)
private theorem initial_symbol_analytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)


private theorem opMod_add_analytic_on_initial_cone {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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


private theorem opMod_smul_analytic_on_initial_cone {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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


private theorem allSemi {V : Set H3ModQ} {r : ℝ} {ψ : F1ZSym → F1ZSym}
    {F : OpModSec → OpModSec} (ho : IsOpen V)
    (h : ∀ q ∈ V, ∃ s > 0, h4IsOpModSemiOn (h3Tube V r r)
      (h1SymbolCone V) (h1SymbolCone (ball q s)) h4GermStdModAct h4GermStdModAct ψ F) :
    h4IsOpModSemiOn (h3Tube V r r) (h1SymbolCone V) (h1SymbolCone V)
      h4GermStdModAct h4GermStdModAct ψ F := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d v w hv hw hEq k p hp
    obtain ⟨s,hs,h0⟩ := h _ hp.1
    exact h0.1 d v w hv hw hEq k p ⟨mem_ball_self hs,hp.2⟩
  · intro d v w hv hw k p hp
    obtain ⟨s,hs,h0⟩ := h _ hp.1
    exact h0.2.1 d v w hv hw k p ⟨mem_ball_self hs,hp.2⟩
  · intro d c v hv k p hp
    obtain ⟨s,hs,h0⟩ := h _ hp.1
    exact h0.2.2.1 d c v hv k p ⟨mem_ball_self hs,hp.2⟩
  · intro d v hv
    apply h4c2_opModIsAnalytic_of_local (h4c2_isOpen_opCone ho) (initial_cone_hom V)
    intro p hp
    obtain ⟨s,hs,h0⟩ := h _ hp.1
    exact ⟨_,F v,isOpen_ball,mem_ball_self hs,h0.2.2.2.1 d v hv,fun _ _ _ => rfl⟩
  · intro m d P v hP hv k p hp
    obtain ⟨s,hs,h0⟩ := h _ hp.1
    exact h0.2.2.2.2 m d P v hP hv k p ⟨mem_ball_self hs,hp.2⟩

private theorem move_scale (U : Set F1PhasePt) (hc : f1IsConic U)
    {y : P9Pt} {s : ℂ} (hs : s ≠ 0) (h : f1ContactToPhase y s ∈ U)
    {t : ℂ} (ht : t ≠ 0) : f1ContactToPhase y t ∈ U := by
  have hh := hc _ h (t / s) (div_ne_zero ht hs)
  rw [h4c2_f1ContactToPhase_smul,div_mul_cancel₀ _ hs] at hh
  exact hh


private theorem both_images {Vs Vt W : Set H3ModQ} {r θ z w e : ℝ}
    {f g : F1PhasePt → F1PhasePt} {U : Set F1PhasePt}
    (hw : IsOpen W) {q : H3ModQ} (hq : q ∈ W)
    (he : 0 < e) (hU : IsOpen U) (hc : f1IsConic U)
    (ha : AnalyticOnNhd ℂ f (h3Tube Vs r θ)) (hb : AnalyticOnNhd ℂ g (h3Tube Vt z w))
    (hf : ∀ p ∈ h3Tube Vs r θ, ∀ c : ℂ, c ≠ 0 → f (p.1,c • p.2) = ((f p).1,c • (f p).2))
    (hg : ∀ p ∈ h3Tube Vt z w, ∀ c : ℂ, c ≠ 0 → g (p.1,c • p.2) = ((g p).1,c • (g p).2))
    (os : IsOpen Vs) (ot : IsOpen Vt)
    (hs : h1ChosenStraighteningAxisV1 q 1 ∈ h3Tube Vs r θ)
    (ht : h1ChosenStraighteningAxisV1 q 1 ∈ h3Tube Vt z w)
    (hsU : f (h1ChosenStraighteningAxisV1 q 1) ∈ U)
    (htU : g (h1ChosenStraighteningAxisV1 q 1) ∈ U) :
    ∃ δ > 0, δ ≤ e ∧ ball q δ ⊆ W ∧
      MapsTo f (h3Tube (ball q δ) δ δ) U ∧ MapsTo g (h3Tube (ball q δ) δ δ) U := by
  let B := (h3Tube Vs r θ ∩ f ⁻¹' U) ∩ (h3Tube Vt z w ∩ g ⁻¹' U)
  have bo : IsOpen B := (ha.continuousOn.isOpen_inter_preimage
    (chosen_isOpen_h3Tube os _ _) hU).inter
      (hb.continuousOn.isOpen_inter_preimage (chosen_isOpen_h3Tube ot _ _) hU)
  have bc : f1IsConic B := by
    intro p hp c h
    refine ⟨⟨chosen_isConic_h3Tube _ _ _ p hp.1.1 c h,?_⟩,
      ⟨chosen_isConic_h3Tube _ _ _ p hp.2.1 c h,?_⟩⟩
    · change f (p.1,c • p.2) ∈ U
      rw [hf p hp.1.1 c h]; exact hc _ hp.1.2 c h
    · change g (p.1,c • p.2) ∈ U
      rw [hg p hp.2.1 c h]; exact hc _ hp.2.2 c h
  obtain ⟨δ,hδ,hle,_,hW,hD⟩ :=
    small_bounded bo bc hw hq ⟨⟨hs,hsU⟩,ht,htU⟩ he he
  exact ⟨δ,hδ,hle,hW,fun _ h => (hD h).1.2,fun _ h => (hD h).2.2⟩

private theorem to_axis {z : F1PhasePt} (h : z ∈ h3Lambda0Set) :
    z = h1ChosenStraighteningAxisV1 (h3BaseQ z) (z.2 0) := by
  obtain ⟨h0,h1,h2,_⟩ := h
  refine Prod.ext (funext ?_) (funext ?_)
  · intro i
    fin_cases i
    · exact h0
    · rfl
    · rfl
  · intro i
    fin_cases i
    · rfl
    · exact h1
    · exact h2

set_option maxHeartbeats 1800000 in
theorem S_h_3_realized_module_coordinate_v5_v1
    (hEq : T_h_3_equal_axis_transfer_v5)
    (hRI : T_h_3_realized_inverse_v5)
    (hInv : T_h_4c2b_invert_chosen_straight_v1)
    (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hGr : T_h_1_chosen_straightening_germ_model_v1) :
    T_h_3_realized_module_coordinate_v5 := by
  intro D ι _ _ O i a ha p hp Y hU hStd q hq
  have hDom (z : H3ModQ) (hz : z ∈ a.V) (t : ℂ) (ht : t ≠ 0) :
      ((z 0,z 1),t) ∈ Y.modDom p.2 i :=
    (hStd.2.1 i _ t).mpr ⟨ht,(ha.axis p hp z hz t ht).1⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hchosen,_⟩ := id hStd
  obtain ⟨Vs₀,rs₀,θs₀,φ,k,I,K,h⟩ := hchosen i _ (hDom q hq 1 one_ne_zero)
  obtain ⟨Vs,rs,θs,U,φ',k',_,_,_,os,_,hqS,hrs,hθs,_,ou,cu,huU,hlift,
    an,an',toU,toS,left,right,hom,hom',lio,ax,kF,kR,kl,kr,hi⟩ :=
    hInv hU hStd i (q 0,q 1) Vs₀ rs₀ θs₀ φ k I K h
  let S : H1ChosenStraighteningPhaseInverseV1 Vs rs θs φ :=
    ⟨U,φ',ou,cu,an',toU,toS,left,right,hom'⟩
  let s : H1ChosenStraighteningOperatorInverseV1 S k := ⟨k',kF,kR,kl,kr⟩
  obtain ⟨T,t,_,_,_,_,up⟩ :=
    hRI O i a ha p hp a.V a.z a.θ ha.angles (Subset.refl _) ha.pos le_rfl ha.slope le_rfl
  have han : AnalyticOnNhd ℂ (a.f p) (h3Tube a.V a.z a.θ) := by
    intro z hz
    exact (ha.pair.analytic _ ⟨hp,hz⟩).comp
      (f := fun v : F1PhasePt => (p,v)) (analyticAt_const.prod analyticAt_id)
  have hax (w : H3ModQ) (hw : w ∈ Vs) :
      ∃ u : ℂ, u ≠ 0 ∧ φ (h1ChosenStraighteningAxisV1 w 1) =
        f1ContactToPhase (atlasCoord Y.phiY
          (Y.Q p.2 (Y.modPatch i).1 (Y.modPatch i).2 (w 0,w 1)) i) u :=
    ax _ (chosen_axis_mem hw hrs hθs one_ne_zero)
  have hq' : q ∈ Vs := by simpa only [vector_eta] using hqS
  obtain ⟨V,e,τ,σ,ho,hqV,hV,he,he1,he2,he3,he4,_,hW⟩ :=
    hEq S T s t q os ha.angles ⟨hq,hq'⟩ hrs hθs ha.pos ha.slope an han lio
      (fun z hz => (ha.pair.regular p hp z hz (ha.maps p hp hz)).2.2)
      hom (ha.pair.scales p hp) (fun x hx => by
        obtain ⟨u,hu,hx1⟩ := hax x hx.2
        obtain ⟨v,hv,hx2⟩ := (ha.axis p hp x hx.1 1 one_ne_zero).2
        exact ⟨_,u,v,hu,hv,hx1,hx2⟩)
  obtain ⟨b,hb,hbV⟩ := Metric.isOpen_iff.mp ho q hqV
  let B := ball q b
  have hBA : B ⊆ a.V := fun _ hx => (hV (hbV hx)).1
  have hBS : B ⊆ Vs := fun _ hx => (hV (hbV hx)).2
  obtain ⟨T',t',t1,t2,t3,t4,t5⟩ := hRI O i a ha p hp B e e isOpen_ball hBA he he3 he he4
  have hbo : IsOpen B := isOpen_ball
  have hBc : IsPreconnected B := (convex_ball _ _).isPreconnected
  have hqb : q ∈ B := mem_ball_self hb
  let F := fun v => τ (I v)
  let G := fun v => K (σ v)
  have hcone (W : Set H3ModQ) (hw : W ⊆ B) :
      h1SymbolCone W ⊆ Y.modDom p.2 i :=
    fun x hx => (hStd.2.1 i x.1 x.2).mpr ⟨hx.2,(ha.axis p hp _ (hBA (hw hx.1)) x.2 hx.2).1⟩
  have hTL : OpModDomLiftsInto Y p.2 i T'.U (h1SymbolCone B) := by
    refine ⟨T'.open_U,T'.conic_U,t4,h4c2_isOpen_opCone hbo,initial_cone_hom B,
      hcone _ (Subset.refl _),?_⟩
    intro z hz
    obtain ⟨hh,u,hu,heq⟩ := ha.axis p hp _ (hBA hz.1) 1 one_ne_zero
    have hzT := T'.into_U (chosen_axis_mem hz.1 he he one_ne_zero).1
    erw [heq] at hzT
    exact ⟨hh, move_scale _ T'.conic_U hu hzT hz.2⟩

  have hFt : H1ChosenStraighteningV1 Y p.2 i (q 0,q 1) B e e (a.f p) (a.up p) F G := by
    have hm := monoTube hBA he3 he4
    refine ⟨hbo,hBc,by simpa only [vector_eta] using hqb,he,he,fun z hz => hDom z (hBA hz),
      han.mono hm,fun _ hz => t4 (T'.into_U hz),fun z hz => ha.pair.scales p hp z (hm hz),
      fun z hz => (ha.pair.regular p hp z (hm hz) (ha.maps p hp (hm hz))).2.2,?_,t5,?_⟩
    · intro z hz
      obtain ⟨u,hu,hj⟩ := (ha.axis p hp _ (hBA hz.1.2.1) (z.2 0) hz.1.1).2
      exact ⟨u,hu,(congrArg (a.f p) (to_axis hz.2)).trans hj⟩
    intro W hw hwB
    have hwd : {pt ∈ Y.modDom p.2 i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ W} = h1SymbolCone W := by
      ext z
      exact ⟨fun hz => ⟨hz.2,((hStd.2.1 i z.1 z.2).mp hz.1).1⟩, fun hz => ⟨hcone W hwB hz,hz.1⟩⟩
    dsimp only
    rw [hwd]
    have hlin (L : Set H3ModQ) (o : IsOpen L) (sub : L ⊆ W) (δ : ℝ) (hδ : 0 < δ) (hle : δ ≤ e) :
        h4IsOpModSemiOn (h3Tube L δ δ) (h1SymbolCone L) (h1SymbolCone L)
          h4GermStdModAct h4GermStdModAct (fun P => a.up p (k' P)) τ ∧
        h4IsOpModSemiOn (h3Tube L δ δ) (h1SymbolCone L) (h1SymbolCone L)
          h4GermStdModAct h4GermStdModAct (fun P => k (t.inv P)) σ := by
      have law := (hW L o ((sub.trans hwB).trans hbV)).2
      constructor
      · apply allSemi o
        intro z hz
        obtain ⟨r,hr,_,_,_,_,hl,_⟩ := law z hz δ hδ hle
        exact ⟨r,hr,hl⟩
      · apply allSemi o
        intro z hz
        obtain ⟨r,hr,_,_,_,_,_,hl⟩ := law z hz δ hδ hle
        exact ⟨r,hr,hl⟩
    have hh := hi W hw (hwB.trans hBS)
    obtain ⟨h1,h2,h3,h4,h5,_⟩ := hh
    have h6 := (hW W hw (hwB.trans hbV)).1
    obtain ⟨a1,a2,a3,a4,_⟩ := (hlin W hw (Subset.refl _) e he le_rfl).1
    obtain ⟨b1,b2,b3,b4,_⟩ := (hlin W hw (Subset.refl _) e he le_rfl).2
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro d v w hv hw' hEq'
      exact ⟨a1 d _ _ (h4 d v hv).1 (h4 d w hw').1 (h1 d v w hv hw' hEq').1,
        (h1 d _ _ (b4 d _ hv) (b4 d _ hw') (b1 d v w hv hw' hEq')).2⟩
    · intro d v w hv hw'
      have hv' := (h4 d v hv).1
      have hw'' := (h4 d w hw').1
      have hk := opMod_add_analytic_on_initial_cone hv hw'
      have hbv := b4 d v hv
      have hbw := b4 d w hw'
      exact ⟨eqMod_trans
        (a1 d _ _ (h4 d _ hk).1 (opMod_add_analytic_on_initial_cone hv' hw'') (h2 d v w hv hw').1)
        (a2 d _ _ hv' hw''),
        eqMod_trans (h1 d _ _ (b4 d _ hk) (opMod_add_analytic_on_initial_cone hbv hbw)
          (b2 d v w hv hw')).2 (h2 d _ _ hbv hbw).2⟩
    · intro d c v hv
      have hv' := (h4 d v hv).1
      have hv'' := b4 d v hv
      have hc := opMod_smul_analytic_on_initial_cone c hv
      exact ⟨eqMod_trans
        (a1 d _ _ (h4 d _ hc).1 (opMod_smul_analytic_on_initial_cone c hv') (h3 d c v hv).1)
        (a3 d c _ hv'),
        eqMod_trans (h1 d _ _ (b4 d _ hc) (opMod_smul_analytic_on_initial_cone c hv'')
          (b3 d c v hv)).2 (h3 d c _ hv'').2⟩
    · intro d v hv
      exact ⟨a4 d _ (h4 d _ hv).1,(h4 d _ (b4 d _ hv)).2⟩
    · intro d v hv
      have hv' := (h4 d v hv).1
      have hv'' := b4 d v hv
      exact ⟨eqMod_trans
        (h1 d _ _ (b4 d _ (a4 d _ hv')) hv' (h6 d _ hv').1).2 (h5 d _ hv).1,
        eqMod_trans (a1 d _ _ (h4 d _ (h4 d _ hv'').2).1 hv'' (h5 d _ hv'').2) (h6 d v hv).2⟩

    · intro D' z θ hz _ hθ _ hDo hDc hDU hMap m d P v hP hv n y hy
      let X := D' ∩ U
      have xo : IsOpen X := hDo.inter ou
      have xc : f1IsConic X := fun u hu c hc => ⟨hDc _ hu.1 _ hc,cu _ hu.2 _ hc⟩
      have hS' := hwB.trans hBS
      have hA' := hwB.trans hBA
      let u : H3ModQ := ![y.1.1,y.1.2]
      have hyW : u ∈ W := hy.1
      have hsrc := chosen_axis_mem (hS' hyW) hrs hθs one_ne_zero
      have htgt := chosen_axis_mem (hA' hyW) ha.pos ha.slope one_ne_zero
      obtain ⟨us,hus,es⟩ := hax u (hS' hyW)
      obtain ⟨ut,hut,et⟩ := (ha.axis p hp u (hA' hyW) 1 one_ne_zero).2
      have Hs := toU hsrc.1
      have Ht := hMap (chosen_axis_mem hyW hz hθ one_ne_zero).1
      have hsX : φ (h1ChosenStraighteningAxisV1 u 1) ∈ X := by
        refine ⟨?_,Hs⟩
        rw [es]; erw [et] at Ht
        exact move_scale _ hDc hut Ht hus
      have htX : a.f p (h1ChosenStraighteningAxisV1 u 1) ∈ X := by
        refine ⟨Ht,?_⟩
        erw [et]; rw [es] at Hs
        exact move_scale _ cu hus Hs hut
      obtain ⟨δ,hδ,hδe,hLW,hms,hmt⟩ := both_images hw hyW he xo xc an han hom
        (ha.pair.scales p hp) os ha.angles hsrc.1 htgt.1 hsX htX
      let L := ball u δ
      let C := h3Tube L δ δ
      have hLo : IsOpen L := isOpen_ball
      have hLS := hLW.trans hS'
      have hLA := hLW.trans hA'
      have hC : IsOpen C := chosen_isOpen_h3Tube hLo _ _
      have hc : f1IsConic C := chosen_isConic_h3Tube _ _ _
      have hLC : C ⊆ h3Tube Vs rs θs := monoTube hLS (hδe.trans he1) (hδe.trans he2)
      have hAC : C ⊆ h3Tube a.V a.z a.θ := monoTube hLA (hδe.trans he3) (hδe.trans he4)
      let A := h1SymbolCone L
      have hAo : IsOpen A := h4c2_isOpen_opCone hLo
      have hAA : A ⊆ h1SymbolCone W := cone_mono hLW
      have hpt : y ∈ A := ⟨mem_ball_self hδ,hy.2⟩
      have hvL : opModIsAnalytic d A v := h4c2_opModIsAnalytic_mono hAo hAA hv
      have hPX : f1ZIsAnalytic m X P := initial_symbol_analytic_mono xo xc inter_subset_left hP
      have hXS : X ⊆ U := inter_subset_right
      have hLift : OpModDomLiftsInto Y p.2 i X A := by
        refine ⟨xo,xc,hXS.trans huU,hAo,initial_cone_hom _,hcone L (hLW.trans hwB),?_⟩
        intro pt hpt'
        obtain ⟨ha',c,hc',heq⟩ := ha.axis p hp _ (hLA hpt'.1) 1 one_ne_zero
        have hZ := hmt (chosen_axis_mem hpt'.1 hδ hδ one_ne_zero).1
        erw [heq] at hZ
        exact ⟨ha',move_scale _ xc hc' hZ hpt'.2⟩
      have hAct := hStd.2.2.2.2.2.1 i X A m d P v hLift hPX hvL
      have hIL := hi L hLo hLS
      have hIv := (hIL.2.2.2.1 d v hvL).1
      have hIp := (hIL.2.2.2.1 _ _ hAct).1
      have hIx := hIL.2.2.2.2.2 X δ δ hδ (hδe.trans he1) hδ (hδe.trans he2)
        xo xc hXS hms m d P v hPX hvL
      have hK := (kF X C xo xc hXS hC hc hLC hms).2.2.2.2.1 m P hPX |>.1
      have hInvK := kl X xo xc hXS m P hPX
      have hBack : f1ZIsAnalytic m X (k' (k P)) := by
        have hAll : IsOpen (h3Tube Vs rs θs) := chosen_isOpen_h3Tube os rs θs
        have hCon : f1IsConic (h3Tube Vs rs θs) := chosen_isConic_h3Tube _ _ _
        let Z := h3Tube Vs rs θs ∩ φ ⁻¹' X
        have hZ : IsOpen Z := an.continuousOn.isOpen_inter_preimage hAll xo
        have hcZ : f1IsConic Z := by
          intro b' hb' c hh'
          refine ⟨hCon b' hb'.1 c hh',?_⟩
          change φ (b'.1,c • b'.2) ∈ X
          rw [hom b' hb'.1 c hh']; exact xc _ hb'.2 c hh'
        have hzS : Z ⊆ h3Tube Vs rs θs := inter_subset_left
        have hkZ := (kF X Z xo xc hXS hZ hcZ hzS (fun _ h' => h'.2)).2.2.2.2.1 m P hPX |>.1
        exact (kR Z X hZ hcZ hzS xo xc hXS (fun b' hb' => ⟨toS (hXS hb'),by
          change φ (φ' b') ∈ X; rw [right _ (hXS hb')]; exact hb'⟩)).2.2.2.2.1 m (k P) hkZ |>.1
      have hUp := up X C xo xc (hXS.trans huU) hC hc hAC hmt
      have hLeft := (hUp.2.2.2.2.1 m _ hBack).1
      have hRight := (hUp.2.2.2.2.1 m P hPX).1
      have hUpEq := hUp.1 (k' (k P)) P hInvK
      have hACt := hB.2.2.1 C A hC hc hAo (initial_cone_hom L)
        (fun p' hp' => (chosen_axis_mem hp'.1 hδ hδ hp'.2).1)
      have hShift := hB.1.2.2 L δ δ A m d (k P) (I v) hLo hδ hδ hAo
        (fun _ hh' => ⟨hh'.2,hh'.1⟩) hK hIv
      have hτ := (hlin L hLo hLW δ hδ hδe).1
      have hτv := hτ.2.2.2.1 d _ hIv
      have heq := hτ.1 (m+d) _ _ hIp (hACt.2.1 m d (k P) _ hK hIv)
        (fun j w hw' => (hIx j w hw').trans (hShift j w hw').symm)
      have hh' := hτ.2.2.2.2 m d (k P) (I v) hK hIv
      have heq' := hACt.1 m d _ _ _ _ hLeft hRight hτv hτv hUpEq (fun _ _ _ => rfl)
      have hShift' := hB.1.2.2 L δ δ A m d _ _ hLo hδ hδ hAo
        (fun _ hh' => ⟨hh'.2,hh'.1⟩) hRight hτv
      exact (heq n y hpt).trans ((hh' n y hpt).trans ((heq' n y hpt).trans (hShift' n y hpt)))
  exact ⟨B,e,F,G,hbo,hBc,hqb,hBA,he,he3,he4,hFt,T',t',t1,t2,t3,hTL,
    hGr (q 0,q 1) B e e (a.f p) (a.up p) F G hStd hFt T' t' hTL⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
