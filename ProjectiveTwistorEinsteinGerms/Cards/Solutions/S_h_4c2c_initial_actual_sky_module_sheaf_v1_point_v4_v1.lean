module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_initial_actual_sky_module_sheaf_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_initial_actual_sky_module_locality_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix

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

private theorem initial_mod_analytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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

private theorem angular_back (β σ : P1P1Chart) (u : H3ModQ) (w : H3ModQ) :
    let χ (q : H3ModQ) := let t := p1p1Coord β σ ((q+u) 0,(q+u) 1); (![t.1,t.2] : H3ModQ)
    let χInv (q : H3ModQ) := let t := p1p1Coord σ β (q 0,q 1); (![t.1,t.2] : H3ModQ)-u
    χ (χInv w) = w := by
  dsimp only
  rw [sub_add_cancel]
  have h : p1p1Coord β σ (p1p1Coord σ β (w 0,w 1)) = (w 0,w 1) := by
    refine Prod.ext ?_ ?_
    · by_cases he : β.1 = σ.1 <;> simp [p1p1Coord,p1FactorCoord,he,eq_comm]
    · by_cases he : β.2 = σ.2 <;> simp [p1p1Coord,p1FactorCoord,he,eq_comm]
  change (![ (p1p1Coord β σ (p1p1Coord σ β (w 0,w 1))).1,
    (p1p1Coord β σ (p1p1Coord σ β (w 0,w 1))).2] : H3ModQ) = w
  rw [h,vector_eta]

private theorem cone_mono {V W : Set H3ModQ} (h : V ⊆ W) : h1SymbolCone V ⊆ h1SymbolCone W :=
  fun _ hp => ⟨h hp.1,hp.2⟩

private theorem phase_axis_scale (q : H3ModQ) (t c : ℂ) :
    ((h1ChosenStraighteningAxisV1 q t).1,c • (h1ChosenStraighteningAxisV1 q t).2) =
      h1ChosenStraighteningAxisV1 q (c*t) := by
  refine Prod.ext rfl (funext ?_)
  intro k
  fin_cases k <;> simp [h1ChosenStraighteningAxisV1,Pi.smul_apply,smul_eq_mul]

private theorem eqMod_trans {W : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (h : opModEqOn W a b) (h' : opModEqOn W b c) : opModEqOn W a c :=
  fun n p hp => (h n p hp).trans (h' n p hp)

set_option maxHeartbeats 2000000 in
theorem S_h_4c2c_initial_actual_sky_module_sheaf_v1_point_v4_v1
    (hNear : T_h_4c2c_initial_actual_sky_module_locality_v1_point_v4)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2c_initial_actual_sky_module_sheaf_v1_point_v4 := by
  intro ι Lam O hO x₀ hLocal β u₀ i G U X Q hU hUc hX hXc hCenter hn₁ hn₂ σ q₀ χ χInv j J
    V rZ rTh s straight iso isoInv hS
  obtain ⟨V_old,zold,θold,P_s,K_s,VS,VA,zs,θs,za,θa,τ,τInv,hVs,hVa,hVsV,hχ0,h0,
    hzs,hzsZ,hθs,hθsTh,hza,hθa,hTsOld,hTaU,hPO,hsMaps,hjMaps,hΦMaps,hΦan,hΦIan,
    hΦhom,hΦIhom,hAxis,hOp,hOpInv,hOpBoth,hGen,hMatched,hNearLaw⟩ :=
      hNear ι Lam O hO x₀ hLocal β u₀ i G U X Q hU hUc hX hXc hCenter hn₁ hn₂
        V rZ rTh s straight iso isoInv hS
  let jInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
  let Φ := P_s.inv ∘ j
  let ΦInv := jInv ∘ s
  let F := τ ∘ iso
  let FInv := isoInv ∘ τInv
  let Ts := h3Tube VS zs θs
  let Ta := h3Tube VA za θa
  let omega := fun q => (G.d (0,q,0) * (s (h1ChosenStraighteningAxisV1 (χ q) 1)).2 0)⁻¹
  refine ⟨V_old,zold,θold,P_s,K_s,VS,VA,zs,θs,za,θa,τ,τInv,
    hVs,hVa,hVsV,hχ0,h0,hzs,hzsZ,hθs,hθsTh,hza,hθa,hTsOld,hTaU,hPO,hsMaps,hjMaps,
    hΦMaps,hΦan,hΦIan,hΦhom,hΦIhom,hAxis,hOp,hOpInv,hOpBoth,hGen,hMatched,?_⟩
  intro S A hSo hSV hAo hAV hχSA hχAS D C hDo hDc hDPX hCo hCc hCT hjD hjIC hCaxis Ws Wt hLift
  have hWso : IsOpen Ws := h4c2_isOpen_opCone hSo
  have hWto : IsOpen Wt := h4c2_isOpen_opCone hAo
  have hSoV := hSV.trans hVsV
  obtain ⟨W₀,hW₀,_,_,hLocalAt⟩ := hLocal
  have hStd := (hLocalAt x₀ (mem_of_mem_nhds hW₀)).2.2.1
  have hsAn : AnalyticOnNhd ℂ s Ts := hS.2.2.2.2.2.2.1.mono
    (monoTube hVsV hzsZ hθsTh)
  have hsHom (p : F1PhasePt) (hp : p ∈ Ts) (c : ℂ) (hc : c ≠ 0) :
      s (p.1,c • p.2) = ((s p).1,c • (s p).2) :=
    hS.2.2.2.2.2.2.2.2.1 p (monoTube hVsV hzsZ hθsTh hp) c hc
  have hAxisF (q : H3ModQ) (hq : q ∈ VA) (t : ℂ) (ht : t ≠ 0) :
      Φ (h1ChosenStraighteningAxisV1 q t) = h1ChosenStraighteningAxisV1 (χ q) (omega q*t) :=
    (hAxis q hq t ht).2.1
  have hAxisI (q : H3ModQ) (hq : q ∈ VA) (t : ℂ) (ht : t ≠ 0) :
      ΦInv (h1ChosenStraighteningAxisV1 (χ q) (omega q*t)) = h1ChosenStraighteningAxisV1 q t :=
    (hAxis q hq t ht).2.2.1
  have homF (p : F1PhasePt) (hp : p ∈ Ta) (c : ℂ) (hc : c ≠ 0) :
      Φ (p.1,c • p.2) = ((Φ p).1,c • (Φ p).2) := hΦhom p hp c hc
  have homI (p : F1PhasePt) (hp : p ∈ Ts) (c : ℂ) (hc : c ≠ 0) :
      ΦInv (p.1,c • p.2) = ((ΦInv p).1,c • (ΦInv p).2) := hΦIhom p hp c hc
  have hAxisNonzero (q : H3ModQ) (hq : q ∈ VA) : omega q ≠ 0 := by
    have h := hΦMaps (chosen_axis_mem hq hza hθa one_ne_zero).1
    change Φ (h1ChosenStraighteningAxisV1 q 1) ∈ Ts at h
    rw [hAxisF q hq 1 one_ne_zero] at h
    have hn : omega q * 1 ≠ 0 := h.1
    simpa only [mul_one] using hn
  have hOldAxis (w : H3ModQ) (hw : w ∈ S) :
      s (h1ChosenStraighteningAxisV1 w 1) ∈ D := by
    let q := (w 0,w 1)
    let p := (q,(1 : ℂ))
    have hp : p ∈ Ws := ⟨by change (![w 0,w 1] : H3ModQ) ∈ S; rwa [vector_eta],one_ne_zero⟩
    have hl := (hLift.2.2.2.2.2.2 p hp).2
    let a := h1ChosenStraighteningAxisV1 w 1
    obtain ⟨t,ht,he⟩ := hS.2.2.2.2.2.2.2.2.2.2.1 a (chosen_axis_mem (hSoV hw) hS.2.2.2.1 hS.2.2.2.2.1 one_ne_zero)
    change s a = f1ContactToPhase (atlasCoord O.phiY
      (O.Q x₀ (O.modPatch i).1 (O.modPatch i).2 q) i) t at he
    rw [he]
    have H := hDc _ hl t ht
    rw [h4c2_f1ContactToPhase_smul,mul_one] at H
    exact H
  have hBaseAxis (q : H3ModQ) (t : ℂ) : h3BaseQ (h1ChosenStraighteningAxisV1 q t) = q := vector_eta q
  have hPerForward : ∀ q ∈ A, ∃ (Bs Bt : Set H3ModQ) (r t : ℝ),
      IsOpen Bs ∧ IsOpen Bt ∧ Bs ⊆ S ∧ Bt ⊆ A ∧ q ∈ Bt ∧
      0 < r ∧ r ≤ zs ∧ r ≤ θs ∧ 0 < t ∧ t ≤ za ∧ t ≤ θa ∧
      MapsTo s (h3Tube Bs r r) D ∧ MapsTo χ Bt Bs ∧
      MapsTo Φ (h3Tube Bt t t) (h3Tube Bs r r) := by
    intro q hq
    let w := χ q
    have hw : w ∈ S := hχSA hq
    let D_s := Ts ∩ s ⁻¹' D
    have hDsO : IsOpen D_s := hsAn.continuousOn.isOpen_inter_preimage (chosen_isOpen_h3Tube hVs _ _) hDo
    have hDsC : f1IsConic D_s := by
      intro p hp c hc
      refine ⟨chosen_isConic_h3Tube _ _ _ _ hp.1 _ hc,?_⟩
      change s (p.1,c • p.2) ∈ D
      rw [hsHom _ hp.1 _ hc]
      exact hDc _ hp.2 _ hc
    have hwD : h1ChosenStraighteningAxisV1 w 1 ∈ D_s :=
      ⟨(chosen_axis_mem (hSV hw) hzs hθs one_ne_zero).1,hOldAxis w hw⟩
    obtain ⟨r,hr,hrz,hrθ,hrS,hrD⟩ := small_bounded hDsO hDsC hSo hw hwD hzs hθs
    let Bs := Metric.ball w r
    let Us := h3Tube Bs r r
    let D_t := C ∩ Φ ⁻¹' Us
    have hDtO : IsOpen D_t := (hΦan.mono hCT).continuousOn.isOpen_inter_preimage hCo
      (chosen_isOpen_h3Tube Metric.isOpen_ball _ _)
    have hDtC : f1IsConic D_t := by
      intro p hp c hc
      refine ⟨hCc _ hp.1 _ hc,?_⟩
      change Φ (p.1,c • p.2) ∈ Us
      rw [homF p (hCT hp.1) c hc]
      exact chosen_isConic_h3Tube _ _ _ _ hp.2 _ hc
    have hqD : h1ChosenStraighteningAxisV1 q 1 ∈ D_t := by
      refine ⟨hCaxis q hq 1 one_ne_zero,?_⟩
      change Φ (h1ChosenStraighteningAxisV1 q 1) ∈ Us
      rw [hAxisF q (hAV hq) 1 one_ne_zero]
      exact (chosen_axis_mem (Metric.mem_ball_self hr) hr hr
        (mul_ne_zero (hAxisNonzero q (hAV hq)) one_ne_zero)).1
    obtain ⟨t,ht,htz,htθ,htA,htD⟩ := small_bounded hDtO hDtC hAo hq hqD hza hθa
    let Bt := Metric.ball q t
    refine ⟨Bs,Bt,r,t,Metric.isOpen_ball,Metric.isOpen_ball,hrS,htA,Metric.mem_ball_self ht,
      hr,hrz,hrθ,ht,htz,htθ, fun _ hp => (hrD hp).2,?_, fun _ hp => (htD hp).2⟩
    intro q' hq'
    have hh := (htD (chosen_axis_mem hq' ht ht one_ne_zero).1).2
    change Φ (h1ChosenStraighteningAxisV1 q' 1) ∈ Us at hh
    rw [hAxisF q' (hAV (htA hq')) 1 one_ne_zero] at hh
    simpa only [hBaseAxis] using hh.2.1
  have hFsome : ∀ q ∈ A, ∃ Bs Bt : Set H3ModQ, IsOpen Bs ∧ IsOpen Bt ∧
      Bs ⊆ S ∧ Bt ⊆ A ∧ q ∈ Bt ∧
      h4IsOpModSemiOn D (h1SymbolCone Bs) (h1SymbolCone Bt)
        (O.modAct x₀ i) h4GermStdModAct Q.k F := by
    intro q hq
    obtain ⟨Bs,Bt,r,t,hs,ht,hsS,htA,hqB,hr,hrz,hrθ,htp,htz,htθ,hms,hmc,hmf⟩ := hPerForward q hq
    have h := hNearLaw Bs Bt r r t t hs (hsS.trans hSV) ht (htA.trans hAV)
      hr hrz hr hrθ htp htz htp htθ
    exact ⟨Bs,Bt,hs,ht,hsS,htA,hqB,h.2.2.1 D hDo hDc (hDPX.trans inter_subset_left) hms hmc hmf⟩
  have hF : h4IsOpModSemiOn D Ws Wt (O.modAct x₀ i) h4GermStdModAct Q.k F := by
    have narrow (d : ℤ) (Bs : Set H3ModQ) (hBs : IsOpen Bs) (hbs : Bs ⊆ S)
        (v : OpModSec) (hv : opModIsAnalytic d Ws v) : opModIsAnalytic d (h1SymbolCone Bs) v :=
      h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBs) (cone_mono hbs) hv
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro d v w hv hw hEq k p hp
      obtain ⟨Bs,Bt,hs,_,hsS,_,hBt,hFq⟩ := hFsome _ hp.1
      exact hFq.1 d v w (narrow d Bs hs hsS v hv) (narrow d Bs hs hsS w hw)
        (fun l u hu => hEq l u (cone_mono hsS hu)) k p ⟨hBt,hp.2⟩
    · intro d v w hv hw k p hp
      obtain ⟨Bs,Bt,hs,_,hsS,_,hBt,hFq⟩ := hFsome _ hp.1
      exact hFq.2.1 d v w (narrow d Bs hs hsS v hv) (narrow d Bs hs hsS w hw) k p ⟨hBt,hp.2⟩
    · intro d c v hv k p hp
      obtain ⟨Bs,Bt,hs,_,hsS,_,hBt,hFq⟩ := hFsome _ hp.1
      exact hFq.2.2.1 d c v (narrow d Bs hs hsS v hv) k p ⟨hBt,hp.2⟩
    · intro d v hv
      apply h4c2_opModIsAnalytic_of_local hWto (initial_cone_hom A)
      intro q hq
      obtain ⟨Bs,Bt,hs,ht,hsS,_,hBt,hFq⟩ := hFsome _ hq.1
      exact ⟨Bt,F v,ht,hBt,hFq.2.2.2.1 d v (narrow d Bs hs hsS v hv),fun _ _ _ => rfl⟩
    · intro m d P v hP hv k p hp
      obtain ⟨Bs,Bt,hs,_,hsS,_,hBt,hFq⟩ := hFsome _ hp.1
      exact hFq.2.2.2.2 m d P v hP (narrow d Bs hs hsS v hv) k p ⟨hBt,hp.2⟩
  have hPerInverse : ∀ w ∈ S, ∃ (Bs : Set H3ModQ) (r : ℝ),
      IsOpen Bs ∧ Bs ⊆ S ∧ w ∈ Bs ∧ 0 < r ∧ r ≤ zs ∧ r ≤ θs ∧
      MapsTo ΦInv (h3Tube Bs r r) (h3Tube A za θa) := by
    intro w hw
    let q := χInv w
    have hq : q ∈ A := hχAS hw
    have he : χ q = w := angular_back β σ u₀ w
    have hn := hAxisNonzero q (hAV hq)
    have hUnit (p : H3ModQ) (hp : p ∈ VA) :
        h1ChosenStraighteningAxisV1 (χ p) (omega p * 1) ∈ Ts := by
      have h := hΦMaps (chosen_axis_mem hp hza hθa one_ne_zero).1
      change Φ (h1ChosenStraighteningAxisV1 p 1) ∈ Ts at h
      rwa [hAxisF p hp 1 one_ne_zero] at h
    have hInvAt : ΦInv (h1ChosenStraighteningAxisV1 w 1) =
        h1ChosenStraighteningAxisV1 q ((omega q)⁻¹) := by
      let p := h1ChosenStraighteningAxisV1 (χ q) (omega q * 1)
      have h := homI p (hUnit q (hAV hq)) (omega q)⁻¹ (inv_ne_zero hn)
      have hScale : (p.1,(omega q)⁻¹ • p.2) = h1ChosenStraighteningAxisV1 w 1 := by
        change ((h1ChosenStraighteningAxisV1 (χ q) (omega q*1)).1,
          (omega q)⁻¹ • (h1ChosenStraighteningAxisV1 (χ q) (omega q*1)).2) = _
        rw [phase_axis_scale, mul_one, inv_mul_cancel₀ hn,he]
      have hP : ΦInv p = h1ChosenStraighteningAxisV1 q 1 := hAxisI q (hAV hq) 1 one_ne_zero
      rw [hScale,hP,chosen_axis_scale] at h
      exact h
    let B := h3Tube A za θa
    let D' := Ts ∩ ΦInv ⁻¹' B
    have hD'o : IsOpen D' := hΦIan.continuousOn.isOpen_inter_preimage (chosen_isOpen_h3Tube hVs _ _)
      (chosen_isOpen_h3Tube hAo _ _)
    have hD'c : f1IsConic D' := by
      intro p hp c hc
      refine ⟨chosen_isConic_h3Tube _ _ _ _ hp.1 _ hc,?_⟩
      change ΦInv (p.1,c • p.2) ∈ B
      rw [homI p hp.1 c hc]
      exact chosen_isConic_h3Tube _ _ _ _ hp.2 _ hc
    have hw0 : h1ChosenStraighteningAxisV1 w 1 ∈ D' := by
      refine ⟨(chosen_axis_mem (hSV hw) hzs hθs one_ne_zero).1,?_⟩
      change ΦInv (h1ChosenStraighteningAxisV1 w 1) ∈ B
      rw [hInvAt]
      exact (chosen_axis_mem hq hza hθa (inv_ne_zero hn)).1
    obtain ⟨r,hr,hrz,hrθ,hrS,hrD⟩ := small_bounded hD'o hD'c hSo hw hw0 hzs hθs
    exact ⟨Metric.ball w r,r,Metric.isOpen_ball,hrS,Metric.mem_ball_self hr,hr,hrz,hrθ,fun _ hp => (hrD hp).2⟩
  have hFlin :
      (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
        opModEqOn Wt v w → opModEqOn Ws (FInv v) (FInv w)) ∧
      (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
        opModEqOn Ws (FInv (opModAdd v w)) (opModAdd (FInv v) (FInv w))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d Wt v →
        opModEqOn Ws (FInv (opModSmul c v)) (opModSmul c (FInv v))) ∧
      (∀ d w, opModIsAnalytic d Wt w → opModIsAnalytic d Ws (FInv w)) := by
    have hRsome (w : H3ModQ) (hw : w ∈ S) :
        ∃ Bs : Set H3ModQ, IsOpen Bs ∧ Bs ⊆ S ∧ w ∈ Bs ∧
        let W_b := h1SymbolCone Bs
        (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
          opModEqOn Wt v w → opModEqOn W_b (FInv v) (FInv w)) ∧
        (∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
          opModEqOn W_b (FInv (opModAdd v w)) (opModAdd (FInv v) (FInv w))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d Wt v →
          opModEqOn W_b (FInv (opModSmul c v)) (opModSmul c (FInv v))) ∧
        (∀ d w, opModIsAnalytic d Wt w → opModIsAnalytic d W_b (FInv w)) := by
      obtain ⟨Bs,r,hs,hsS,hwB,hr,hrz,hrθ,hm⟩ := hPerInverse w hw
      have h := hNearLaw Bs A r r za θa hs (hsS.trans hSV) hAo hAV hr hrz hr hrθ hza le_rfl hθa le_rfl
      exact ⟨Bs,hs,hsS,hwB,h.2.2.2.2.1 (hχAS.mono_left hsS) hm⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro d v w hv hw hEq k p hp
      obtain ⟨Bs,_,_,hpB,h⟩ := hRsome _ hp.1
      exact h.1 d v w hv hw hEq k p ⟨hpB,hp.2⟩
    · intro d v w hv hw k p hp
      obtain ⟨Bs,_,_,hpB,h⟩ := hRsome _ hp.1
      exact h.2.1 d v w hv hw k p ⟨hpB,hp.2⟩
    · intro d c v hv k p hp
      obtain ⟨Bs,_,_,hpB,h⟩ := hRsome _ hp.1
      exact h.2.2.1 d c v hv k p ⟨hpB,hp.2⟩
    · intro d v hv
      apply h4c2_opModIsAnalytic_of_local hWso (initial_cone_hom S)
      intro p hp
      obtain ⟨Bs,hs,_,hpB,h⟩ := hRsome _ hp.1
      exact ⟨Bs,FInv v,hs,hpB,h.2.2.2 d v hv,fun _ _ _ => rfl⟩
  have hLaws := hNearLaw S A zs θs za θa hSo hSV hAo hAV hzs le_rfl hθs le_rfl hza le_rfl hθa le_rfl
  have hLeft := hLaws.2.2.2.1 hχSA hχAS
  have hRight := hLaws.2.2.2.2.2.1 hχSA hχAS
  have hR : h4IsOpModSemiOn C Wt Ws h4GermStdModAct (O.modAct x₀ i) Q.kInv FInv := by
    refine ⟨hFlin.1,hFlin.2.1,hFlin.2.2.1,hFlin.2.2.2,?_⟩
    intro m d P w hP hw
    let P' := Q.kInv P
    let v := FInv w
    have hv : opModIsAnalytic d Ws v := hFlin.2.2.2 d w hw
    have hPT := hCT.trans hTaU
    have hP' : f1ZIsAnalytic m D P' :=
      (Q.inverse C D hCo hCc hPT hDo hDc (hDPX.trans inter_subset_right) hjIC).2.2.2.2.1 m P hP |>.1
    have hw' := hRight d w hw
    have hv' := hF.2.2.2.1 d v hv
    have hPcancel := Q.left_op C D hCo hCc hPT hDo hDc (hDPX.trans inter_subset_right) hjD hjIC m P hP
    have hPround := (Q.forward D C hDo hDc (hDPX.trans inter_subset_right) hCo hCc hPT hjD).2.2.2.2.1 m P' hP' |>.1
    let u := O.modAct x₀ i P' v
    have hu : opModIsAnalytic (m+d) Ws u := hStd.2.2.2.2.2.1 i D Ws m d P' v hLift hP' hv
    have hFu := hF.2.2.2.1 (m+d) u hu
    have htAct := hB2a.2.2.1 C Wt hCo hCc hWto (initial_cone_hom A)
      (fun p hp => hCaxis _ hp.1 p.2 hp.2)
    have hGoalA := htAct.2.1 m d P w hP hw
    have hA := hF.2.2.2.2 m d P' v hP' hv
    have hB := htAct.1 m d (Q.k P') P (F v) w hPround hP hv' hw hPcancel hw'
    have hEq := eqMod_trans hA hB
    exact eqMod_trans (fun k p hp => (hFlin.1 (m+d) _ _ hFu hGoalA hEq k p hp).symm)
      (hLeft (m+d) u hu)
  refine ⟨hF,hR,hLeft,hRight,?_,?_⟩
  · intro v hv q hq t ht
    obtain ⟨Bs,Bt,r,b,hs,hb,hsS,hbA,hqB,hr,hrz,hrθ,hbp,hbz,hbθ,_,hmc,hmf⟩ := hPerForward q hq
    have h := hNearLaw Bs Bt r r b b hs (hsS.trans hSV) hb (hbA.trans hAV)
      hr hrz hr hrθ hbp hbz hbp hbθ
    exact h.2.2.2.2.2.2.1 hmc hmf v
      (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hs) (cone_mono hsS) hv) q hqB t ht
  · intro Xr Vr R hx q hq t ht p hp v hrep han
    obtain ⟨Bs,Bt,r,b,hs,hb,hsS,hbA,hqB,hr,hrz,hrθ,hbp,hbz,hbθ,_,hmc,hmf⟩ := hPerForward q hq
    have h := hNearLaw Bs Bt r r b b hs (hsS.trans hSV) hb (hbA.trans hAV)
      hr hrz hr hrθ hbp hbz hbp hbθ
    exact h.2.2.2.2.2.2.2 hmc hmf Xr Vr R hx q hqB t ht hp v hrep
      (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hs) (cone_mono hsS) han)

end ProjectiveTwistorEinsteinGerms.Cards

end
