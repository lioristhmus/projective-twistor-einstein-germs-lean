module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_initial_overlap_ratio_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_realized_inverse_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_overlap_tau_root_ratio_v1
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

private theorem allSemi {W V : Set H3ModQ} {r : ℝ} {ψ : F1ZSym → F1ZSym}
    {F : OpModSec → OpModSec} (ho : IsOpen V)
    (h : ∀ q ∈ V, ∃ s > 0, h4IsOpModSemiOn (h3Tube W r r)
      (h1SymbolCone W) (h1SymbolCone (ball q s)) h4GermStdModAct h4GermStdModAct ψ F) :
    h4IsOpModSemiOn (h3Tube W r r) (h1SymbolCone W) (h1SymbolCone V)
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

private theorem on_smaller_window {ι : Type} {X : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {u : ℂ × ℂ} {A V : Set H3ModQ} {r R : ℝ}
    {f : F1PhasePt → F1PhasePt} {k : F1ZSym → F1ZSym} {F G : OpModSec → OpModSec}
    (st : H1ChosenStraighteningV1 X x i u A R R f k F G)
    (q : H3ModQ) (o : IsOpen V) (c : IsPreconnected V) (hq : q ∈ V)
    (hV : V ⊆ A) (hr : 0 < r) (hR : r ≤ R) :
    H1ChosenStraighteningV1 X x i (q 0,q 1) V r r f k F G := by
  obtain ⟨_,_,_,_,_,hd,ha,hm,hh,hl,hx,hk,hw⟩ := st
  have ht := monoTube hV hR hR
  refine ⟨o,c,by simpa only [vector_eta] using hq,hr,hr,fun b h => hd b (hV h),
    ha.mono ht,fun _ h => hm (ht h),fun z h => hh z (ht h),fun z h => hl z (ht h),
    fun z h => hx z ⟨ht h.1,h.2⟩,?_,?_⟩
  · intro U W ou cu hu ow cw hw' hmap
    exact hk U W ou cu hu ow cw (hw'.trans ht) hmap
  intro W ow hwV
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hw W ow (hwV.trans hV)
  exact ⟨h1,h2,h3,h4,h5,fun U r₁ r₂ h₁ h' h₂ h'' =>
    h6 U r₁ r₂ h₁ (h'.trans hR) h₂ (h''.trans hR)⟩

theorem S_h_3_initial_overlap_ratio_v5_v1 (hRI : T_h_3_realized_inverse_v5)
    (hR : T_h_1_actual_overlap_tau_root_ratio_v1) :
    T_h_3_initial_overlap_ratio_v5 := by
  intro D ι _ _ O i j a b ha hb p pa pb Y hstd Ξ hξ It Is zt zs ut us F G H K Q
    hFt hHs Vt Vs rt rs qt qs ot ct hqt htt hta os cs hqs hss hsb
    ht hrt htz htw hs hrs hsz hsw Ws Wt ov vo Φ χ L J hm an hom hφ hax ψ semi hJ hQ
  have ft := on_smaller_window hFt qt ot ct hqt htt ht hrt
  have fs := on_smaller_window hHs qs os cs hqs hss hs hrs
  obtain ⟨T,t,_,_,_,huT,_⟩ := hRI O i a ha p pa Vt rt rt ot hta ht htz ht htw
  obtain ⟨S,s,_,si,_,huS,_⟩ := hRI O j b hb p pb Vs rs rs os hsb hs hsz hs hsw
  have oT := chosen_isOpen_h3Tube ot rt rt
  have cT := chosen_isConic_h3Tube Vt rt rt
  let Z := h3Tube Vt rt rt ∩ Φ ⁻¹' (h3Tube Vs rs rs)
  have oZ : IsOpen Z := an.continuousOn.isOpen_inter_preimage oT (chosen_isOpen_h3Tube os rs rs)
  have cZ : f1IsConic Z := by
    intro w hw r hr
    refine ⟨cT _ hw.1 _ hr,?_⟩
    change Φ (w.1,r • w.2) ∈ h3Tube Vs rs rs
    rw [hom w hw.1 r hr]
    exact chosen_isConic_h3Tube Vs rs rs _ hw.2 r hr
  have memZ (q) (hq : q ∈ Vt) : h1ChosenStraighteningAxisV1 q 1 ∈ Z := by
    refine ⟨(chosen_axis_mem hq ht ht one_ne_zero).1,?_⟩
    change Φ _ ∈ h3Tube Vs rs rs
    rw [(hax q hq).2]
    exact (chosen_axis_mem (hm hq) hs hs (hax q hq).1).1
  have whole : h4IsOpModSemiOn (h3Tube Vs rs rs) Ws Wt
      h4GermStdModAct h4GermStdModAct ψ Q := by
    apply allSemi ot
    intro q hq
    obtain ⟨δ,hδ,hd,_,hw,hz⟩ := small_bounded oZ cZ ot hq (memZ q hq) ht ht
    exact ⟨δ,hδ,semi (ball q δ) δ isOpen_ball hw hδ hd
      (fun _ h => hm (hw h)) (fun _ h => (hz h).2)⟩
  let U := T.U ∩ T.inv ⁻¹' Z
  have ou : IsOpen U := T.analytic.continuousOn.isOpen_inter_preimage T.open_U oZ
  have cu : f1IsConic U := by
    intro w hw r hr
    refine ⟨T.conic_U _ hw.1 _ hr,?_⟩
    change T.inv (w.1,r • w.2) ∈ Z
    rw [T.homogeneous w hw.1 r hr]
    exact cZ _ hw.2 r hr
  have pin (y) (hy : y ∈ U) : y ∈ Y.OOp i j ∧ Ξ y ∈ S.U := by
    have e := hφ _ (T.into_tube hy.1)
    rw [T.right_inv y hy.1] at e
    exact ⟨e.1,e.2.symm ▸ S.into_U hy.2.2⟩
  have sub : U ⊆ Y.OOp i j := fun y hy => (pin y hy).1
  have toS : MapsTo Ξ U S.U := fun y hy => (pin y hy).2
  have op := hξ S.U U S.open_U S.conic_U huS ou cu sub toS
  have hLs : OpModDomLiftsInto Y p.2 j S.U Ws := by
    refine ⟨S.open_U,S.conic_U,huS,h4c2_isOpen_opCone os,initial_cone_hom Vs,?_,?_⟩
    · intro w hw
      exact (hstd.2.1 j w.1 w.2).mpr ⟨hw.2,(hb.axis p pb _ (hsb hw.1) w.2 hw.2).1⟩
    intro w hw
    obtain ⟨hc,u,hu,e⟩ := hb.axis p pb _ (hsb hw.1) 1 one_ne_zero
    have hy := S.into_U (chosen_axis_mem hw.1 hs hs one_ne_zero).1
    erw [e] at hy
    exact ⟨hc,move_scale _ S.conic_U hu hy hw.2⟩
  have hLt : OpModDomLiftsInto Y p.2 i U Wt := by
    refine ⟨ou,cu,fun _ h => huT h.1,h4c2_isOpen_opCone ot,initial_cone_hom Vt,?_,?_⟩
    · intro w hw
      exact (hstd.2.1 i w.1 w.2).mpr ⟨hw.2,(ha.axis p pa _ (hta hw.1) w.2 hw.2).1⟩
    intro w hw
    obtain ⟨hc,u,hu,e⟩ := ha.axis p pa _ (hta hw.1) 1 one_ne_zero
    let q : H3ModQ := ![w.1.1,w.1.2]
    have hy : a.f p (h1ChosenStraighteningAxisV1 q 1) ∈ U := by
      refine ⟨T.into_U (memZ q hw.1).1,?_⟩
      change T.inv (a.f p _) ∈ Z
      rw [T.left_inv _ (memZ q hw.1).1]
      exact memZ q hw.1
    change a.f p (![0,q 0,q 1], ![1,0,0]) ∈ U at hy
    erw [e] at hy
    exact ⟨hc,move_scale _ cu hu hy hw.2⟩
  have hsemi : h4IsOpModSemiOn (h3Tube Vs rs rs) Ws Wt
      h4GermStdModAct h4GermStdModAct (fun P => a.up p (Y.phiOp i j (s.inv P))) Q := by
    rw [si]; exact whole
  obtain ⟨c,hc,hv,hval,_⟩ := hR i j _ _ Vs Vt rs rs rt rt _ _ _ _ H K F G hstd fs ft
    S T s t U inter_subset_left hLs hLt ov vo sub toS op Q J hsemi hJ hQ
  exact ⟨ft,fs,whole,c,hc,hv,hval⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
