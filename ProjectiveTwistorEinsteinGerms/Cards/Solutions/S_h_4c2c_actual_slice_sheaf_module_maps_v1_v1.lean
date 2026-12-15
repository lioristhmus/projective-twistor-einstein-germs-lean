module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_slice_sheaf_module_maps_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem h4c2_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩


private theorem h4c2_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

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


private theorem h4c2_opMod_conic_eq_cone {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    let V : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W}
    IsOpen V ∧ W = {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} ∧
      opModToH3Set W = h3ConeDom V := by
  intro V
  have hVo : IsOpen V :=
    hWo.preimage (h4c2_h3ToOpPt.continuous.comp (continuous_id.prodMk continuous_const))
  have hWeq : W = {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} := by
    ext ⟨q, t⟩
    constructor
    · intro hmem
      have ht : t ≠ 0 := (hWc (q, t) hmem).1
      have h1 : (q, t⁻¹ * t) ∈ W := (hWc (q, t) hmem).2 t⁻¹ (inv_ne_zero ht)
      rw [inv_mul_cancel₀ ht] at h1
      exact ⟨h1, ht⟩
    · rintro ⟨h1, ht⟩
      have h2 := (hWc (q, 1) h1).2 t ht
      simpa only [mul_one] using h2
  have hH3 : opModToH3Set W = h3ConeDom V := by
    ext ⟨q, t⟩
    rw [h4c2_opModToH3Set_eq, Set.mem_preimage, h4c2_h3ToOpPt_apply, hWeq]
    have hq : (![q 0, q 1] : H3ModQ) = q := funext fun i => by fin_cases i <;> rfl
    simp [h3ConeDom, hq]
  exact ⟨hVo, hWeq, hH3⟩


private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)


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


private theorem h4c2_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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


private theorem h4c2_p1p1Same_p1p1Coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases heq : σ.1 = τ.1
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h1 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
  · by_cases heq : σ.2 = τ.2
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h2 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩

private theorem h4c2_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]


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


private abbrev ModuleWindow := Set ((ℂ × ℂ) × ℂ)

private abbrev WindowConic (W : ModuleWindow) : Prop :=
  ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W

private theorem unit_scale {W : ModuleWindow} (hW : WindowConic W)
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ W) : (p.1, (1 : ℂ)) ∈ W := by
  have ht := (hW p hp).1
  simpa only [inv_mul_cancel₀ ht] using (hW p hp).2 p.2⁻¹ (inv_ne_zero ht)

private def moduleWindowLinear (S T : ModuleWindow) (F : OpModSec → OpModSec) : Prop :=
  (∀ d v w, opModIsAnalytic d S v → opModIsAnalytic d S w →
    opModEqOn S v w → opModEqOn T (F v) (F w)) ∧
  (∀ d v w, opModIsAnalytic d S v → opModIsAnalytic d S w →
    opModEqOn T (F (opModAdd v w)) (opModAdd (F v) (F w))) ∧
  (∀ d c v, opModIsAnalytic d S v → opModEqOn T (F (opModSmul c v)) (opModSmul c (F v))) ∧
  (∀ d v, opModIsAnalytic d S v → opModIsAnalytic d T (F v))

private theorem linear_of_scaled {S T : ModuleWindow} {F f : OpModSec → OpModSec} (c : ℂ)
    (hf : moduleWindowLinear S T f)
    (hF : ∀ d v, opModIsAnalytic d S v →
      opModEqOn T (F v) (opModSmul c (f v)) ∧ opModIsAnalytic d T (F v)) :
    moduleWindowLinear S T F := by
  refine ⟨?_, ?_, ?_, fun d v hv => (hF d v hv).2⟩
  · intro d v w hv hw he n p hp
    rw [(hF d v hv).1 n p hp, (hF d w hw).1 n p hp]
    unfold opModSmul
    rw [hf.1 d v w hv hw he n p hp]
  · intro d v w hv hw n p hp
    have h₁ := (hF d (opModAdd v w) (h4c2_opModIsAnalytic_add hv hw)).1 n p hp
    have h₂ := hf.2.1 d v w hv hw n p hp
    rw [h₁]
    change c * f (opModAdd v w) n p.1 p.2 = F v n p.1 p.2 + F w n p.1 p.2
    rw [h₂, (hF d v hv).1 n p hp, (hF d w hw).1 n p hp]
    simp only [opModAdd, opModSmul, mul_add]
  · intro d b v hv n p hp
    have h₁ := (hF d (opModSmul b v) (h4c2_opModIsAnalytic_smul b hv)).1 n p hp
    have h₂ := hf.2.2.1 d b v hv n p hp
    rw [h₁]
    change c * f (opModSmul b v) n p.1 p.2 = b * F v n p.1 p.2
    rw [h₂, (hF d v hv).1 n p hp]
    exact mul_left_comm c b _

private theorem linear_of_local {S T : ModuleWindow} {F : OpModSec → OpModSec}
    (hTo : IsOpen T) (hTc : WindowConic T)
    (hLoc : ∀ q : ℂ × ℂ, (q, (1 : ℂ)) ∈ T → ∃ V V',
      IsOpen V ∧ IsOpen V' ∧ (![q.1,q.2] : H3ModQ) ∈ V' ∧
      h1SymbolCone V ⊆ S ∧ h1SymbolCone V' ⊆ T ∧
      moduleWindowLinear (h1SymbolCone V) (h1SymbolCone V') F) :
    moduleWindowLinear S T F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d v w hv hw he n p hp
    obtain ⟨_V, _, hVo, _, hq, hsub, _, hL⟩ := hLoc p.1 (unit_scale hTc hp)
    have hVo' := h4c2_isOpen_opCone hVo
    exact hL.1 d v w (h4c2_opModIsAnalytic_mono hVo' hsub hv)
      (h4c2_opModIsAnalytic_mono hVo' hsub hw) (fun l z hz => he l z (hsub hz)) n p
      ⟨hq, (hTc p hp).1⟩
  · intro d v w hv hw n p hp
    obtain ⟨_V, _, hVo, _, hq, hsub, _, hL⟩ := hLoc p.1 (unit_scale hTc hp)
    have hVo' := h4c2_isOpen_opCone hVo
    exact hL.2.1 d v w (h4c2_opModIsAnalytic_mono hVo' hsub hv)
      (h4c2_opModIsAnalytic_mono hVo' hsub hw) n p ⟨hq, (hTc p hp).1⟩
  · intro d b v hv n p hp
    obtain ⟨_V, _, hVo, _, hq, hsub, _, hL⟩ := hLoc p.1 (unit_scale hTc hp)
    exact hL.2.2.1 d b v (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hVo) hsub hv) n p
      ⟨hq, (hTc p hp).1⟩
  · intro d v hv
    apply h4c2_opModIsAnalytic_of_local hTo hTc
    intro q hqT
    obtain ⟨V, V', hVo, hV'o, hq, hsub, _, hL⟩ := hLoc q hqT
    exact ⟨V', F v, hV'o, hq,
      hL.2.2.2 d v (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hVo) hsub hv),
      fun _ _ _ => rfl⟩

private theorem atlas_preimages_same {ι κ : Type} {O1 : IndependentOperatorTuple ι}
    {O2 : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ}
    (hAtS : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAtT : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hInv : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q →
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    {p p' : ι × P9Pt} {q : κ × P9Pt}
    (h₁ : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q)
    (h₂ : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p' q) :
    AtlasSame O1.OY O1.phiY p p' := by
  obtain ⟨a, ha, haV, haI⟩ := hInv _ _ h₁
  obtain ⟨b, hb, hbV, hbI⟩ := hInv _ _ h₂
  exact h4c2_atlasSame_trans hAtS (h4c2_atlasSame_symm hAtS haI)
    (h4c2_atlasSame_trans hAtS
      (hfInv.1 a b haV hbV (h4c2_atlasSame_trans hAtT (h4c2_atlasSame_symm hAtT ha) hb)) hbI)

private theorem matched_slices
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hAtS : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAtT : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hSkyS : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hInv : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q →
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {Ws Wt : ModuleWindow} (hPair : OpCompModPair O1 O2 h R.P.i R.P.j Ws Wt)
    {qs qt : ℂ × ℂ} (hqs : (qs, (1 : ℂ)) ∈ Ws) (hqt : (qt, (1 : ℂ)) ∈ Wt)
    (hcenter : R.center = ![qt.1,qt.2])
    (hmatch : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 qs)
      (O2.Q (h.base 0) (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 qt)) :
    ∃ Vs Vt, IsOpen Vs ∧ Vs ⊆ R.P.source ∧ IsOpen Vt ∧ Vt ⊆ R.window ∧
      (![qs.1,qs.2] : H3ModQ) ∈ Vs ∧ (![qt.1,qt.2] : H3ModQ) ∈ Vt ∧
      h1SymbolCone Vs ⊆ Ws ∧ h1SymbolCone Vt ⊆ Wt ∧
      MapsTo R.P.angle Vt Vs ∧ MapsTo R.P.angleInv Vs Vt := by
  obtain ⟨_, hOpenS, _, _, _, ha, hb, hAng, _⟩ := R.P.spec
  have hc : (![qt.1,qt.2] : H3ModQ) ∈ R.window :=
    hcenter ▸ Metric.mem_ball_self R.positive_radius
  have hχ := hAng _ (R.in_parent hc)
  have heqPair : (R.P.angle ![qt.1,qt.2] 0, R.P.angle ![qt.1,qt.2] 1) = qs := by
    have h₀ := hχ.2.2
    change AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2
        (R.P.angle ![qt.1,qt.2] 0,R.P.angle ![qt.1,qt.2] 1))
      (O2.Q (h.base 0) (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 qt) at h₀
    have hsame := atlas_preimages_same hAtS hAtT hfInv hInv h₀ hmatch
    have he := (h4c2_p1p1Coord_of_same (hSkyS.2.1.1 _ _ _ _ _ _ hsame)).2.2
    simpa only [p1p1Coord, p1FactorCoord, ↓reduceIte] using he
  have heq : R.P.angle ![qt.1,qt.2] = ![qs.1,qs.2] := by
    funext n
    fin_cases n
    · exact congrArg Prod.fst heqPair
    · exact congrArg Prod.snd heqPair
  obtain ⟨hOS, hES, _⟩ := h4c2_opMod_conic_eq_cone hPair.1 hPair.2.1
  obtain ⟨hOT, hET, _⟩ := h4c2_opMod_conic_eq_cone hPair.2.2.2.1 hPair.2.2.2.2.1
  let As : Set H3ModQ := {u | ((u 0, u 1), (1 : ℂ)) ∈ Ws}
  let At : Set H3ModQ := {u | ((u 0, u 1), (1 : ℂ)) ∈ Wt}
  let Bt : Set H3ModQ := {u ∈ R.window ∩ At | R.P.angle u ∈ As}
  let Bs : Set H3ModQ := {u ∈ R.P.source ∩ As | R.P.angleInv u ∈ Bt}
  have hBto : IsOpen Bt :=
    (ha.continuousOn.mono (Set.inter_subset_left.trans R.in_parent)).isOpen_inter_preimage
      (Metric.isOpen_ball.inter hOT) hOS
  have hBso : IsOpen Bs :=
    (hb.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage (hOpenS.inter hOS) hBto
  have ht : (![qt.1,qt.2] : H3ModQ) ∈ Bt := ⟨⟨hc,hqt⟩, by rw [heq]; exact hqs⟩
  have hMts : MapsTo R.P.angle Bt Bs := fun u hu =>
    ⟨⟨(hAng _ (R.in_parent hu.1.1)).1, hu.2⟩, by
      rw [(hAng _ (R.in_parent hu.1.1)).2.1]
      exact hu⟩
  refine ⟨Bs, Bt, hBso, fun _ hu => hu.1.1, hBto, fun _ hu => hu.1.1,
    heq ▸ hMts ht, ht, ?_, ?_, hMts, fun _ hu => hu.2⟩
  · intro p hp
    rw [hES]
    exact ⟨hp.1.1.2, hp.2⟩
  · intro p hp
    rw [hET]
    exact ⟨hp.1.1.2, hp.2⟩

private theorem restrict_lifts {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {U : Set F1PhasePt} {W : ModuleWindow} {V : Set H3ModQ}
    (h : OpModDomLiftsInto O x i U W) (hVo : IsOpen V) (hsub : h1SymbolCone V ⊆ W) :
    OpModDomLiftsInto O x i U (h1SymbolCone V) :=
  ⟨h.1, h.2.1, h.2.2.1, h4c2_isOpen_opCone hVo,
    fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩,
    hsub.trans h.2.2.2.2.2.1, fun _ hp => h.2.2.2.2.2.2 _ (hsub hp)⟩

set_option maxHeartbeats 900000 in
theorem S_h_4c2c_actual_slice_sheaf_module_maps_v1_v1 :
    T_h_4c2c_actual_slice_sheaf_module_maps_v1 := by
  intro ι κ α β _ _ O1 O2 Lam rho E phi psi h A k TOp rs rt Cs Ct hPhys hO1 hO2 hLoc1 hLoc2 M
  let F := Classical.choose (Classical.choose_spec M)
  let G := Classical.choose (Classical.choose_spec (Classical.choose_spec M))
  let R := H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct
  dsimp only
  have hM := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec M))
  obtain ⟨_, hCenter, _, _, _, _, _, _, _, hLocal, hSemi, hOverlap⟩ := hM
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCalS,_,_⟩ := hO1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCalT,_,_⟩ := hO2
  have hAtS := hCalS.1.1
  have hAtT := hCalT.1.1
  obtain ⟨Xs,hXs,_,_,hLS⟩ := hLoc1
  have hSkyS := (hLS 0 (mem_of_mem_nhds hXs)).1
  obtain ⟨Xt,hXt,_,_,hLT⟩ := hLoc2
  have hSkyT := (hLT (h.base 0) (mem_of_mem_nhds hXt)).1
  obtain ⟨_,_,_,_,_,_,_,hfInv,hInv,_,_,_,_,_⟩ := hPhys
  have hWin : ∀ i j (Ws Wt : ModuleWindow), OpCompModPair O1 O2 h i j Ws Wt →
      ∀ qs qt : ℂ × ℂ, (qs, (1 : ℂ)) ∈ Ws → (qt, (1 : ℂ)) ∈ Wt →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 qs)
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 qt) →
      ∃ (P : R) (Vs Vt : Set H3ModQ),
        P.P.i = i ∧ P.P.j = j ∧ IsOpen Vs ∧ Vs ⊆ P.P.source ∧ IsOpen Vt ∧ Vt ⊆ P.window ∧
        (![qs.1,qs.2] : H3ModQ) ∈ Vs ∧ (![qt.1,qt.2] : H3ModQ) ∈ Vt ∧
        h1SymbolCone Vs ⊆ Ws ∧ h1SymbolCone Vt ⊆ Wt ∧ MapsTo P.P.angle Vt Vs ∧ MapsTo P.P.angleInv Vs Vt := by
    intro i j Ws Wt hPair qs qt hqs hqt hm
    have hq : (qt, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j := hPair.2.2.2.2.2.1 hqt
    obtain ⟨P, hi, hj, hc⟩ := hCenter i j qt hq
    subst i
    subst j
    obtain ⟨Vs,Vt,hlocal⟩ := matched_slices hAtS hAtT hSkyS hfInv hInv P hPair hqs hqt hc hm
    exact ⟨P,Vs,Vt,rfl,rfl,hlocal⟩
  have hForward : ∀ i j (Ws Wt : ModuleWindow), OpCompModPair O1 O2 h i j Ws Wt →
      ∀ qt : ℂ × ℂ, (qt, (1 : ℂ)) ∈ Wt → ∃ (P : R) (Vs Vt : Set H3ModQ),
        P.P.i = i ∧ P.P.j = j ∧ IsOpen Vs ∧ Vs ⊆ P.P.source ∧ IsOpen Vt ∧ Vt ⊆ P.window ∧
        (![qt.1,qt.2] : H3ModQ) ∈ Vt ∧ h1SymbolCone Vs ⊆ Ws ∧ h1SymbolCone Vt ⊆ Wt ∧
        MapsTo P.P.angle Vt Vs ∧ MapsTo P.P.angleInv Vs Vt := by
    intro i j Ws Wt hPair qt hqt
    obtain ⟨qs,hqs,hm⟩ := hPair.2.2.2.2.2.2 (qt,1) hqt
    obtain ⟨P,Vs,Vt,hi,hj,hso,hs,hto,ht,_,hqt',hS,hT,hf,hg⟩ :=
      hWin i j Ws Wt hPair qs qt hqs hqt hm
    exact ⟨P,Vs,Vt,hi,hj,hso,hs,hto,ht,hqt',hS,hT,hf,hg⟩
  have hReverse : ∀ i j (Ws Wt : ModuleWindow), OpCompModBiPair O1 O2 h i j Ws Wt →
      ∀ qs : ℂ × ℂ, (qs, (1 : ℂ)) ∈ Ws → ∃ (P : R) (Vs Vt : Set H3ModQ),
        P.P.i = i ∧ P.P.j = j ∧ IsOpen Vs ∧ Vs ⊆ P.P.source ∧ IsOpen Vt ∧ Vt ⊆ P.window ∧
        (![qs.1,qs.2] : H3ModQ) ∈ Vs ∧ h1SymbolCone Vs ⊆ Ws ∧ h1SymbolCone Vt ⊆ Wt ∧
        MapsTo P.P.angle Vt Vs ∧ MapsTo P.P.angleInv Vs Vt := by
    intro i j Ws Wt hPair qs hqs
    obtain ⟨qt,hqt,hm⟩ := hPair.2 (qs,1) hqs
    obtain ⟨P,Vs,Vt,hi,hj,hso,hs,hto,ht,hqs',_,hS,hT,hf,hg⟩ :=
      hWin i j Ws Wt hPair.1 qs qt hqs hqt hm
    exact ⟨P,Vs,Vt,hi,hj,hso,hs,hto,ht,hqs',hS,hT,hf,hg⟩
  have hLinear : ∀ (P : R) (Vs Vt : Set H3ModQ),
      IsOpen Vs → Vs ⊆ P.P.source → IsOpen Vt → Vt ⊆ P.window →
      MapsTo P.P.angle Vt Vs → MapsTo P.P.angleInv Vs Vt →
      moduleWindowLinear (h1SymbolCone Vs) (h1SymbolCone Vt) (F P.P.i P.P.j) ∧
      moduleWindowLinear (h1SymbolCone Vt) (h1SymbolCone Vs) (G P.P.i P.P.j) := by
    intro P Vs Vt hso hs hto ht hf hg
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hF,hG,_,_,_,_⟩ := P.P.spec
    have hLoc := hLocal P Vs Vt hso hs hto ht hf hg
    let c := (O2.coneFrame (h.base 0) / O1.coneFrame 0) / P.eta P.center
    constructor
    · have hf' := hF Vs Vt hso hs hto (ht.trans P.in_parent) hf
      exact linear_of_scaled c ⟨hf'.1,hf'.2.1,hf'.2.2.1,hf'.2.2.2.1⟩
        (fun d v hv => ⟨(hLoc.1 d v hv).1,(hLoc.1 d v hv).2.1⟩)
    · exact linear_of_scaled c⁻¹ (hG Vs Vt hso hs hto (ht.trans P.in_parent) hg)
        (fun d v hv => ⟨(hLoc.2 d v hv).1,(hLoc.2 d v hv).2.1⟩)
  constructor
  · intro i j
    refine ⟨?_, ?_, ?_⟩
    · intro Ws Wt hPair
      change moduleWindowLinear Ws Wt (F i j)
      apply linear_of_local hPair.2.2.2.1 hPair.2.2.2.2.1
      intro qt hqt
      obtain ⟨P,Vs,Vt,hi,hj,hso,hs,hto,ht,hqt',hS,hT,hf,hg⟩ := hForward i j Ws Wt hPair qt hqt
      exact ⟨Vs,Vt,hso,hto,hqt',hS,hT,hi ▸ hj ▸ (hLinear P Vs Vt hso hs hto ht hf hg).1⟩
    · intro Ws Wt hPair
      have hG : moduleWindowLinear Wt Ws (G i j) := by
        apply linear_of_local hPair.1.1 hPair.1.2.1
        intro qs hqs
        obtain ⟨P,Vs,Vt,hi,hj,hso,hs,hto,ht,hqs',hS,hT,hf,hg⟩ := hReverse i j Ws Wt hPair qs hqs
        exact ⟨Vt,Vs,hto,hso,hqs',hT,hS,hi ▸ hj ▸ (hLinear P Vs Vt hso hs hto ht hf hg).2⟩
      refine ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2,?_,?_⟩
      · intro d v hv n p hp
        obtain ⟨P,Vs,Vt,hi,hj,hso,hs,hto,ht,hqs',hS,_,hf,hg⟩ :=
          hReverse i j Ws Wt hPair p.1 (unit_scale hPair.1.2.1 hp)
        subst i
        subst j
        have hv' := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hso) hS hv
        exact ((hLocal P Vs Vt hso hs hto ht hf hg).1 d v hv').2.2 n p
          ⟨hqs', (hPair.1.2.1 p hp).1⟩
      · intro d v hv n p hp
        obtain ⟨P,Vs,Vt,hi,hj,hso,hs,hto,ht,hqt',_,hT,hf,hg⟩ :=
          hForward i j Ws Wt hPair.1 p.1 (unit_scale hPair.1.2.2.2.2.1 hp)
        subst i
        subst j
        have hv' := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hto) hT hv
        exact ((hLocal P Vs Vt hso hs hto ht hf hg).2 d v hv').2.2 n p
          ⟨hqt', (hPair.1.2.2.2.2.1 p hp).1⟩
    · intro Us Ut Ws Wt hPair hS hT hDom hMap m d Q v hQ hv n p hp
      obtain ⟨P,Vs,Vt,hi,hj,hso,hs,hto,ht,hqt',hSS,hTT,hf,_⟩ :=
        hForward i j Ws Wt hPair p.1 (unit_scale hPair.2.2.2.2.1 hp)
      subst i
      subst j
      exact hSemi P Vs Vt hso hs hto ht hf Us Ut (restrict_lifts hS hso hSS) (restrict_lifts hT hto hTT)
        hDom hMap m d Q v hQ (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hso) hSS hv)
        n p ⟨hqt', (hPair.2.2.2.2.1 p hp).1⟩
  · intro i1 i2 j1 j2 Ws Wov hWs hSrc hWov hDom hMap d v hv n p hp
    have hp₁ := unit_scale hWov.2 hp
    have hd := hDom hp₁
    let qt := p1p1Coord (O2.modPatch j1) (O2.modPatch j2) p.1
    have hab : P1P1Same (O2.modPatch j1).1 (O2.modPatch j1).2 p.1
        (O2.modPatch j2).1 (O2.modPatch j2).2 qt :=
      h4c2_p1p1Same_p1p1Coord hd.1.2.1 hd.1.2.2.1
    obtain ⟨P, hi, hj, hc⟩ := hCenter i1 j1 p.1 hd.2.1
    obtain ⟨Q, hi', hj', hc'⟩ := hCenter i2 j2 qt hd.2.2
    let a : H3ModQ := ![p.1.1,p.1.2]
    let b : H3ModQ := ![qt.1,qt.2]
    have ha : a ∈ P.window := by
      change a ∈ Metric.ball P.center P.radius
      rw [hc]
      exact Metric.mem_ball_self P.positive_radius
    have hb : b ∈ Q.window := by
      change b ∈ Metric.ball Q.center Q.radius
      rw [hc']
      exact Metric.mem_ball_self Q.positive_radius
    have hA := (show P1P1Same (O2.modPatch P.P.j).1 (O2.modPatch P.P.j).2 (a 0,a 1)
        (O2.modPatch Q.P.j).1 (O2.modPatch Q.P.j).2 (b 0,b 1) by
      rw [hj,hj']
      exact hab)
    obtain ⟨_,_,_,_,_,_,_,hAngP,_⟩ := P.P.spec
    obtain ⟨_,_,_,_,_,_,_,hAngQ,_⟩ := Q.P.spec
    have hgP := (hAngP a (P.in_parent ha)).2.2
    have hgQ := (hAngQ b (Q.in_parent hb)).2.2
    have hgP' := hgP
    rw [hi,hj] at hgP'
    have hsrc := hMap (p.1,1) hp₁ _ hgP'
    have hTsame := hSkyT.1 _ _ _ _ _ _ hA
    have hgQ' : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch Q.P.i).1 (O1.modPatch Q.P.i).2 (Q.P.angle b 0,Q.P.angle b 1))
        (O2.Q (h.base 0) (O2.modPatch P.P.j).1 (O2.modPatch P.P.j).2 (a 0,a 1)) := by
      obtain ⟨w,hw,hv,he⟩ := hgQ
      exact ⟨w,hw,hv,h4c2_atlasSame_trans hAtT he (h4c2_atlasSame_symm hAtT hTsame)⟩
    have hSsame := atlas_preimages_same hAtS hAtT hfInv hInv hgP hgQ'
    have hq := (h4c2_p1p1Coord_of_same (hSkyS.2.1.1 _ _ _ _ _ _ hSsame)).2.2
    have hsrc' : ((Q.P.angle b 0, Q.P.angle b 1), (1 : ℂ)) ∈ Ws := by
      rw [← hq, hi, hi']
      exact hsrc
    let Ns : Set H3ModQ := {u | ((u 0,u 1),(1 : ℂ)) ∈ Ws}
    let Nt : Set H3ModQ := {u | ((u 0,u 1),(1 : ℂ)) ∈ Wov}
    obtain ⟨hNso,hWseq,_⟩ := h4c2_opMod_conic_eq_cone hWs.1 hWs.2
    obtain ⟨hNto,_,_⟩ := h4c2_opMod_conic_eq_cone hWov.1 hWov.2
    obtain ⟨_Bs1,Bs2,Bt,_Bt2,_Us1,_Us2,_Ut,_Ut2,_,hBs2o,_,_,_,_,_,_,_,_,hBt,_,_,_,_,_,
      hBs2N,_,_,_,_,_,_,_,_,hE⟩ := hOverlap P Q a ha b hb hA Ns Nt hNso hNto hsrc' hp₁
    have hSub : h1SymbolCone Bs2 ⊆ Ws := by
      intro w hw
      rw [hWseq]
      exact ⟨hBs2N hw.1,hw.2⟩
    have hv' := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBs2o) hSub hv
    have hp' : p ∈ h1SymbolCone Bt := ⟨hBt.1,(hWov.2 p hp).1⟩
    simpa only [hi,hj,hi',hj'] using hE d v hv' n p hp'

end ProjectiveTwistorEinsteinGerms.Cards

end
