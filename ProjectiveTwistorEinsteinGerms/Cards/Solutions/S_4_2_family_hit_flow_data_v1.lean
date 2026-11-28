module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_hit_flow_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_frame_near_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_metric_conservation
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology BigOperators

private theorem hitLaunchBound (F : Matrix Index Index ℂ) (d : Bool × Bool) (z : ℂ × ℂ)
    (hF : ∀ a b, ‖F a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100)
    (h₁ : ‖z.1‖ < 2) (h₂ : ‖z.2‖ < 2) : ‖F.mulVec (nullDir d z)‖ < 5 := by
  let k := nullDir d z
  have hspin (b : Bool) (u : ℂ) (i : SpinIndex) (hu : ‖u‖ ≤ 2) :
      ‖p1Spinor b u i‖ ≤ 2 := by
    unfold p1Spinor
    split_ifs
    · norm_num
    · exact hu
  have hk : ‖k‖ ≤ 4 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun p => ?_
    change ‖p1Spinor d.1 z.1 p.1 * p1Spinor d.2 z.2 p.2‖ ≤ 4
    rw [norm_mul]
    have hb := mul_le_mul (hspin d.1 z.1 p.1 h₁.le) (hspin d.2 z.2 p.2 h₂.le)
      (norm_nonneg _) (by norm_num)
    exact hb.trans (by norm_num)
  have hdiff : ‖(F - 1).mulVec k‖ ≤ 4 * (1 / 100) * ‖k‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
    change ‖∑ b : Index, (F - 1) m b * k b‖ ≤ _
    calc
      _ ≤ ∑ b : Index, ‖(F - 1) m b * k b‖ := norm_sum_le _ _
      _ ≤ ∑ _b : Index, (1 / 100) * ‖k‖ := Finset.sum_le_sum fun b _ => by
        rw [norm_mul]
        exact mul_le_mul (hF m b) (norm_le_pi_norm k b) (norm_nonneg _) (by norm_num)
      _ = _ := by
        have hcard : Fintype.card Index = 4 := by simp
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        push_cast
        ring
  have hmk : F.mulVec k = (F - 1).mulVec k + k := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
  change ‖F.mulVec k‖ < 5
  rw [hmk]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem hitComponentInjective (f : ℂ → Point) (T : ℝ) (k : Point) (p : Index)
    (hD : ∀ t : ℂ, ‖t‖ < T → HasDerivAt f (deriv f t) t)
    (hB : ∀ t : ℂ, ‖t‖ < T → ‖deriv f t - k‖ ≤ 1 / 100)
    (hk : 1 / 50 < ‖k p‖) :
    ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T → f t p = f t' p → t = t' := by
  let e : ℂ → ℂ := fun s => f s p - (k p) * s
  have he (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T) :
      HasDerivAt e (deriv f s p - k p) s := by
    have h := (ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt s
      (hD s (mem_ball_zero_iff.mp hs))
    change HasDerivAt (fun z : ℂ => f z p) (deriv f s p) s at h
    exact (h.sub ((hasDerivAt_id s).const_mul (k p))).congr_deriv (by rw [mul_one])
  have hb (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T) : ‖deriv e s‖ ≤ 1 / 100 := by
    rw [(he s hs).deriv]
    exact (norm_le_pi_norm (deriv f s - k) p).trans (hB s (mem_ball_zero_iff.mp hs))
  intro t t' ht ht' h
  have hm := (convex_ball (0 : ℂ) T).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (he s hs).differentiableAt) hb
    (mem_ball_zero_iff.mpr ht) (mem_ball_zero_iff.mpr ht')
  have heq : e t' - e t = -(k p * (t' - t)) := by dsimp [e]; rw [h]; ring
  rw [heq, norm_neg, norm_mul] at hm
  by_contra hne
  have hpos : 0 < ‖t' - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have := le_of_mul_le_mul_right hm hpos
  linarith

theorem S_4_2_family_hit_flow_data_v1 (hFlow : T_4_2_family_geodesic_flow)
    (hFrame : T_4_2_family_frame_near_identity) (hEnergy : T_4_2_geodesic_metric_conservation) :
    T_4_2_family_hit_flow_data := by
  intro ρ₀ B hρ
  obtain ⟨R_G, T, hR_G, _, hT, hGeom⟩ := hFlow ρ₀ B 5 (1 / 100) hρ (by norm_num) (by norm_num)
  obtain ⟨R_F, hR_F, hR_Fρ, hFr⟩ := hFrame ρ₀ B hρ
  let R := min (min R_G R_F) (T / 3)
  have hR₀ : 0 < R := lt_min (lt_min hR_G hR_F) (by linarith)
  have hRG : R ≤ R_G := (min_le_left _ _).trans (min_le_left _ _)
  have hRF : R ≤ R_F := (min_le_left _ _).trans (min_le_right _ _)
  have hRρ : R < ρ₀ := hRF.trans_lt hR_Fρ
  have hRT : 3 * R ≤ T := by linarith [show R ≤ T / 3 from min_le_right _ _]
  refine ⟨R, T, hR₀, hRT, hRρ, ?_⟩
  intro Q _ _ _ U g hU hg hb hmark
  obtain ⟨γ, hγ, hγdata⟩ := hGeom Q U g hU hg hb
  obtain ⟨F, hF, hFdata⟩ := hFr Q U g hU hg hb hmark
  have hdom : flowDom R 5 T ⊆ flowDom R_G 5 T := fun s hs =>
    ⟨hs.1.trans_le hRG, hs.2⟩
  have hγ' := hγ.mono (Set.prod_mono subset_rfl hdom)
  refine ⟨F, γ, fun a b => (hF a b).mono
    (Set.prod_mono subset_rfl (Metric.ball_subset_ball hRF)), hγ', ?_⟩
  intro q hq
  let gq : MetricField := fun x => g (q, x)
  let Fq : MetricField := fun x => F (q, x)
  let γq : Point → Point → ℂ → Point := fun x k t => γ (q, x, k, t)
  obtain ⟨hγq, hbd⟩ := hγdata q hq
  obtain ⟨hFq, hc⟩ := hFdata q hq
  have hqData (y : Point) (hy : ‖y‖ < ρ₀) :
      (∀ a b, AnalyticAt ℂ (fun x => gq x a b) y) ∧
        (∀ a b, gq y a b = gq y b a) ∧ (gq y).det ≠ 0 := by
    have hyq : (q, y) ∈ U ×ˢ Metric.ball (0 : Point) ρ₀ := ⟨hq, mem_ball_zero_iff.mpr hy⟩
    exact ⟨fun a b => AnalyticAt.comp (f := fun x : Point => (q, x)) (hg a b _ hyq)
      (analyticAt_const.prod analyticAt_id), (hb _ hyq).1, (hb _ hyq).2.1⟩
  have hRAD : IsRadialFrameOn gq R Fq :=
    ⟨hFq.1, fun y hy => hFq.2 y (Metric.ball_subset_ball hRF hy)⟩
  have hGeo : IsGeodesicFlowOn gq R 5 T γq :=
    ⟨hγq.1.mono hdom, fun x k hx hk => hγq.2 x k (hx.trans_le hRG) hk⟩
  have hPos (x k : Point) (t : ℂ) (hx : ‖x‖ < R) (hk : ‖k‖ < 5) (ht : ‖t‖ < T) :
      ‖γq x k t‖ < ρ₀ := (hbd x k t (hx.trans_le hRG) hk ht).1
  have hVel (x k : Point) (t : ℂ) (hx : ‖x‖ < R) (hk : ‖k‖ < 5) (ht : ‖t‖ < T) :
      ‖deriv (γq x k) t - k‖ ≤ 1 / 100 := (hbd x k t (hx.trans_le hRG) hk ht).2
  have hAn : AnalyticOnNhd ℂ (fun p : Point × Point × ℂ => γq p.1 p.2.1 p.2.2)
      (flowDom R 5 T) := fun p hp =>
    AnalyticAt.comp (f := fun p : Point × Point × ℂ => (q, p)) (hγ' (q, p) ⟨hq, hp⟩)
      (analyticAt_const.prod analyticAt_id)
  have hDer (x k : Point) (t : ℂ) (hx : ‖x‖ < R) (hk : ‖k‖ < 5) (ht : ‖t‖ < T) :
      HasDerivAt (γq x k) (deriv (γq x k) t) t := by
    have hp : (x, k, t) ∈ flowDom R 5 T := ⟨hx, hk, ht⟩
    have hin : AnalyticAt ℂ (fun s : ℂ => (x, k, s)) t :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    exact (AnalyticAt.comp (f := fun s : ℂ => (x, k, s))
      (hAn (x, k, t) hp) hin).differentiableAt.hasDerivAt
  exact ⟨hR₀, hRT, hRρ, by norm_num, hqData, hRAD, hGeo,
    fun d y z hy => hitLaunchBound (Fq y) d z (fun a b => (hc y (hy.trans_le hRF) a b).1),
    hPos, hAn, fun y hy => hc y (hy.trans_le hRF),
    fun x k t hx hk ht => ⟨hVel x k t hx hk ht,
      hEnergy gq ρ₀ R 5 T γq hqData hGeo hPos x k t hx hk ht⟩,
    fun p x k hx hk hp => hitComponentInjective (γq x k) T k p
      (fun t ht => hDer x k t hx hk ht) (fun t ht => hVel x k t hx hk ht) hp⟩

end ProjectiveTwistorEinsteinGerms.Cards
