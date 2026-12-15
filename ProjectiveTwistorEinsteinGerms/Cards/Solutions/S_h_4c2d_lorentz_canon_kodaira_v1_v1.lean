module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_canon_kodaira_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_symmetry_and_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

/-!
# Proof of S3.1b2a0a: Global Isometry Pullback and Canonical Hit-Chart Kodaira Law
(`S_h_4c2d_lorentz_canon_kodaira_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Atlas Helpers -/

private lemma s31b2a0a_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s31b2a0a_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm, hc⟩ := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (h₁.2.symm ▸ h₂.1)
  exact ⟨hm, hc.symm.trans (h₁.2.symm ▸ h₂.2)⟩

/-! ### 2. Part 1: Global Isometry Pullback -/

private lemma s31b2a0a_isometry_global {r_G ρ_N : ℝ} {G gN : MetricField} {φ : Point → Point}
    (hρ : 0 < ρ_N)
    (hG_an : ∀ a b, AnalyticOnNhd ℂ (fun x => G x a b) (Metric.ball 0 r_G))
    (hgN_an : ∀ a b, AnalyticOnNhd ℂ (fun x => gN x a b) (Metric.ball 0 ρ_N))
    (hgN_det : ∀ x ∈ Metric.ball (0 : Point) ρ_N, (gN x).det ≠ 0)
    (hφ_an : AnalyticOnNhd ℂ φ (Metric.ball 0 ρ_N))
    (hφ_in : ∀ x ∈ Metric.ball (0 : Point) ρ_N, φ x ∈ Metric.ball 0 r_G)
    (hIso : IsFixedMarkIsometryVia φ gN G) :
    (∀ x ∈ Metric.ball (0 : Point) ρ_N, ∀ u v : Point,
      metricPair (G (φ x)) (fderiv ℂ φ x u) (fderiv ℂ φ x v) = metricPair (gN x) u v) ∧
    (∀ x ∈ Metric.ball (0 : Point) ρ_N, ∀ u : Point, fderiv ℂ φ x u = 0 → u = 0) := by
  have hball_conn : IsPreconnected (Metric.ball (0 : Point) ρ_N) :=
    (convex_ball (0 : Point) ρ_N).isPreconnected
  have h0_mem : (0 : Point) ∈ Metric.ball (0 : Point) ρ_N := Metric.mem_ball_self hρ
  have hentry : ∀ a b : Index, ∀ x ∈ Metric.ball (0 : Point) ρ_N,
      ActualNonlinearMetricPullback.pullback φ G x a b = gN x a b := by
    intro a b
    have hpb_an : AnalyticOnNhd ℂ (fun x => ActualNonlinearMetricPullback.pullback φ G x a b)
        (Metric.ball 0 ρ_N) := by
      intro x hx
      unfold ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.analyticAt_fun_sum Finset.univ fun c _ => AnalyticAt.fun_mul ?_ ?_
      · refine Finset.analyticAt_fun_sum Finset.univ fun d _ => AnalyticAt.fun_mul ?_ ?_
        · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) d).analyticAt _
            |>.comp (((ContinuousLinearMap.apply ℂ Point (Pi.single a 1)).analyticAt _).comp
              (hφ_an x hx).fderiv) : AnalyticAt ℂ _ x)
        · exact (hG_an d c (φ x) (hφ_in x hx)).comp (hφ_an x hx)
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _
          |>.comp (((ContinuousLinearMap.apply ℂ Point (Pi.single b 1)).analyticAt _).comp
            (hφ_an x hx).fderiv) : AnalyticAt ℂ _ x)
    have hev : (fun x => ActualNonlinearMetricPullback.pullback φ G x a b) =ᶠ[𝓝 0]
        (fun x => gN x a b) := by
      filter_upwards [hIso.2.2.2] with x hx
      exact congrArg (fun M : Matrix Index Index ℂ => M a b) hx
    exact hpb_an.eqOn_of_preconnected_of_eventuallyEq (hgN_an a b) hball_conn h0_mem hev
  have hmp : ∀ x ∈ Metric.ball (0 : Point) ρ_N, ∀ u v : Point,
      metricPair (G (φ x)) (fderiv ℂ φ x u) (fderiv ℂ φ x v) = metricPair (gN x) u v := by
    intro x hx u v
    have hJ : ∀ w : Point, fderiv ℂ φ x w = (ActualNonlinearMetricPullback.jacobian φ x).mulVec w := by
      intro w; ext i
      have hw : w = ∑ j : Index, w j • (Pi.single j (1 : ℂ) : Point) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, ActualNonlinearMetricPullback.jacobian]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hJ u, hJ v]
    have hmat : (ActualNonlinearMetricPullback.jacobian φ x)ᵀ * G (φ x) *
        ActualNonlinearMetricPullback.jacobian φ x = gN x := by
      ext a b; exact hentry a b x hx
    unfold metricPair
    conv_rhs =>
      rw [← hmat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  refine ⟨hmp, fun x hx u hu => ?_⟩
  have hzero : (gN x).mulVec u = 0 := by
    ext j
    have := hmp x hx (Pi.single j 1) u
    rw [hu] at this
    simp only [metricPair, Matrix.mulVec_zero, dotProduct_zero] at this
    have hdot : dotProduct (Pi.single j (1 : ℂ)) ((gN x).mulVec u) = (gN x).mulVec u j := by
      simp [dotProduct, Pi.single_apply]
    simpa [hdot] using this.symm
  have hinv := congrArg (fun w => (gN x)⁻¹.mulVec w) hzero
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hgN_det x hx)),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact hinv

/-! ### 3. Part 2 Sub-Lemmas: Canonical Hit-Flow Agreement, Uniform Bounds, Kodaira Law, & Hit Compatibility -/

private lemma s31b2a0a_canon_dir_hat_lb {gN : MetricField} {F_N : Point → Matrix Index Index ℂ}
    {γ_N : Point → Point → ℂ → Point} {ρ_N r_big Tm_N : ℝ}
    (hHit : IsHitFlowData gN F_N γ_N ρ_N r_big 5 Tm_N)
    (c : Bool × Bool) (w : Fin 5 → ℂ)
    (hhb : ‖hitBase c w‖ < r_big) (hw3 : ‖w 3‖ < 7 / 4) (hw4 : ‖w 4‖ < 7 / 4) :
    (1 : ℝ) / 2 ≤ ‖canonDir F_N c w (p1Hat c.1, p1Hat c.2)‖ := by
  have hFbd := hHit.2.2.2.2.2.2.2.2.2.2.1 (hitBase c w) hhb
  have hnd_hat : nullDir c (hitDir w) (p1Hat c.1, p1Hat c.2) = 1 := by simp [nullDir, p1Spinor]
  have hnd_bd : ∀ q : Index, ‖nullDir c (hitDir w) q‖ ≤ 49 / 16 := fun ⟨a, b⟩ => by
    have hsp : ∀ (f : Bool) (ζ : ℂ) (s : SpinIndex), ‖ζ‖ ≤ 7 / 4 → ‖p1Spinor f ζ s‖ ≤ 7 / 4 :=
      fun f ζ s hζ => by unfold p1Spinor; split_ifs; norm_num; exact hζ
    simp only [nullDir, hitDir, norm_mul]
    calc ‖p1Spinor c.1 (w 3) a‖ * ‖p1Spinor c.2 (w 4) b‖
        ≤ (7 / 4) * (7 / 4) := mul_le_mul (hsp _ _ _ hw3.le) (hsp _ _ _ hw4.le) (norm_nonneg _) (by norm_num)
      _ = 49 / 16 := by norm_num
  have hdiff : ‖canonDir F_N c w (p1Hat c.1, p1Hat c.2) - 1‖ ≤ 49 / 400 := by
    have hsum : canonDir F_N c w (p1Hat c.1, p1Hat c.2) - 1 =
        ∑ q : Index, (F_N (hitBase c w) (p1Hat c.1, p1Hat c.2) q -
          (1 : Matrix Index Index ℂ) (p1Hat c.1, p1Hat c.2) q) * nullDir c (hitDir w) q := by
      simp only [canonDir, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hnd_hat]
    rw [hsum]
    calc _ ≤ ∑ q : Index, ‖(F_N (hitBase c w) (p1Hat c.1, p1Hat c.2) q - (1 : Matrix Index Index ℂ) (p1Hat c.1, p1Hat c.2) q) * nullDir c (hitDir w) q‖ := norm_sum_le _ _
      _ ≤ ∑ _q : Index, (1 / 100 : ℝ) * (49 / 16) := Finset.sum_le_sum fun q _ => by rw [norm_mul]; exact mul_le_mul (hFbd _ q).1 (hnd_bd q) (norm_nonneg _) (by norm_num)
      _ = 49 / 400 := by simp [Fintype.card_prod]; norm_num
  have h1 := norm_sub_norm_le (1 : ℂ) (canonDir F_N c w (p1Hat c.1, p1Hat c.2))
  rw [norm_one, norm_sub_rev] at h1; linarith

private lemma s31b2a0a_canon_flow_eq
    (hFrameUniq : ∀ {g : MetricField} {F₁ F₂ : Point → Matrix Index Index ℂ} {ρ : ℝ},
      (∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0) →
      IsRadialFrameOn g ρ F₁ → IsRadialFrameOn g ρ F₂ → ∀ y : Point, ‖y‖ < ρ → F₁ y = F₂ y)
    (hGeodUniq : T_4_2_geodesic_unique)
    {gN : MetricField} {F_N F_can : Point → Matrix Index Index ℂ}
    {γ_N γ_can : Point → Point → ℂ → Point} {ρ_N r_big Tm_N ρ₀_c r_c0 K_c Tm_c : ℝ}
    (hHit : IsHitFlowData gN F_N γ_N ρ_N r_big 5 Tm_N)
    (hr_c0_pos : 0 < r_c0) (h3rc : 3 * r_c0 ≤ Tm_c) (hrc_lt : r_c0 < ρ₀_c)
    (hg_c : ∀ y : Point, ‖y‖ < ρ₀_c →
      (∀ a b, AnalyticAt ℂ (fun x => gN x a b) y) ∧ (∀ a b, gN y a b = gN y b a) ∧ (gN y).det ≠ 0)
    (hFcan : IsRadialFrameOn gN r_c0 F_can)
    (hγcan : IsGeodesicFlowOn gN r_c0 K_c Tm_c γ_can)
    (hγcan_bd : ∀ x k t, ‖x‖ < r_c0 → ‖k‖ < K_c → ‖t‖ < Tm_c → ‖γ_can x k t‖ < ρ₀_c) :
    (∀ y : Point, ‖y‖ < min r_c0 r_big → F_can y = F_N y) ∧
    (∀ x k : Point, ‖x‖ < min r_c0 r_big → ‖k‖ < min K_c 5 →
      ∀ t : ℂ, ‖t‖ < min Tm_c Tm_N → γ_can x k t = γ_N x k t) := by
  have hTm_m_pos : 0 < min Tm_c Tm_N := lt_min (by linarith) (by linarith [hHit.1, hHit.2.1])
  refine ⟨?_, ?_⟩
  · intro y hy
    exact hFrameUniq (ρ := min r_c0 r_big)
      (fun z hz => ⟨(hg_c z (lt_of_lt_of_le hz (le_trans (min_le_left _ _) hrc_lt.le))).1,
        (hg_c z (lt_of_lt_of_le hz (le_trans (min_le_left _ _) hrc_lt.le))).2.2⟩)
      ⟨hFcan.1, fun x hx => hFcan.2 x (Metric.ball_subset_ball (min_le_left _ _) hx)⟩
      ⟨hHit.2.2.2.2.2.1.1, fun x hx => hHit.2.2.2.2.2.1.2 x (Metric.ball_subset_ball (min_le_right _ _) hx)⟩
      y hy
  · intro x k hx hk t ht
    have hD_open : IsOpen (Metric.ball (0 : ℂ) (min Tm_c Tm_N)) := Metric.isOpen_ball
    have hD_conn : IsPreconnected (Metric.ball (0 : ℂ) (min Tm_c Tm_N)) :=
      (convex_ball (0 : ℂ) _).isPreconnected
    have hfdOpen : IsOpen (flowDom r_c0 K_c Tm_c) :=
      (isOpen_lt continuous_norm continuous_const).prod
        ((isOpen_lt continuous_norm continuous_const).prod (isOpen_lt continuous_norm continuous_const))
    have hEqOn := hGeodUniq gN (max ρ₀_c ρ_N) (Metric.ball 0 (min Tm_c Tm_N))
      (γ_can x k) (γ_N x k) 0
      (fun z hz => by
        rcases lt_max_iff.mp hz with h1 | h2
        · exact ⟨(hg_c z h1).1, (hg_c z h1).2.2⟩
        · exact ⟨(hHit.2.2.2.2.1 z h2).1, (hHit.2.2.2.2.1 z h2).2.2⟩)
      hD_open hD_conn (Metric.mem_ball_self hTm_m_pos)
      (fun s hs => by
        have hg : DifferentiableAt ℂ (fun q : Point × Point × ℂ => γ_can q.1 q.2.1 q.2.2) (x, k, s) :=
          (hγcan.1 (x, k, s) ⟨lt_of_lt_of_le hx (min_le_left _ _), lt_of_lt_of_le hk (min_le_left _ _),
            lt_of_lt_of_le (mem_ball_zero_iff.mp hs) (min_le_left _ _)⟩).differentiableAt
            (hfdOpen.mem_nhds ⟨lt_of_lt_of_le hx (min_le_left _ _), lt_of_lt_of_le hk (min_le_left _ _),
              lt_of_lt_of_le (mem_ball_zero_iff.mp hs) (min_le_left _ _)⟩)
        exact (hg.comp (f := fun t : ℂ => (x, k, t)) s
          ((differentiableAt_const x).prodMk ((differentiableAt_const k).prodMk differentiableAt_id))).differentiableWithinAt)
      (fun s hs => by
        have hg : DifferentiableAt ℂ (fun q : Point × Point × ℂ => γ_N q.1 q.2.1 q.2.2) (x, k, s) :=
          (hHit.2.2.2.2.2.2.2.2.2.1 (x, k, s) ⟨lt_of_lt_of_le hx (min_le_right _ _), lt_of_lt_of_le hk (min_le_right _ _),
            lt_of_lt_of_le (mem_ball_zero_iff.mp hs) (min_le_right _ _)⟩).differentiableAt
        exact (hg.comp (f := fun t : ℂ => (x, k, t)) s
          ((differentiableAt_const x).prodMk ((differentiableAt_const k).prodMk differentiableAt_id))).differentiableWithinAt)
      (fun s hs => ⟨lt_of_lt_of_le (hγcan_bd x k s (lt_of_lt_of_le hx (min_le_left _ _))
        (lt_of_lt_of_le hk (min_le_left _ _)) (lt_of_lt_of_le (mem_ball_zero_iff.mp hs) (min_le_left _ _)))
        (le_max_left _ _),
        (hγcan.2 x k (lt_of_lt_of_le hx (min_le_left _ _)) (lt_of_lt_of_le hk (min_le_left _ _))).2.2 s
          (lt_of_lt_of_le (mem_ball_zero_iff.mp hs) (min_le_left _ _))⟩)
      (fun s hs => ⟨lt_of_lt_of_le (hHit.2.2.2.2.2.2.2.2.1 x k s (lt_of_lt_of_le hx (min_le_right _ _))
        (lt_of_lt_of_le hk (min_le_right _ _)) (lt_of_lt_of_le (mem_ball_zero_iff.mp hs) (min_le_right _ _)))
        (le_max_right _ _),
        (hHit.2.2.2.2.2.2.1.2 x k (lt_of_lt_of_le hx (min_le_right _ _))
          (lt_of_lt_of_le hk (min_le_right _ _))).2.2 s
          (lt_of_lt_of_le (mem_ball_zero_iff.mp hs) (min_le_right _ _))⟩)
      (by rw [(hγcan.2 x k (lt_of_lt_of_le hx (min_le_left _ _)) (lt_of_lt_of_le hk (min_le_left _ _))).1,
        (hHit.2.2.2.2.2.2.1.2 x k (lt_of_lt_of_le hx (min_le_right _ _))
          (lt_of_lt_of_le hk (min_le_right _ _))).1])
      (by rw [(hγcan.2 x k (lt_of_lt_of_le hx (min_le_left _ _)) (lt_of_lt_of_le hk (min_le_left _ _))).2.1,
        (hHit.2.2.2.2.2.2.1.2 x k (lt_of_lt_of_le hx (min_le_right _ _))
          (lt_of_lt_of_le hk (min_le_right _ _))).2.1])
    exact hEqOn (mem_ball_zero_iff.mpr ht)

private lemma s31b2a0a_canon_rep_O'
    (hFlowRep : T_4_2_flow_reparam)
    {gN : MetricField} {κ : Type} {lab : κ ≃ Bool × Bool}
    {U' : κ → Set (Fin 5 → ℂ)} {O' : κ → κ → Set (Fin 5 → ℂ)}
    {phi' : κ → κ → (Fin 5 → ℂ) → Fin 5 → ℂ} {c' : κ → κ → (Fin 5 → ℂ) → ℂ}
    {Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ)}
    {F_can : Point → Matrix Index Index ℂ} {γ_can : Point → Point → ℂ → Point}
    {ρ₀_c r_c0 r₁_c K_c Tm_c : ℝ}
    (hr1_pos : 0 < r₁_c) (h5r1 : 5 * r₁_c ≤ r_c0) (h3rc : 3 * r_c0 ≤ Tm_c)
    (hg_c : ∀ y : Point, ‖y‖ < ρ₀_c →
      (∀ a b, AnalyticAt ℂ (fun x => gN x a b) y) ∧ (∀ a b, gN y a b = gN y b a) ∧ (gN y).det ≠ 0)
    (hγcan : IsGeodesicFlowOn gN r_c0 K_c Tm_c γ_can)
    (hFcan_bd : ∀ d y z, ‖y‖ < r_c0 → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖F_can y *ᵥ nullDir d z‖ < K_c)
    (hγcan_bd : ∀ x k t, ‖x‖ < r_c0 → ‖k‖ < K_c → ‖t‖ < Tm_c → ‖γ_can x k t‖ < ρ₀_c)
    (hU'_eq : ∀ i : κ, U' i = canonChart r_c0 (lab i))
    (hO'_eq : ∀ i j : κ, O' i j =
      {w | w ∈ U' i ∧ ∃ w' ∈ U' j, ∃ s τ,
        canonHitAt F_can γ_can Tm_c (hitBase (lab i) w) (canonDir F_can (lab i) w) (lab j) w' s τ})
    (hphi'_spec : ∀ i j : κ, ∀ w ∈ O' i j,
      phi' i j w ∈ U' j ∧ ∃ τ,
        canonHitAt F_can γ_can Tm_c (hitBase (lab i) w) (canonDir F_can (lab i) w)
          (lab j) (phi' i j w) (c' i j w)⁻¹ τ ∧
        (∀ w' s' τ', w' ∈ U' j →
          canonHitAt F_can γ_can Tm_c (hitBase (lab i) w) (canonDir F_can (lab i) w)
            (lab j) w' s' τ' → w' = phi' i j w ∧ τ' = τ))
    (hQ'_hit : ∀ x : Point, ‖x‖ < r₁_c → ∀ (a b : Bool) (z : ℂ × ℂ),
      (Q' x a b z).2 ∈ U' (Q' x a b z).1 ∧ ∃ s τ, s ≠ 0 ∧
        canonHitAt F_can γ_can Tm_c x
          (F_can x *ᵥ nullDir ((p1Normal a z.1).1, (p1Normal b z.2).1)
            ((p1Normal a z.1).2, (p1Normal b z.2).2))
          (lab (Q' x a b z).1) (Q' x a b z).2 s τ)
    (c : Bool × Bool) (w : Fin 5 → ℂ)
    (hhb : ‖hitBase c w‖ < r₁_c) (hw3 : ‖w 3‖ < 2) (hw4 : ‖w 4‖ < 2) :
    AtlasSame O' phi' (lab.symm c, w) (Q' (hitBase c w) c.1 c.2 (hitDir w)) := by
  have hhb_rc : ‖hitBase c w‖ < r_c0 := by linarith
  have hwU' : w ∈ U' (lab.symm c) := by
    rw [hU'_eq, Equiv.apply_symm_apply]; exact ⟨hhb_rc, hw3, hw4⟩
  obtain ⟨hQU, s_q, τ_q, _, hhit_q⟩ := hQ'_hit (hitBase c w) hhb c.1 c.2 (hitDir w)
  set lam : ℂ := (if ‖w 3‖ ≤ 1 then 1 else (w 3)⁻¹) * (if ‖w 4‖ ≤ 1 then 1 else (w 4)⁻¹)
  have hlam_ne : lam ≠ 0 := by
    apply mul_ne_zero
    · split_ifs with h1'
      · exact one_ne_zero
      · exact inv_ne_zero (fun hz => h1' (by simp [hz]))
    · split_ifs with h2'
      · exact one_ne_zero
      · exact inv_ne_zero (fun hz => h2' (by simp [hz]))
  have hlam_le : ‖lam‖ ≤ 1 := by
    have h1 : ‖(if ‖w 3‖ ≤ 1 then (1 : ℂ) else (w 3)⁻¹)‖ ≤ 1 := by
      split_ifs with h1'
      · simp
      · rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h1').le
    have h2 : ‖(if ‖w 4‖ ≤ 1 then (1 : ℂ) else (w 4)⁻¹)‖ ≤ 1 := by
      split_ifs with h2'
      · simp
      · rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h2').le
    dsimp only [lam]; rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
  have hk0_eq : (F_can (hitBase c w)).mulVec (nullDir ((p1Normal c.1 (hitDir w).1).1,
      (p1Normal c.2 (hitDir w).2).1) ((p1Normal c.1 (hitDir w).1).2,
      (p1Normal c.2 (hitDir w).2).2)) = lam • canonDir F_can c w := by
    unfold canonDir; rw [← Matrix.mulVec_smul]; congr 1; ext ⟨a, b⟩
    simp only [nullDir, hitDir, Pi.smul_apply, smul_eq_mul, p1Normal, lam]
    rcases c with ⟨c1, c2⟩
    by_cases h1' : ‖w 3‖ ≤ 1 <;> by_cases h2' : ‖w 4‖ ≤ 1 <;> simp only [h1', h2', ↓reduceIte]
    · ring
    · have hw40 : w 4 ≠ 0 := fun hz => h2' (by simp [hz])
      cases c2 <;> fin_cases b <;> simp [p1Spinor, p1Hat] <;> field_simp [hw40]
    · have hw30 : w 3 ≠ 0 := fun hz => h1' (by simp [hz])
      cases c1 <;> fin_cases a <;> simp [p1Spinor, p1Hat] <;> field_simp [hw30]
    · have hw30 : w 3 ≠ 0 := fun hz => h1' (by simp [hz])
      have hw40 : w 4 ≠ 0 := fun hz => h2' (by simp [hz])
      cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
        simp [p1Spinor, p1Hat] <;> field_simp [hw30, hw40]
  have hk_lt : ‖canonDir F_can c w‖ < K_c := hFcan_bd c (hitBase c w) (hitDir w) hhb_rc hw3 hw4
  have hlk_lt : ‖lam • canonDir F_can c w‖ < K_c := by
    rw [← hk0_eq]
    exact hFcan_bd _ _ _ hhb_rc
      (by simp only [p1Normal]; split_ifs with h1'; · linarith
          · rw [norm_inv]; exact lt_trans (inv_lt_one_of_one_lt₀ (not_le.mp h1')) (by norm_num))
      (by simp only [p1Normal]; split_ifs with h2'; · linarith
          · rw [norm_inv]; exact lt_trans (inv_lt_one_of_one_lt₀ (not_le.mp h2')) (by norm_num))
  have hltq : ‖lam * τ_q‖ < Tm_c := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hlam_le) hhit_q.1
  have hrep := hFlowRep gN γ_can ρ₀_c r_c0 K_c Tm_c
    (fun z hz => ⟨(hg_c z hz).1, (hg_c z hz).2.2⟩) hγcan hγcan_bd
    (hitBase c w) (canonDir F_can c w) 0 lam hhb_rc hk_lt (by rw [norm_zero]; linarith)
    (by rw [(hγcan.2 _ _ hhb_rc hk_lt).1]; exact hhb_rc)
    (by rw [(hγcan.2 _ _ hhb_rc hk_lt).2.1]; exact hlk_lt)
    τ_q hhit_q.1 (by simpa using hltq)
  rw [(hγcan.2 _ _ hhb_rc hk_lt).1, (hγcan.2 _ _ hhb_rc hk_lt).2.1, zero_add] at hrep
  have hhit_w : canonHitAt F_can γ_can Tm_c (hitBase c w) (canonDir F_can c w)
      (lab (Q' (hitBase c w) c.1 c.2 (hitDir w)).1) (Q' (hitBase c w) c.1 c.2 (hitDir w)).2
      (lam⁻¹ * s_q) (lam * τ_q) := by
    refine ⟨hltq, by rw [← hrep.1, ← hk0_eq]; exact hhit_q.2.1, ?_⟩
    have hder := hrep.2; rw [← hk0_eq, hhit_q.2.2] at hder
    have hsc := congrArg (lam⁻¹ • ·) hder
    simp only [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul] at hsc
    exact hsc.symm
  have hmemO' : w ∈ O' (lab.symm c) (Q' (hitBase c w) c.1 c.2 (hitDir w)).1 := by
    rw [hO'_eq, Equiv.apply_symm_apply]
    exact ⟨hwU', _, hQU, lam⁻¹ * s_q, lam * τ_q, hhit_w⟩
  obtain ⟨_, _, _, huniq⟩ := hphi'_spec (lab.symm c) (Q' (hitBase c w) c.1 c.2 (hitDir w)).1 w hmemO'
  rw [Equiv.apply_symm_apply] at huniq
  exact ⟨hmemO', (huniq _ _ _ hQU hhit_w).1.symm⟩

private lemma s31b2a0a_canon_diff_bound
    {Λ : ℂ} {gN : MetricField} {F_N F_can : Point → Matrix Index Index ℂ}
    {γ_N : Point → Point → ℂ → Point} {ρ_N r_big Tm_N ρ₀_c r_c0 r₁_c r_ev r_base : ℝ}
    {κ : Type} {lab : κ ≃ Bool × Bool}
    {U' : κ → Set (Fin 5 → ℂ)} {O' : κ → κ → Set (Fin 5 → ℂ)}
    {phi' : κ → κ → (Fin 5 → ℂ) → Fin 5 → ℂ}
    {alpha' : κ → (Fin 5 → ℂ) → (Fin 5 → ℂ) →L[ℂ] ℂ}
    {Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ)}
    {C_can : CalibratedAffineTuple κ}
    (hHit : IsHitFlowData gN F_N γ_N ρ_N r_big 5 Tm_N)
    (hgN0 : gN 0 = FixedTangent.metric)
    (hAtlas' : IsHoloAtlas 5 U' O' phi')
    (hCcanObj : IsCalibratedAffineObject Λ C_can)
    (hr1_pos : 0 < r₁_c) (hrc_lt : r_c0 < ρ₀_c) (_hr_ev_pos : 0 < r_ev) (hr_base_pos : 0 < r_base)
    (hg_c : ∀ y : Point, ‖y‖ < ρ₀_c →
      (∀ a b, AnalyticAt ℂ (fun x => gN x a b) y) ∧ (∀ a b, gN y a b = gN y b a) ∧ (gN y).det ≠ 0)
    (hFcan : IsRadialFrameOn gN r_c0 F_can)
    (hU'_eq : ∀ i : κ, U' i = canonChart r_c0 (lab i))
    (halpha'_eq : ∀ i : κ, ∀ w ∈ U' i, ∀ δ : Fin 5 → ℂ,
      alpha' i w δ = metricPair (gN (hitBase (lab i) w)) (canonDir F_can (lab i) w) (hitBase (lab i) δ))
    (hU_sub : ∀ j, C_can.U j ⊆ U' j)
    (hU_sky0 : ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O' (Q' 0 ab1 ab2 z0) j →
      atlasCoord phi' (Q' 0 ab1 ab2 z0) j ∈ C_can.U j)
    (hO_eq : C_can.O = (fun i j => O' i j ∩ C_can.U i ∩ (phi' i j) ⁻¹' C_can.U j))
    (halpha_eq : C_can.alpha = alpha')
    (hw_rep_O' : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
      ‖hitBase c w‖ < r₁_c → ‖w 3‖ < 2 → ‖w 4‖ < 2 →
      AtlasSame O' phi' (lab.symm c, w) (Q' (hitBase c w) c.1 c.2 (hitDir w)))
    (hQ0_same : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), AtlasSame O' phi' (C_can.Q 0 ab1 ab2 z) (Q' 0 ab1 ab2 z))
    (hQ0_chart : ∀ (a b : Bool) (z : ℂ × ℂ) (j : κ), AtlasInChart C_can.O (C_can.Q 0 a b z) j →
      (∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (0, z), AtlasInChart C_can.O (C_can.Q p.1 a b p.2) j) ∧
      ContDiffAt ℂ 2 (fun p : MPt × (ℂ × ℂ) => atlasCoord C_can.phi (C_can.Q p.1 a b p.2) j) (0, z))
    (hQ0_sky : IsSkyAt C_can.O C_can.phi C_can.alpha C_can.c C_can.Q 0) :
    ∃ (M r_c : ℝ), 0 ≤ M ∧ 0 < r_c ∧ r_c ≤ r_base ∧
      (∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
        ‖hitBase c w‖ < r_c → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 →
        ‖skyKod C_can.phi C_can.alpha C_can.Q (hitBase c w)
            (Pi.single (p1Hat c.1, p1Hat c.2) 1) c.1 c.2 (hitDir w) (lab.symm c) -
          metricPair (gN (hitBase c w)) (canonDir F_N c w)
            (Pi.single (p1Hat c.1, p1Hat c.2) 1)‖ ≤ M) ∧
      (∀ x : Point, ‖x‖ < r_c → ∀ q : Index, ‖(gN x)⁻¹ q q‖ < 1 / (2 * (M + 1))) := by
  classical
  have hper : ∀ c : Bool × Bool, ∃ (M : ℝ) (r_b : ℝ), 0 ≤ M ∧ 0 < r_b ∧ r_b ≤ r_base ∧
      ∀ w : Fin 5 → ℂ, ‖hitBase c w‖ < r_b → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 →
        ‖skyKod C_can.phi C_can.alpha C_can.Q (hitBase c w)
            (Pi.single (p1Hat c.1, p1Hat c.2) 1) c.1 c.2 (hitDir w) (lab.symm c) -
          metricPair (gN (hitBase c w)) (canonDir F_N c w)
            (Pi.single (p1Hat c.1, p1Hat c.2) 1)‖ ≤ M := by
    intro c
    let Kz : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) (7 / 4) ×ˢ Metric.closedBall (0 : ℂ) (7 / 4)
    have hKz : IsCompact Kz := (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)
    let g_fn : MPt × (ℂ × ℂ) → ℂ := fun xz =>
      skyKod C_can.phi C_can.alpha C_can.Q xz.1 (Pi.single (p1Hat c.1, p1Hat c.2) 1)
        c.1 c.2 xz.2 (lab.symm c) -
      metricPair (gN xz.1) ((F_N xz.1).mulVec (nullDir c xz.2)) (Pi.single (p1Hat c.1, p1Hat c.2) 1)
    have hcont : ∀ z ∈ Kz, ContinuousAt g_fn (0, z) := by
      intro z hz
      have hw0 : (0 : MPt) = hitBase c ![0, 0, 0, z.1, z.2] := by
        ext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
        cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;> simp [hitBase, p1Hat, p1Other]
      have hhd0 : hitDir ![0, 0, 0, z.1, z.2] = z := by ext <;> simp [hitDir]
      have hmem_z1 : ‖z.1‖ ≤ 7 / 4 := by simpa using hz.1
      have hmem_z2 : ‖z.2‖ ≤ 7 / 4 := by simpa using hz.2
      have h0in : AtlasInChart C_can.O (C_can.Q 0 c.1 c.2 z) (lab.symm c) := by
        have h1 := hw_rep_O' c ![0, 0, 0, z.1, z.2]
          (by rw [← hw0, norm_zero]; exact hr1_pos) (by simp; linarith) (by simp; linarith)
        rw [← hw0, hhd0] at h1
        have h2 := s31b2a0a_atlasSame_symm hAtlas' (hQ0_same c.1 c.2 z)
        have h12 := s31b2a0a_atlasSame_trans hAtlas' h1 h2
        have hsym := s31b2a0a_atlasSame_symm hAtlas' h12
        have hQU0 : (C_can.Q 0 c.1 c.2 z).2 ∈ C_can.U (C_can.Q 0 c.1 c.2 z).1 :=
          (hCcanObj.1.1.2.1 _ _).2
            (hQ0_sky.1 c.1 c.2 z c.1 c.2 z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
        have hwU0 : (![0, 0, 0, z.1, z.2] : Fin 5 → ℂ) ∈ C_can.U (lab.symm c) := by
          have hsym1 := s31b2a0a_atlasSame_symm hAtlas' h1
          have := hU_sky0 c.1 c.2 z (lab.symm c) hsym1.1
          simpa only [atlasCoord, hsym1.2] using this
        rw [hO_eq]
        exact ⟨⟨hsym.1, hQU0⟩, by simpa only [Set.mem_preimage, hsym.2] using hwU0⟩
      obtain ⟨_, hCh_c2⟩ := hQ0_chart c.1 c.2 z (lab.symm c) h0in
      have hQ_c1 : ContDiffAt ℂ 1 (fun xz : MPt × (ℂ × ℂ) =>
          atlasCoord C_can.phi (C_can.Q xz.1 c.1 c.2 xz.2) (lab.symm c)) (0, z) :=
        hCh_c2.of_le (by norm_num)
      have hsky_cont : ContinuousAt (fun xz : MPt × (ℂ × ℂ) =>
          skyKod C_can.phi C_can.alpha C_can.Q xz.1 (Pi.single (p1Hat c.1, p1Hat c.2) 1)
            c.1 c.2 xz.2 (lab.symm c)) (0, z) := by
        unfold skyKod
        have hsame0 : AtlasSame C_can.O C_can.phi (C_can.Q 0 c.1 c.2 z)
            (lab.symm c, atlasCoord C_can.phi (C_can.Q 0 c.1 c.2 z) (lab.symm c)) := ⟨h0in, rfl⟩
        have hQ0_U : atlasCoord C_can.phi (C_can.Q 0 c.1 c.2 z) (lab.symm c) ∈ U' (lab.symm c) :=
          hU_sub (lab.symm c) ((hCcanObj.1.1.2.1 _ _).2 (s31b2a0a_atlasSame_symm hCcanObj.1.1 hsame0).1)
        have hQ0_cont := hQ_c1.continuousAt
        have hder_cont : ContinuousAt (fun xz : MPt × (ℂ × ℂ) =>
            fderiv ℂ (fun y : MPt => atlasCoord C_can.phi (C_can.Q y c.1 c.2 xz.2) (lab.symm c))
              xz.1 (Pi.single (p1Hat c.1, p1Hat c.2) 1)) (0, z) := by
          have hfd := (hQ_c1.continuousAt_fderiv (by decide)).clm_apply
            (continuousAt_const (y := ((Pi.single (p1Hat c.1, p1Hat c.2) (1 : ℂ), (0 : ℂ × ℂ)) : MPt × (ℂ × ℂ))))
          refine hfd.congr ?_
          filter_upwards [hCh_c2.eventually (by decide)] with xz hxz
          have hcomp := (hxz.differentiableAt (by decide)).hasFDerivAt.comp xz.1
            (hasFDerivAt_prodMk_left (𝕜 := ℂ) xz.1 xz.2)
          rw [show (fun y : MPt => atlasCoord C_can.phi (C_can.Q y c.1 c.2 xz.2) (lab.symm c)) =
              (fun p : MPt × (ℂ × ℂ) => atlasCoord C_can.phi (C_can.Q p.1 c.1 c.2 p.2) (lab.symm c)) ∘
                (fun e : MPt => (e, xz.2)) from rfl, hcomp.fderiv]
          simp [ContinuousLinearMap.comp_apply]
        let p_a : (Fin 5 → ℂ) × (Fin 5 → ℂ) :=
          (atlasCoord C_can.phi (C_can.Q 0 c.1 c.2 z) (lab.symm c),
            fderiv ℂ (fun y => atlasCoord C_can.phi (C_can.Q y c.1 c.2 z) (lab.symm c)) 0
              (Pi.single (p1Hat c.1, p1Hat c.2) 1))
        have halpha_cont : ContinuousAt (fun p : (Fin 5 → ℂ) × (Fin 5 → ℂ) =>
            C_can.alpha (lab.symm c) p.1 p.2) p_a := by
          have hU'open : IsOpen (U' (lab.symm c)) := hAtlas'.1 (lab.symm c)
          have hEqA : (fun p : (Fin 5 → ℂ) × (Fin 5 → ℂ) => C_can.alpha (lab.symm c) p.1 p.2) =ᶠ[𝓝 p_a]
              (fun p : (Fin 5 → ℂ) × (Fin 5 → ℂ) =>
                metricPair (gN (hitBase c p.1)) (canonDir F_can c p.1) (hitBase c p.2)) := by
            filter_upwards [(hU'open.prod isOpen_univ).mem_nhds ⟨hQ0_U, mem_univ _⟩] with p hp
            rw [halpha_eq, halpha'_eq (lab.symm c) p.1 hp.1 p.2, Equiv.apply_symm_apply]
          refine ContinuousAt.congr ?_ hEqA.symm
          have hhb_cont : Continuous (hitBase c) := by
            refine continuous_pi fun q => ?_
            unfold hitBase; split_ifs <;> fun_prop
          have hhb0_lt : ‖hitBase c (atlasCoord C_can.phi (C_can.Q 0 c.1 c.2 z) (lab.symm c))‖ < r_c0 := by
            rw [hU'_eq, Equiv.apply_symm_apply] at hQ0_U; exact hQ0_U.1
          unfold metricPair canonDir dotProduct
          refine tendsto_finsetSum _ fun a _ => ContinuousAt.mul ?_ ?_
          · simp only [Matrix.mulVec, dotProduct]
            refine tendsto_finsetSum _ fun b _ => ContinuousAt.mul ?_ ?_
            · exact ((hFcan.2 _ (mem_ball_zero_iff.mpr hhb0_lt)).1 a b).continuousAt.comp_of_eq
                (hhb_cont.continuousAt.comp (continuousAt_fst (p := p_a))) rfl
            · have hnd_cont : Continuous (fun w : Fin 5 → ℂ => nullDir c (hitDir w) b) := by
                unfold nullDir hitDir p1Spinor; split_ifs <;> fun_prop
              exact hnd_cont.continuousAt.comp_of_eq (continuousAt_fst (p := p_a)) rfl
          · simp only [Matrix.mulVec, dotProduct]
            refine tendsto_finsetSum _ fun b _ => ContinuousAt.mul ?_ ?_
            · exact ((hg_c _ (lt_trans hhb0_lt hrc_lt)).1 a b).continuousAt.comp_of_eq
                (hhb_cont.continuousAt.comp (continuousAt_fst (p := p_a))) rfl
            · exact (continuous_apply b).continuousAt.comp_of_eq
                (hhb_cont.continuousAt.comp (continuousAt_snd (p := p_a))) rfl
        exact halpha_cont.comp_of_eq (hQ0_cont.prodMk hder_cont) rfl
      have hmp_cont : ContinuousAt (fun xz : MPt × (ℂ × ℂ) =>
          metricPair (gN xz.1) ((F_N xz.1).mulVec (nullDir c xz.2))
            (Pi.single (p1Hat c.1, p1Hat c.2) 1)) (0, z) := by
        unfold metricPair dotProduct
        refine tendsto_finsetSum _ fun a _ => ContinuousAt.mul ?_ ?_
        · simp only [Matrix.mulVec, dotProduct]
          refine tendsto_finsetSum _ fun b _ => ContinuousAt.mul ?_ ?_
          · exact ((hHit.2.2.2.2.2.1.2 0 (Metric.mem_ball_self hHit.1)).1 a b).continuousAt.comp_of_eq
              (continuousAt_fst (p := ((0 : MPt), z))) rfl
          · have hnd : Continuous (fun q : ℂ × ℂ => nullDir c q b) := by
              unfold nullDir p1Spinor; split_ifs <;> fun_prop
            exact hnd.continuousAt.comp_of_eq (continuousAt_snd (p := ((0 : MPt), z))) rfl
        · simp only [Matrix.mulVec, dotProduct]
          refine tendsto_finsetSum _ fun b _ => ContinuousAt.mul
            (((hHit.2.2.2.2.1 0 (by rw [norm_zero]; linarith [hHit.1, hHit.2.2.1])).1 a b).continuousAt.comp_of_eq
              (continuousAt_fst (p := ((0 : MPt), z))) rfl) continuousAt_const
      exact hsky_cont.sub hmp_cont
    have hloc : ∀ z ∈ Kz, ∃ (r₁ : ℝ) (M₁ : ℝ), 0 < r₁ ∧ 0 ≤ M₁ ∧
        ∀ x : MPt, ‖x‖ < r₁ → ∀ z' ∈ Metric.ball z r₁, ‖g_fn (x, z')‖ ≤ M₁ := by
      intro z hz
      obtain ⟨δ, hδp, hδ⟩ := Metric.continuousAt_iff.mp (hcont z hz) 1 zero_lt_one
      refine ⟨δ, ‖g_fn (0, z)‖ + 1, hδp, by positivity, fun x hx z' hz' => ?_⟩
      have hdist : dist (g_fn (x, z')) (g_fn (0, z)) < 1 := by
        apply hδ
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [dist_zero_right] using hx, Metric.mem_ball.mp hz'⟩
      rw [dist_eq_norm] at hdist
      linarith [norm_sub_norm_le (g_fn (x, z')) (g_fn (0, z))]
    choose rz Mz hrz_pos hMz_nn hrz_bd using hloc
    obtain ⟨Sfin, hS_sub, hS_fin, hS_cov⟩ := hKz.elim_finite_subcover_image
      (c := fun z => if hz : z ∈ Kz then Metric.ball z (rz z hz) else ∅)
      (fun z hz => by simp only [hz, dite_true]; exact Metric.isOpen_ball)
      (fun z hz => mem_biUnion hz (by simp only [hz, dite_true]; exact Metric.mem_ball_self (hrz_pos z hz)))
    let Sfs := hS_fin.toFinset
    let r_b : ℝ := Sfs.fold min r_base (fun z => if hz : z ∈ Kz then rz z hz else r_base)
    let M : ℝ := Sfs.fold max 0 (fun z => if hz : z ∈ Kz then Mz z hz else 0)
    have hr_b_pos : 0 < r_b := by
      dsimp only [r_b]; induction Sfs using Finset.induction_on with
      | empty => simpa using hr_base_pos
      | insert a s ha ih => simp only [Finset.fold_insert ha]; split_ifs with haK; exact lt_min (hrz_pos a haK) ih; exact lt_min hr_base_pos ih
    have hr_b_le : r_b ≤ r_base := by
      dsimp only [r_b]; induction Sfs using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.fold_insert ha]; exact le_trans (min_le_right _ _) ih
    have hr_b_mem : ∀ z ∈ Sfs, r_b ≤ (if hz : z ∈ Kz then rz z hz else r_base) := by
      dsimp only [r_b]; induction Sfs using Finset.induction_on with
      | empty => intro z hz; exact absurd hz (Finset.notMem_empty z)
      | insert a s ha ih =>
        intro z hz; simp only [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hz with rfl | hs
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih z hs)
    have hM_nn : 0 ≤ M := by
      dsimp only [M]; induction Sfs using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)
    have hM_mem : ∀ z ∈ Sfs, (if hz : z ∈ Kz then Mz z hz else 0) ≤ M := by
      dsimp only [M]; induction Sfs using Finset.induction_on with
      | empty => intro z hz; exact absurd hz (Finset.notMem_empty z)
      | insert a s ha ih =>
        intro z hz; simp only [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hz with rfl | hs
        · exact le_max_left _ _
        · exact le_trans (ih z hs) (le_max_right _ _)
    refine ⟨M, r_b, hM_nn, hr_b_pos, hr_b_le, fun w hhb hw3 hw4 => ?_⟩
    have hzK : hitDir w ∈ Kz := ⟨by simp [hitDir, hw3.le], by simp [hitDir, hw4.le]⟩
    obtain ⟨z, hzS, hz_ball⟩ := mem_iUnion₂.mp (hS_cov hzK)
    have hzS' : z ∈ Sfs := hS_fin.mem_toFinset.mpr hzS
    have hzK' : z ∈ Kz := hS_sub hzS
    simp only [hzK', dite_true] at hz_ball
    have hrb_le_rz : r_b ≤ rz z hzK' := by simpa [hzK'] using hr_b_mem z hzS'
    have hMz_le_M : Mz z hzK' ≤ M := by simpa [hzK'] using hM_mem z hzS'
    exact le_trans (hrz_bd z hzK' (hitBase c w) (lt_of_lt_of_le hhb hrb_le_rz) (hitDir w) hz_ball) hMz_le_M
  obtain ⟨M00, r00, hM00, hr00, hr00b, h00⟩ := hper (false, false)
  obtain ⟨M01, r01, _, hr01, _, h01⟩ := hper (false, true)
  obtain ⟨M10, r10, _, hr10, _, h10⟩ := hper (true, false)
  obtain ⟨M11, r11, _, hr11, _, h11⟩ := hper (true, true)
  let M : ℝ := max (max M00 M01) (max M10 M11)
  let r_b : ℝ := min (min r00 r01) (min r10 r11)
  have hM_nn : 0 ≤ M := le_trans hM00 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hr_b_pos : 0 < r_b := lt_min (lt_min hr00 hr01) (lt_min hr10 hr11)
  have hr_b_le : r_b ≤ r_base := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hr00b)
  have hM_bd : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
      ‖hitBase c w‖ < r_b → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 →
      ‖skyKod C_can.phi C_can.alpha C_can.Q (hitBase c w)
          (Pi.single (p1Hat c.1, p1Hat c.2) 1) c.1 c.2 (hitDir w) (lab.symm c) -
        metricPair (gN (hitBase c w)) (canonDir F_N c w)
          (Pi.single (p1Hat c.1, p1Hat c.2) 1)‖ ≤ M := by
    rintro ⟨c1, c2⟩ w hhb hw3 hw4; cases c1 <;> cases c2
    · exact le_trans (h00 w (lt_of_lt_of_le hhb (le_trans (min_le_left _ _) (min_le_left _ _))) hw3 hw4) (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (h01 w (lt_of_lt_of_le hhb (le_trans (min_le_left _ _) (min_le_right _ _))) hw3 hw4) (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans (h10 w (lt_of_lt_of_le hhb (le_trans (min_le_right _ _) (min_le_left _ _))) hw3 hw4) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (h11 w (lt_of_lt_of_le hhb (le_trans (min_le_right _ _) (min_le_right _ _))) hw3 hw4) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h0_zero : ∀ q : Index, (gN 0)⁻¹ q q = 0 := by
    intro q
    have hηinv : FixedTangent.metric⁻¹ = FixedTangent.metric := by
      apply Matrix.inv_eq_right_inv; ext ⟨a1, a2⟩ ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        simp [FixedTangent.metric, FixedTangent.epsilonLower, Matrix.mul_apply,
          Fin.sum_univ_two, Fintype.sum_prod_type]
    rw [hgN0, hηinv]; rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [FixedTangent.metric, FixedTangent.epsilonLower]
  have hper_inv : ∀ q : Index, ∃ r_q > 0, ∀ x : Point, ‖x‖ < r_q → ‖(gN x)⁻¹ q q‖ < 1 / (2 * (M + 1)) := by
    intro q
    have h0ρ : ‖(0 : Point)‖ < ρ_N := by rw [norm_zero]; linarith [hHit.1, hHit.2.2.1]
    have hci := (AnalyticMatrixInverse.analyticAt_inverse_component gN
      (hHit.2.2.2.2.1 0 h0ρ).1 (hHit.2.2.2.2.1 0 h0ρ).2.2 q q).continuousAt
    obtain ⟨δ, hδp, hδ⟩ := Metric.continuousAt_iff.mp hci (1 / (2 * (M + 1))) (by positivity)
    exact ⟨δ, hδp, fun x hx => by simpa [dist_eq_norm, h0_zero q] using hδ (by simpa [dist_zero_right] using hx)⟩
  obtain ⟨r00', hr00', h00'⟩ := hper_inv (0, 0); obtain ⟨r01', hr01', h01'⟩ := hper_inv (0, 1)
  obtain ⟨r10', hr10', h10'⟩ := hper_inv (1, 0); obtain ⟨r11', hr11', h11'⟩ := hper_inv (1, 1)
  let r_c : ℝ := min r_b (min (min r00' r01') (min r10' r11'))
  refine ⟨M, r_c, hM_nn, lt_min hr_b_pos (lt_min (lt_min hr00' hr01') (lt_min hr10' hr11')),
    le_trans (min_le_left _ _) hr_b_le,
    fun c w hhb hw3 hw4 => hM_bd c w (lt_of_lt_of_le hhb (min_le_left _ _)) hw3 hw4, fun x hx ⟨a, b⟩ => ?_⟩
  fin_cases a <;> fin_cases b
  · exact h00' x (lt_of_lt_of_le hx (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
  · exact h01' x (lt_of_lt_of_le hx (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
  · exact h10' x (lt_of_lt_of_le hx (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  · exact h11' x (lt_of_lt_of_le hx (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))

private lemma s31b2a0a_canon_skyKod_pt
    {gN : MetricField} {F_N F_can : Point → Matrix Index Index ℂ}
    {γ_N : Point → Point → ℂ → Point} {ρ_N r_big Tm_N r_base M : ℝ}
    {κ : Type} {lab : κ ≃ Bool × Bool}
    {U' : κ → Set (Fin 5 → ℂ)} {alpha' : κ → (Fin 5 → ℂ) → (Fin 5 → ℂ) →L[ℂ] ℂ}
    {C_can : CalibratedAffineTuple κ}
    (hHit : IsHitFlowData gN F_N γ_N ρ_N r_big 5 Tm_N)
    (hAtlasC : IsHoloAtlas 5 C_can.U C_can.O C_can.phi)
    (hU_sub : ∀ j, C_can.U j ⊆ U' j)
    (halpha_eq : C_can.alpha = alpha')
    (halpha'_eq : ∀ i : κ, ∀ w ∈ U' i, ∀ δ : Fin 5 → ℂ,
      alpha' i w δ = metricPair (gN (hitBase (lab i) w)) (canonDir F_can (lab i) w) (hitBase (lab i) δ))
    (hRepC : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
      ‖hitBase c w‖ < r_base → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 →
      w ∈ C_can.U (lab.symm c) ∧
      AtlasSame C_can.O C_can.phi (lab.symm c, w) (C_can.Q (hitBase c w) c.1 c.2 (hitDir w)))
    (c : Bool × Bool) (w : Fin 5 → ℂ)
    (hhb_base : ‖hitBase c w‖ < r_base) (hhb_big : ‖hitBase c w‖ < r_big)
    (hw3 : ‖w 3‖ < 7 / 4) (hw4 : ‖w 4‖ < 7 / 4)
    (hFeqx : F_can (hitBase c w) = F_N (hitBase c w))
    (hM_nn : 0 ≤ M)
    (hα_bd : ‖skyKod C_can.phi C_can.alpha C_can.Q (hitBase c w)
        (Pi.single (p1Hat c.1, p1Hat c.2) 1) c.1 c.2 (hitDir w) (lab.symm c) -
      metricPair (gN (hitBase c w)) (canonDir F_N c w)
        (Pi.single (p1Hat c.1, p1Hat c.2) 1)‖ ≤ M)
    (hinv_hat : ‖(gN (hitBase c w))⁻¹ (p1Hat c.1, p1Hat c.2) (p1Hat c.1, p1Hat c.2)‖ <
      1 / (2 * (M + 1)))
    (hQ_c2 : ContDiffAt ℂ 2
      (fun yz : MPt × (ℂ × ℂ) => atlasCoord C_can.phi (C_can.Q yz.1 c.1 c.2 yz.2) (lab.symm c))
      (hitBase c w, hitDir w))
    (hLeg : ∀ v : ℂ × ℂ,
      C_can.alpha (lab.symm c)
        (atlasCoord C_can.phi (C_can.Q (hitBase c w) c.1 c.2 (hitDir w)) (lab.symm c))
        (fderiv ℂ (fun z' => atlasCoord C_can.phi (C_can.Q (hitBase c w) c.1 c.2 z') (lab.symm c))
          (hitDir w) v) = 0)
    (hRec_x : ∀ (v : MPt) (wz : ℂ × ℂ),
      (fderiv ℂ (fun yz : MPt × (ℂ × ℂ) => atlasCoord C_can.phi (C_can.Q yz.1 c.1 c.2 yz.2) (lab.symm c))
        (hitBase c w, hitDir w)) (v, wz) = 0 →
      ∀ u : MPt, metricPair (gN (hitBase c w)) v u =
        affineVerticalPairing C_can (hitBase c w) c.1 c.2 (hitDir w) (lab.symm c) v wz u)
    (hTau_nz : ∀ (v : MPt) (wz : ℂ × ℂ),
      (fderiv ℂ (fun yz : MPt × (ℂ × ℂ) => atlasCoord C_can.phi (C_can.Q yz.1 c.1 c.2 yz.2) (lab.symm c))
        (hitBase c w, hitDir w)) (v, wz) = 0 →
      (v, wz) ≠ 0 →
      (fderiv ℂ (fun yz : MPt × (ℂ × ℂ) => C_can.tau yz.1 c.1 c.2 yz.2 (lab.symm c))
        (hitBase c w, hitDir w)) (v, wz) ≠ 0) :
    ∀ u : MPt,
      skyKod C_can.phi C_can.alpha C_can.Q (hitBase c w) u c.1 c.2 (hitDir w) (lab.symm c) =
        metricPair (gN (hitBase c w)) (canonDir F_N c w) u := by
  obtain ⟨hwU, hsame⟩ := hRepC c w hhb_base hw3 hw4
  set x := hitBase c w
  set k₀ := canonDir F_N c w
  have hQ_coord : atlasCoord C_can.phi (C_can.Q x c.1 c.2 (hitDir w)) (lab.symm c) = w :=
    (s31b2a0a_atlasSame_symm hAtlasC hsame).2
  have hhyp : ∀ u : MPt, u (p1Hat c.1, p1Hat c.2) = 0 →
      skyKod C_can.phi C_can.alpha C_can.Q x u c.1 c.2 (hitDir w) (lab.symm c) =
        metricPair (gN x) k₀ u := by
    intro u hu0
    let wu : ℂ → Fin 5 → ℂ := fun t =>
      ![w 0 + t * u (p1Other c.1, p1Hat c.2), w 1 + t * u (p1Hat c.1, p1Other c.2),
        w 2 + t * u (p1Other c.1, p1Other c.2), w 3, w 4]
    have hwu_hb : ∀ t : ℂ, hitBase c (wu t) = x + t • u := by
      intro t; ext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
      cases c1 <;> cases c2 <;> simp only [p1Hat, Bool.false_eq_true, ↓reduceIte] at hu0 <;>
        fin_cases a <;> fin_cases b <;>
        (simp [hitBase, wu, x, p1Hat, p1Other]; try exact Or.inr hu0)
    have hwu_dir : ∀ t : ℂ, hitDir (wu t) = hitDir w := fun _ => rfl
    have hwu_der : HasDerivAt wu ![u (p1Other c.1, p1Hat c.2), u (p1Hat c.1, p1Other c.2),
        u (p1Other c.1, p1Other c.2), 0, 0] 0 := by
      let v5 : Fin 5 → ℂ := ![u (p1Other c.1, p1Hat c.2), u (p1Hat c.1, p1Other c.2),
        u (p1Other c.1, p1Other c.2), 0, 0]
      have hfd : HasFDerivAt wu (ContinuousLinearMap.pi fun j : Fin 5 =>
          ContinuousLinearMap.toSpanSingleton ℂ (v5 j)) 0 := by
        rw [hasFDerivAt_pi]; intro j; fin_cases j
        · exact (show HasDerivAt (fun t : ℂ => wu t 0) (v5 0) 0 from by
            simpa only [wu, v5, Matrix.cons_val_zero, one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const (u (p1Other c.1, p1Hat c.2))).const_add (w 0)).hasFDerivAt
        · exact (show HasDerivAt (fun t : ℂ => wu t 1) (v5 1) 0 from by
            simpa only [wu, v5, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const (u (p1Hat c.1, p1Other c.2))).const_add (w 1)).hasFDerivAt
        · exact (show HasDerivAt (fun t : ℂ => wu t 2) (v5 2) 0 from by
            simpa only [wu, v5, Matrix.cons_val, one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const (u (p1Other c.1, p1Other c.2))).const_add (w 2)).hasFDerivAt
        · exact (by simpa [wu, v5] using hasDerivAt_const (0 : ℂ) (w 3) :
            HasDerivAt (fun t : ℂ => wu t 3) (v5 3) 0).hasFDerivAt
        · exact (by simpa [wu, v5] using hasDerivAt_const (0 : ℂ) (w 4) :
            HasDerivAt (fun t : ℂ => wu t 4) (v5 4) 0).hasFDerivAt
      convert hfd.hasDerivAt using 1
      ext j; simp [v5]
    have hEq_t : (fun t : ℂ => atlasCoord C_can.phi (C_can.Q (x + t • u) c.1 c.2 (hitDir w)) (lab.symm c))
        =ᶠ[𝓝 (0 : ℂ)] wu := by
      have hcont_t : ContinuousAt (fun t : ℂ => x + t • u) 0 := by fun_prop
      filter_upwards [hcont_t.tendsto.eventually
        (Metric.isOpen_ball.mem_nhds (show x + (0 : ℂ) • u ∈ Metric.ball 0 r_base by simpa using hhb_base))] with t ht
      rw [dist_zero_right] at ht
      have hrep_t := (hRepC c (wu t) (by rw [hwu_hb t]; exact ht) hw3 hw4).2
      rw [hwu_hb t, hwu_dir t] at hrep_t
      exact (s31b2a0a_atlasSame_symm hAtlasC hrep_t).2
    have hQ_diff : DifferentiableAt ℂ (fun y : MPt =>
        atlasCoord C_can.phi (C_can.Q y c.1 c.2 (hitDir w)) (lab.symm c)) x := by
      have hd : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) =>
          atlasCoord C_can.phi (C_can.Q p.1 c.1 c.2 p.2) (lab.symm c)) (x, hitDir w) :=
        hQ_c2.differentiableAt (by decide)
      exact hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℂ) x (hitDir w)).differentiableAt
    have hpath : HasDerivAt (fun t : ℂ => x + t • u) u (0 : ℂ) := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const u).const_add x
    have hQ_fd : HasFDerivAt (fun y : MPt =>
        atlasCoord C_can.phi (C_can.Q y c.1 c.2 (hitDir w)) (lab.symm c))
        (fderiv ℂ (fun y : MPt => atlasCoord C_can.phi (C_can.Q y c.1 c.2 (hitDir w)) (lab.symm c)) x)
        ((fun t : ℂ => x + t • u) (0 : ℂ)) := by simpa using hQ_diff.hasFDerivAt
    have hcomp := hQ_fd.comp_hasDerivAt (0 : ℂ) hpath
    have hder_eq : fderiv ℂ (fun y : MPt =>
        atlasCoord C_can.phi (C_can.Q y c.1 c.2 (hitDir w)) (lab.symm c)) x u =
        ![u (p1Other c.1, p1Hat c.2), u (p1Hat c.1, p1Other c.2), u (p1Other c.1, p1Other c.2), 0, 0] :=
      (hcomp.congr_of_eventuallyEq hEq_t.symm).unique hwu_der
    unfold skyKod
    rw [hQ_coord, hder_eq, halpha_eq, halpha'_eq (lab.symm c) w (hU_sub _ hwU),
      Equiv.apply_symm_apply]
    have hhb_δ : hitBase c ![u (p1Other c.1, p1Hat c.2), u (p1Hat c.1, p1Other c.2),
        u (p1Other c.1, p1Other c.2), 0, 0] = u := by
      ext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
      cases c1 <;> cases c2 <;> simp only [p1Hat, Bool.false_eq_true, ↓reduceIte] at hu0 <;>
        fin_cases a <;> fin_cases b <;>
        (simp [hitBase, p1Hat, p1Other]; try exact hu0.symm)
    rw [hhb_δ]
    unfold canonDir; rw [hFeqx]; rfl
  let Lmap : (MPt × (ℂ × ℂ)) →L[ℂ] P9Pt :=
    fderiv ℂ (fun yz : MPt × (ℂ × ℂ) => atlasCoord C_can.phi (C_can.Q yz.1 c.1 c.2 yz.2) (lab.symm c))
      (x, hitDir w)
  have hfr : Module.finrank ℂ P9Pt < Module.finrank ℂ (MPt × (ℂ × ℂ)) := by
    simp [Module.finrank_prod, Fintype.card_prod]
  have hker_ne : LinearMap.ker Lmap.toLinearMap ≠ ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Lmap.toLinearMap
    have hrg : Module.finrank ℂ (LinearMap.range Lmap.toLinearMap) ≤ Module.finrank ℂ P9Pt :=
      Submodule.finrank_le _
    intro hbot
    rw [hbot, finrank_bot, add_zero] at hrn
    omega
  obtain ⟨vw, hvw_ker, hvw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hvw_eq0 : Lmap vw = 0 := hvw_ker
  have hΘ_ne : fderiv ℂ (fun yz : MPt × (ℂ × ℂ) => C_can.tau yz.1 c.1 c.2 yz.2 (lab.symm c))
      (x, hitDir w) vw ≠ 0 := hTau_nz vw.1 vw.2 hvw_eq0 hvw_ne
  set Θ : ℂ := fderiv ℂ (fun yz : MPt × (ℂ × ℂ) => C_can.tau yz.1 c.1 c.2 yz.2 (lab.symm c))
    (x, hitDir w) vw
  set v' : MPt := Θ⁻¹ • vw.1
  have hv'_pair : ∀ u : MPt, metricPair (gN x) v' u =
      skyKod C_can.phi C_can.alpha C_can.Q x u c.1 c.2 (hitDir w) (lab.symm c) := by
    intro u
    have h1 := hRec_x vw.1 vw.2 hvw_eq0 u
    unfold affineVerticalPairing at h1
    have hsc : metricPair (gN x) v' u = Θ⁻¹ * metricPair (gN x) vw.1 u := by
      simp [v', metricPair, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hsc, h1, ← mul_assoc, inv_mul_cancel₀ hΘ_ne, one_mul]
  have hv'_null : metricPair (gN x) v' v' = 0 := by
    rw [hv'_pair v']
    have hsc : skyKod C_can.phi C_can.alpha C_can.Q x v' c.1 c.2 (hitDir w) (lab.symm c) =
        Θ⁻¹ * skyKod C_can.phi C_can.alpha C_can.Q x vw.1 c.1 c.2 (hitDir w) (lab.symm c) := by
      simp [v', skyKod, map_smul, smul_eq_mul]
    rw [hsc]
    have hsplit : fderiv ℂ (fun y => atlasCoord C_can.phi (C_can.Q y c.1 c.2 (hitDir w)) (lab.symm c)) x vw.1 +
        fderiv ℂ (fun z' => atlasCoord C_can.phi (C_can.Q x c.1 c.2 z') (lab.symm c)) (hitDir w) vw.2 = 0 := by
      have hdiff := hQ_c2.differentiableAt (by decide)
      have h1 : fderiv ℂ (fun y => atlasCoord C_can.phi (C_can.Q y c.1 c.2 (hitDir w)) (lab.symm c)) x vw.1 =
          Lmap (vw.1, 0) := by
        have hcomp := hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℂ) x (hitDir w))
        rw [show (fun y : MPt => atlasCoord C_can.phi (C_can.Q y c.1 c.2 (hitDir w)) (lab.symm c)) =
            (fun yz : MPt × (ℂ × ℂ) => atlasCoord C_can.phi (C_can.Q yz.1 c.1 c.2 yz.2) (lab.symm c)) ∘
              (fun e : MPt => (e, hitDir w)) from rfl, hcomp.fderiv]; rfl
      have h2 : fderiv ℂ (fun z' => atlasCoord C_can.phi (C_can.Q x c.1 c.2 z') (lab.symm c)) (hitDir w) vw.2 =
          Lmap (0, vw.2) := by
        have hcomp := hdiff.hasFDerivAt.comp (hitDir w) (hasFDerivAt_prodMk_right (𝕜 := ℂ) x (hitDir w))
        rw [show (fun z' : ℂ × ℂ => atlasCoord C_can.phi (C_can.Q x c.1 c.2 z') (lab.symm c)) =
            (fun yz : MPt × (ℂ × ℂ) => atlasCoord C_can.phi (C_can.Q yz.1 c.1 c.2 yz.2) (lab.symm c)) ∘
              (fun z' : ℂ × ℂ => (x, z')) from rfl, hcomp.fderiv]; rfl
      rw [h1, h2, ← map_add]
      have : (vw.1, (0 : ℂ × ℂ)) + (0, vw.2) = vw := by ext <;> simp
      rw [this]; exact hvw_eq0
    have hleg : C_can.alpha (lab.symm c) w
        (fderiv ℂ (fun z' => atlasCoord C_can.phi (C_can.Q x c.1 c.2 z') (lab.symm c)) (hitDir w) vw.2) = 0 := by
      simpa only [hQ_coord] using hLeg vw.2
    have hsk0 : skyKod C_can.phi C_can.alpha C_can.Q x vw.1 c.1 c.2 (hitDir w) (lab.symm c) = 0 := by
      unfold skyKod; rw [hQ_coord]
      have hsum := congrArg (C_can.alpha (lab.symm c) w) hsplit
      rw [map_add, map_zero, hleg, add_zero] at hsum
      exact hsum
    rw [hsk0, mul_zero]
  set hat : Index := (p1Hat c.1, p1Hat c.2)
  set α : ℂ := skyKod C_can.phi C_can.alpha C_can.Q x (Pi.single hat 1) c.1 c.2 (hitDir w) (lab.symm c) -
    metricPair (gN x) k₀ (Pi.single hat 1)
  have hsym_g : (gN x)ᵀ = gN x := by
    ext a b; exact (hHit.2.2.2.2.1 x (lt_trans hhb_big hHit.2.2.1)).2.1 b a
  have hgv : (gN x).mulVec (v' - k₀) = α • (Pi.single hat (1 : ℂ) : MPt) := by
    ext q
    have hdot_q : (gN x).mulVec (v' - k₀) q = metricPair (gN x) (v' - k₀) (Pi.single q 1) := by
      unfold metricPair
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsym_g, dotProduct_comm]
      simp [dotProduct, Pi.single_apply]
    rw [hdot_q]
    by_cases hq : q = hat
    · subst hq
      have hsub : metricPair (gN x) (v' - k₀) (Pi.single hat 1) =
          metricPair (gN x) v' (Pi.single hat 1) - metricPair (gN x) k₀ (Pi.single hat 1) := by
        simp [metricPair, dotProduct, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, hv'_pair]; simp [α]
    · have hsub : metricPair (gN x) (v' - k₀) (Pi.single q 1) =
          metricPair (gN x) v' (Pi.single q 1) - metricPair (gN x) k₀ (Pi.single q 1) := by
        simp [metricPair, dotProduct, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, hv'_pair, hhyp (Pi.single q 1) (by simp [hq]), sub_self]
      simp [hq]
  have hgN_det : (gN x).det ≠ 0 := (hHit.2.2.2.2.1 x (lt_trans hhb_big hHit.2.2.1)).2.2
  set nvec : MPt := (gN x)⁻¹.mulVec (Pi.single hat (1 : ℂ))
  have hv'_eq : v' = k₀ + α • nvec := by
    have hinv := congrArg (fun z => (gN x)⁻¹.mulVec z) hgv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hgN_det),
      Matrix.one_mulVec, Matrix.mulVec_smul] at hinv
    exact eq_add_of_sub_eq' hinv
  have hk₀_null : metricPair (gN x) k₀ k₀ = 0 := by
    have h0 := (hHit.2.2.2.2.2.1.2 x (mem_ball_zero_iff.mpr hhb_big)).2.1
    have hηnull : metricPair FixedTangent.metric (nullDir c (hitDir w)) (nullDir c (hitDir w)) = 0 := by
      simp [metricPair, FixedTangent.metric, FixedTangent.epsilonLower, nullDir, p1Spinor,
        dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fintype.sum_prod_type]
      rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> simp [p1Hat] <;> ring
    rw [← hηnull, ← h0]; unfold k₀ canonDir metricPair
    conv_rhs =>
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hkn : metricPair (gN x) k₀ nvec = k₀ hat := by
    unfold nvec metricPair
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hgN_det),
      Matrix.one_mulVec]
    simp [dotProduct, Pi.single_apply]
  have hnn : metricPair (gN x) nvec nvec = (gN x)⁻¹ hat hat := by
    unfold nvec metricPair
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hgN_det),
      Matrix.one_mulVec]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hsym_mp : metricPair (gN x) nvec k₀ = metricPair (gN x) k₀ nvec := by
    unfold metricPair
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsym_g, dotProduct_comm]
  have hquad : α * (2 * k₀ hat + α * (gN x)⁻¹ hat hat) = 0 := by
    have h0 := hv'_null
    rw [hv'_eq] at h0
    have hexp : metricPair (gN x) (k₀ + α • nvec) (k₀ + α • nvec) =
        metricPair (gN x) k₀ k₀ + α * metricPair (gN x) k₀ nvec +
        α * metricPair (gN x) nvec k₀ + α * α * metricPair (gN x) nvec nvec := by
      simp only [metricPair, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hexp, hk₀_null, hsym_mp, hkn, hnn] at h0
    linear_combination h0
  have hk₀_hat_lb : (1 : ℝ) / 2 ≤ ‖k₀ hat‖ :=
    s31b2a0a_canon_dir_hat_lb hHit c w hhb_big hw3 hw4
  have hfac_ne : 2 * k₀ hat + α * (gN x)⁻¹ hat hat ≠ 0 := by
    intro h0
    have h1 : ‖2 * k₀ hat‖ = ‖α * (gN x)⁻¹ hat hat‖ := by
      have : 2 * k₀ hat = -(α * (gN x)⁻¹ hat hat) := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    rw [norm_mul, norm_mul, Complex.norm_ofNat] at h1
    have h2 : ‖α‖ * ‖(gN x)⁻¹ hat hat‖ ≤ M * (1 / (2 * (M + 1))) :=
      mul_le_mul hα_bd hinv_hat.le (norm_nonneg _) hM_nn
    have h3 : M * (1 / (2 * (M + 1))) < 1 / 2 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hα0 : α = 0 := (mul_eq_zero.mp hquad).resolve_right hfac_ne
  have hv'_k₀ : v' = k₀ := by rw [hv'_eq, hα0, zero_smul, add_zero]
  intro u; rw [← hv'_pair, hv'_k₀]

private lemma s31b2a0a_canon_hit_atlasSame
    {gN : MetricField} {F_N F_can : Point → Matrix Index Index ℂ}
    {γ_N γ_can : Point → Point → ℂ → Point} {ρ_N r_big Tm_N r_c0 K_c Tm_c r_base : ℝ}
    {κ : Type} {lab : κ ≃ Bool × Bool}
    {U' : κ → Set (Fin 5 → ℂ)} {O' : κ → κ → Set (Fin 5 → ℂ)}
    {phi' : κ → κ → (Fin 5 → ℂ) → Fin 5 → ℂ} {c' : κ → κ → (Fin 5 → ℂ) → ℂ}
    {C_can : CalibratedAffineTuple κ}
    (hHit : IsHitFlowData gN F_N γ_N ρ_N r_big 5 Tm_N)
    (hFcan_bd : ∀ d y z, ‖y‖ < r_c0 → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖F_can y *ᵥ nullDir d z‖ < K_c)
    (hO'_eq : ∀ i j : κ, O' i j =
      {w | w ∈ U' i ∧ ∃ w' ∈ U' j, ∃ s τ,
        canonHitAt F_can γ_can Tm_c (hitBase (lab i) w) (canonDir F_can (lab i) w) (lab j) w' s τ})
    (hphi'_spec : ∀ i j : κ, ∀ w ∈ O' i j,
      phi' i j w ∈ U' j ∧ ∃ τ,
        canonHitAt F_can γ_can Tm_c (hitBase (lab i) w) (canonDir F_can (lab i) w)
          (lab j) (phi' i j w) (c' i j w)⁻¹ τ ∧
        (∀ w' s' τ', w' ∈ U' j →
          canonHitAt F_can γ_can Tm_c (hitBase (lab i) w) (canonDir F_can (lab i) w)
            (lab j) w' s' τ' → w' = phi' i j w ∧ τ' = τ))
    (hU_sub : ∀ j, C_can.U j ⊆ U' j)
    (hO_eq : C_can.O = (fun i j => O' i j ∩ C_can.U i ∩ (phi' i j) ⁻¹' C_can.U j))
    (hphi_eq : C_can.phi = phi')
    (hFeq : ∀ y : Point, ‖y‖ < min r_c0 r_big → F_can y = F_N y)
    (hγeq : ∀ x k : Point, ‖x‖ < min r_c0 r_big → ‖k‖ < min K_c 5 →
      ∀ t : ℂ, ‖t‖ < min Tm_c Tm_N → γ_can x k t = γ_N x k t)
    (hr_base_le_m : r_base ≤ min r_c0 r_big)
    (hr_base_le_tm : r_base ≤ min (Tm_c / 5) (Tm_N / 5))
    (c d : Bool × Bool) (w w' : Fin 5 → ℂ)
    (hhb_base : ‖hitBase c w‖ < r_base) (hw3 : ‖w 3‖ < 7 / 4) (hw4 : ‖w 4‖ < 7 / 4)
    (hhb'_base : ‖hitBase d w'‖ < r_base) (_hw3' : ‖w' 3‖ < 7 / 4) (_hw4' : ‖w' 4‖ < 7 / 4)
    (hwU : w ∈ C_can.U (lab.symm c)) (hwU' : w' ∈ C_can.U (lab.symm d))
    (s τ : ℂ) (hhit : canonHitAt F_N γ_N Tm_N (hitBase c w) (canonDir F_N c w) d w' s τ) :
    AtlasSame C_can.O C_can.phi (lab.symm c, w) (lab.symm d, w') := by
  have hhb_m : ‖hitBase c w‖ < min r_c0 r_big := lt_of_lt_of_le hhb_base hr_base_le_m
  have hhb'_m : ‖hitBase d w'‖ < min r_c0 r_big := lt_of_lt_of_le hhb'_base hr_base_le_m
  have hk_lb : (1 : ℝ) / 2 ≤ ‖canonDir F_N c w‖ :=
    le_trans (s31b2a0a_canon_dir_hat_lb hHit c w (lt_of_lt_of_le hhb_m (min_le_right _ _)) hw3 hw4)
      (norm_le_pi_norm (canonDir F_N c w) (p1Hat c.1, p1Hat c.2))
  have hτ_small : ‖τ‖ < min Tm_c Tm_N := by
    set x := hitBase c w
    set k := canonDir F_N c w
    have hk_lt5 : ‖k‖ < 5 := hHit.2.2.2.2.2.2.2.1 c x (hitDir w)
      (lt_of_lt_of_le hhb_m (min_le_right _ _)) (by dsimp [hitDir]; linarith) (by dsimp [hitDir]; linarith)
    let f : ℝ → Point := fun u => γ_N x k ((u : ℂ) * τ) - x - ((u : ℂ) * τ) • k
    have hf_diff : ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivAt f (τ • (deriv (γ_N x k) ((u : ℂ) * τ) - k)) u := by
      intro u hu
      have hu_norm : ‖(u : ℂ) * τ‖ < Tm_N := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu.2) hhit.1
      have hg_d : DifferentiableAt ℂ (fun q : Point × Point × ℂ => γ_N q.1 q.2.1 q.2.2) (x, k, (u : ℂ) * τ) :=
        (hHit.2.2.2.2.2.2.2.2.2.1 (x, k, (u : ℂ) * τ)
          ⟨lt_of_lt_of_le hhb_m (min_le_right _ _), hk_lt5, hu_norm⟩).differentiableAt
      have hγd : HasDerivAt (γ_N x k) (deriv (γ_N x k) ((u : ℂ) * τ)) ((u : ℂ) * τ) :=
        (hg_d.comp (f := fun t : ℂ => (x, k, t)) ((u : ℂ) * τ) ((differentiableAt_const x).prodMk
          ((differentiableAt_const k).prodMk differentiableAt_id))).hasDerivAt
      have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * τ) τ u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const τ
      have h1 : HasDerivAt (fun r : ℝ => γ_N x k ((r : ℂ) * τ)) (τ • deriv (γ_N x k) ((u : ℂ) * τ)) u := by
        simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply] using
          (hγd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
      have h2 : HasDerivAt (fun r : ℝ => ((r : ℂ) * τ) • k) (τ • k) u := hlin.smul_const k
      have h3 := (h1.fun_sub (hasDerivAt_const u x)).fun_sub h2
      rw [sub_zero, ← smul_sub] at h3
      exact h3
    have hbd_f : ‖f 1 - f 0‖ ≤ ((1 / 100 : ℝ) * ‖τ‖) * ‖(1 : ℝ) - 0‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hf_diff u hu).hasDerivWithinAt) (fun u hu => ?_) (convex_Icc 0 1)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hu_norm : ‖(u : ℂ) * τ‖ < Tm_N := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu.2) hhit.1
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hHit.2.2.2.2.2.2.2.2.2.2.2.1 x k ((u : ℂ) * τ) (lt_of_lt_of_le hhb_m (min_le_right _ _))
          hk_lt5 hu_norm).1 (norm_nonneg _)
    have hf0 : f 0 = 0 := by
      simp [f, (hHit.2.2.2.2.2.2.1.2 x k (lt_of_lt_of_le hhb_m (min_le_right _ _)) hk_lt5).1]
    have hf1 : f 1 = hitBase d w' - x - τ • k := by simp [f, hhit.2.1]
    rw [hf1, hf0, sub_zero, sub_zero, norm_one, mul_one] at hbd_f
    have htri : ‖τ • k‖ - ‖hitBase d w' - x‖ ≤ ‖hitBase d w' - x - τ • k‖ := by
      have := norm_sub_norm_le (τ • k) (hitBase d w' - x)
      conv_rhs at this => rw [norm_sub_rev]
      exact this
    rw [norm_smul] at htri
    have hdif_x : ‖hitBase d w' - x‖ < 2 * r_base := by
      calc ‖hitBase d w' - x‖ ≤ ‖hitBase d w'‖ + ‖x‖ := norm_sub_le _ _
        _ < r_base + r_base := add_lt_add hhb'_base hhb_base
        _ = 2 * r_base := by ring
    have hmul_lb : (1 / 2 : ℝ) * ‖τ‖ ≤ ‖τ‖ * ‖k‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hk_lb (norm_nonneg _)
    have : ‖τ‖ < 5 * r_base := by
      have hr_pos : 0 < r_base := lt_of_le_of_lt (norm_nonneg x) hhb_base; linarith
    exact lt_min (by linarith [le_trans hr_base_le_tm (min_le_left _ _)])
      (by linarith [le_trans hr_base_le_tm (min_le_right _ _)])
  have hk_lt_m : ‖canonDir F_N c w‖ < min K_c 5 := by
    refine lt_min ?_ (hHit.2.2.2.2.2.2.2.1 c (hitBase c w) (hitDir w)
      (lt_of_lt_of_le hhb_m (min_le_right _ _)) (by dsimp [hitDir]; linarith) (by dsimp [hitDir]; linarith))
    unfold canonDir; rw [← hFeq _ hhb_m]
    exact hFcan_bd c (hitBase c w) (hitDir w) (lt_of_lt_of_le hhb_m (min_le_left _ _))
      (by dsimp [hitDir]; linarith) (by dsimp [hitDir]; linarith)
  have hhit_can : canonHitAt F_can γ_can Tm_c (hitBase c w) (canonDir F_can c w) d w' s τ := by
    have hcd_eq : canonDir F_can c w = canonDir F_N c w := by unfold canonDir; rw [hFeq _ hhb_m]
    have hcd'_eq : canonDir F_can d w' = canonDir F_N d w' := by unfold canonDir; rw [hFeq _ hhb'_m]
    refine ⟨lt_of_lt_of_le hτ_small (min_le_left _ _), ?_, ?_⟩
    · rw [hcd_eq, hγeq _ _ hhb_m hk_lt_m τ hτ_small]; exact hhit.2.1
    · rw [hcd_eq, hcd'_eq]
      have hEq_nhds : γ_can (hitBase c w) (canonDir F_N c w) =ᶠ[𝓝 τ]
          γ_N (hitBase c w) (canonDir F_N c w) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hτ_small)] with t ht
        exact hγeq _ _ hhb_m hk_lt_m t (mem_ball_zero_iff.mp ht)
      rw [hEq_nhds.deriv_eq]; exact hhit.2.2
  have hw_O' : w ∈ O' (lab.symm c) (lab.symm d) := by
    rw [hO'_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨hU_sub _ hwU, w', hU_sub _ hwU', s, τ, hhit_can⟩
  obtain ⟨_, _, _, huniq⟩ := hphi'_spec (lab.symm c) (lab.symm d) w hw_O'
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at huniq
  have hphi_eq_w : phi' (lab.symm c) (lab.symm d) w = w' := (huniq w' s τ (hU_sub _ hwU') hhit_can).1.symm
  refine ⟨?_, by rw [hphi_eq]; exact hphi_eq_w⟩
  rw [hO_eq]
  exact ⟨⟨hw_O', hwU⟩, by simpa only [Set.mem_preimage, hphi_eq_w] using hwU'⟩

private lemma s31b2a0a_skyKod_canon
    (hFrameUniq : ∀ {g : MetricField} {F₁ F₂ : Point → Matrix Index Index ℂ} {ρ : ℝ},
      (∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0) →
      IsRadialFrameOn g ρ F₁ → IsRadialFrameOn g ρ F₂ → ∀ y : Point, ‖y‖ < ρ → F₁ y = F₂ y)
    (hGeodUniq : T_4_2_geodesic_unique)
    (hFlowRep : T_4_2_flow_reparam)
    (hChart : T_4_3_sky_coord_chart)
    {Λ : ℂ} {gN : MetricField} {F_N : Point → Matrix Index Index ℂ}
    {γ_N : Point → Point → ℂ → Point} {ρ_N r_big Tm_N : ℝ}
    (hHit : IsHitFlowData gN F_N γ_N ρ_N r_big 5 Tm_N)
    (hgN0 : gN 0 = FixedTangent.metric)
    {κ : Type} [Fintype κ] {S_can : RayTuple κ} {C_can : CalibratedAffineTuple κ}
    (hRayObj : IsRayObjectT Λ S_can)
    (hCan : IsCanonicalRayOf Λ gN S_can)
    (hCcanObj : IsCalibratedAffineObject Λ C_can)
    (hCcanRec : CalibratedAffineRecovers C_can gN)
    (hMatch : match S_can with
      | (U', O', phi', alpha', c', Q', _, _, _, _, _) =>
        (∀ j, C_can.U j ⊆ U' j) ∧
        (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O' (Q' 0 ab1 ab2 z0) j →
          atlasCoord phi' (Q' 0 ab1 ab2 z0) j ∈ C_can.U j) ∧
        C_can.O = (fun i j => O' i j ∩ C_can.U i ∩ (phi' i j) ⁻¹' C_can.U j) ∧
        C_can.phi = phi' ∧ C_can.alpha = alpha' ∧ C_can.c = c' ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O' phi' (C_can.Q x ab1 ab2 z) (Q' x ab1 ab2 z))) :
    ∃ (lab : κ ≃ Bool × Bool) (r_c : ℝ), 0 < r_c ∧ r_c ≤ r_big ∧
      (∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
        ‖hitBase c w‖ < r_c → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 →
        w ∈ C_can.U (lab.symm c) ∧
        AtlasSame C_can.O C_can.phi (lab.symm c, w) (C_can.Q (hitBase c w) c.1 c.2 (hitDir w)) ∧
        ∀ u : MPt,
          skyKod C_can.phi C_can.alpha C_can.Q (hitBase c w) u c.1 c.2 (hitDir w) (lab.symm c) =
            metricPair (gN (hitBase c w)) (canonDir F_N c w) u) ∧
      (∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
        ‖hitBase c w‖ < r_c → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 →
        ‖hitBase d w'‖ < r_c → ‖w' 3‖ < 7 / 4 → ‖w' 4‖ < 7 / 4 →
        (∃ s τ : ℂ, canonHitAt F_N γ_N Tm_N (hitBase c w) (canonDir F_N c w) d w' s τ) →
        AtlasSame C_can.O C_can.phi (lab.symm c, w) (lab.symm d, w')) := by
  rcases S_can with ⟨U', O', phi', alpha', c', Q', G', H', I', Y', T'⟩
  have hAtlas' : IsHoloAtlas 5 U' O' phi' := hRayObj.1.1.1
  obtain ⟨lab, F_can, γ_can, P_can, ρ₀_c, r_c0, r₁_c, K_c, Tm_c,
    hr1_pos, h5r1, h3rc, hrc_lt, _, hg_c, hFcan, hγcan, _, hFcan_bd, hγcan_bd,
    hU'_eq, hO'_eq, hphi'_spec, halpha'_eq, _, _, hQ'_hit⟩ := hCan
  have hphi'_spec' : ∀ i j : κ, ∀ w ∈ O' i j,
      phi' i j w ∈ U' j ∧ ∃ τ,
        canonHitAt F_can γ_can Tm_c (hitBase (lab i) w) (canonDir F_can (lab i) w)
          (lab j) (phi' i j w) (c' i j w)⁻¹ τ ∧
        (∀ w' s' τ', w' ∈ U' j →
          canonHitAt F_can γ_can Tm_c (hitBase (lab i) w) (canonDir F_can (lab i) w)
            (lab j) w' s' τ' → w' = phi' i j w ∧ τ' = τ) := fun i j w hw => by
    obtain ⟨h1, τ, h2, h3, _⟩ := hphi'_spec i j w hw
    exact ⟨h1, τ, h2, h3⟩
  have hr_m_pos : 0 < min r_c0 r_big := lt_min (by linarith) hHit.1
  obtain ⟨hFeq, hγeq⟩ := s31b2a0a_canon_flow_eq hFrameUniq hGeodUniq hHit (by linarith) h3rc hrc_lt
    hg_c hFcan hγcan hγcan_bd
  have hw_rep_O' : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
      ‖hitBase c w‖ < r₁_c → ‖w 3‖ < 2 → ‖w 4‖ < 2 →
      AtlasSame O' phi' (lab.symm c, w) (Q' (hitBase c w) c.1 c.2 (hitDir w)) :=
    s31b2a0a_canon_rep_O' hFlowRep hr1_pos h5r1 h3rc hg_c hγcan hFcan_bd hγcan_bd
      hU'_eq hO'_eq hphi'_spec' hQ'_hit
  have hU_cov : ∃ r_u > 0, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
      ‖hitBase c w‖ < r_u → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 → w ∈ C_can.U (lab.symm c) := by
    have hcomp : ∀ c : Bool × Bool, ∃ r_u > 0, ∀ w : Fin 5 → ℂ,
        ‖hitBase c w‖ < r_u → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 → w ∈ C_can.U (lab.symm c) := by
      intro c
      let K0 : Set (Fin 5 → ℂ) := Set.pi Set.univ fun j : Fin 5 =>
        if j.val < 3 then ({0} : Set ℂ) else Metric.closedBall (0 : ℂ) (7 / 4)
      have hK0_comp : IsCompact K0 :=
        isCompact_univ_pi fun j => by split_ifs; exact isCompact_singleton; exact isCompact_closedBall _ _
      have hK0_sub : K0 ⊆ C_can.U (lab.symm c) := by
        intro w hw
        have h0 : w 0 = 0 := by simpa using hw 0 (mem_univ _)
        have h1 : w 1 = 0 := by simpa using hw 1 (mem_univ _)
        have h2 : w 2 = 0 := by simpa using hw 2 (mem_univ _)
        have h3 : ‖w 3‖ ≤ 7 / 4 := by simpa using hw 3 (mem_univ _)
        have h4 : ‖w 4‖ ≤ 7 / 4 := by simpa using hw 4 (mem_univ _)
        have hhb : hitBase c w = 0 := by
          ext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
          cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;> simp [hitBase, p1Hat, p1Other, h0, h1, h2]
        have hrep0 := hw_rep_O' c w (by rw [hhb, norm_zero]; exact hr1_pos) (by linarith) (by linarith)
        rw [hhb] at hrep0
        have hsym0 := s31b2a0a_atlasSame_symm hAtlas' hrep0
        simpa only [atlasCoord, hsym0.2] using hMatch.2.1 c.1 c.2 (hitDir w) (lab.symm c) hsym0.1
      obtain ⟨δu, hδu_pos, hδu⟩ := hK0_comp.exists_thickening_subset_open (hCcanObj.1.1.1 (lab.symm c)) hK0_sub
      refine ⟨δu, hδu_pos, fun w hhb hw3 hw4 => hδu (Metric.mem_thickening_iff.mpr ⟨![0, 0, 0, w 3, w 4],
        fun j _ => by fin_cases j <;> simp [hw3.le, hw4.le], ?_⟩)⟩
      rw [dist_eq_norm, pi_norm_lt_iff hδu_pos]; intro j; fin_cases j
      · have h0 := lt_of_le_of_lt (norm_le_pi_norm (hitBase c w) (p1Other c.1, p1Hat c.2)) hhb
        rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> simpa [hitBase, p1Hat, p1Other] using h0
      · have h1 := lt_of_le_of_lt (norm_le_pi_norm (hitBase c w) (p1Hat c.1, p1Other c.2)) hhb
        rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> simpa [hitBase, p1Hat, p1Other] using h1
      · have h2 := lt_of_le_of_lt (norm_le_pi_norm (hitBase c w) (p1Other c.1, p1Other c.2)) hhb
        rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> simpa [hitBase, p1Hat, p1Other] using h2
      · simpa using hδu_pos
      · simpa using hδu_pos
    obtain ⟨r00, hr00, h00⟩ := hcomp (false, false); obtain ⟨r01, hr01, h01⟩ := hcomp (false, true)
    obtain ⟨r10, hr10, h10⟩ := hcomp (true, false); obtain ⟨r11, hr11, h11⟩ := hcomp (true, true)
    refine ⟨min (min r00 r01) (min r10 r11), lt_min (lt_min hr00 hr01) (lt_min hr10 hr11), fun ⟨c1, c2⟩ w hhb hw3 hw4 => ?_⟩
    cases c1 <;> cases c2
    · exact h00 w (lt_of_lt_of_le hhb (le_trans (min_le_left _ _) (min_le_left _ _))) hw3 hw4
    · exact h01 w (lt_of_lt_of_le hhb (le_trans (min_le_left _ _) (min_le_right _ _))) hw3 hw4
    · exact h10 w (lt_of_lt_of_le hhb (le_trans (min_le_right _ _) (min_le_left _ _))) hw3 hw4
    · exact h11 w (lt_of_lt_of_le hhb (le_trans (min_le_right _ _) (min_le_right _ _))) hw3 hw4
  obtain ⟨r_u, hr_u_pos, hU_cov⟩ := hU_cov
  obtain ⟨r_ev, hr_ev_pos, hr_ev⟩ := Metric.eventually_nhds_iff.mp
    (hCcanRec.2.and (hMatch.2.2.2.2.2.2.and
      ((hChart κ C_can.U C_can.O C_can.phi C_can.alpha C_can.c C_can.Q hCcanObj.1).and
        (hCcanObj.1.2.2.2.and hCcanObj.2.2.2.2.1))))
  let r_base : ℝ := min (min r_u r_ev) (min r₁_c (min (min r_c0 r_big) (min (Tm_c / 5) (Tm_N / 5))))
  have hr_base_pos : 0 < r_base :=
    lt_min (lt_min hr_u_pos hr_ev_pos)
      (lt_min hr1_pos (lt_min hr_m_pos (lt_min (by linarith) (by linarith [hHit.1, hHit.2.1]))))
  have hRepC : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
      ‖hitBase c w‖ < r_base → ‖w 3‖ < 7 / 4 → ‖w 4‖ < 7 / 4 →
      w ∈ C_can.U (lab.symm c) ∧
      AtlasSame C_can.O C_can.phi (lab.symm c, w) (C_can.Q (hitBase c w) c.1 c.2 (hitDir w)) := by
    intro c w hhb hw3 hw4
    have hwU : w ∈ C_can.U (lab.symm c) :=
      hU_cov c w (lt_of_lt_of_le hhb (le_trans (min_le_left _ _) (min_le_left _ _))) hw3 hw4
    have hhb_ev : dist (hitBase c w) 0 < r_ev := by
      rw [dist_zero_right]; exact lt_of_lt_of_le hhb (le_trans (min_le_left _ _) (min_le_right _ _))
    have hhb_r1 : ‖hitBase c w‖ < r₁_c :=
      lt_of_lt_of_le hhb (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1 := hw_rep_O' c w hhb_r1 (by linarith) (by linarith)
    have h2 := s31b2a0a_atlasSame_symm hAtlas' ((hr_ev hhb_ev).2.1 c.1 c.2 (hitDir w))
    have h12 := s31b2a0a_atlasSame_trans hAtlas' h1 h2
    have hQU_C : (C_can.Q (hitBase c w) c.1 c.2 (hitDir w)).2 ∈
        C_can.U (C_can.Q (hitBase c w) c.1 c.2 (hitDir w)).1 :=
      (hCcanObj.1.1.2.1 _ _).2
        ((hr_ev hhb_ev).2.2.2.1.1 c.1 c.2 (hitDir w) c.1 c.2 (hitDir w)
          ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    refine ⟨hwU, ?_, ?_⟩
    · rw [hMatch.2.2.1]
      exact ⟨⟨h12.1, hwU⟩, by simpa only [Set.mem_preimage, h12.2] using hQU_C⟩
    · rw [hMatch.2.2.2.1]; exact h12.2
  have h0ev := hr_ev (y := 0) (by simpa using hr_ev_pos)
  obtain ⟨M, r_c, hM_nn, hr_c_pos, hr_c_le_base, hM_bd, hinv_bd⟩ :=
    s31b2a0a_canon_diff_bound hHit hgN0 hAtlas' hCcanObj hr1_pos hrc_lt hr_ev_pos hr_base_pos
      hg_c hFcan hU'_eq halpha'_eq hMatch.1 hMatch.2.1 hMatch.2.2.1 hMatch.2.2.2.2.1
      hw_rep_O' h0ev.2.1 h0ev.2.2.1 h0ev.2.2.2.1
  have hr_base_le_m : r_base ≤ min r_c0 r_big :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_base_le_tm : r_base ≤ min (Tm_c / 5) (Tm_N / 5) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hr_c_le_big : r_c ≤ r_big := le_trans hr_c_le_base (le_trans hr_base_le_m (min_le_right _ _))
  refine ⟨lab, r_c, hr_c_pos, hr_c_le_big, ?_, ?_⟩
  · intro c w hhb hw3 hw4
    have hhb_base : ‖hitBase c w‖ < r_base := lt_of_lt_of_le hhb hr_c_le_base
    have hhb_m : ‖hitBase c w‖ < min r_c0 r_big := lt_of_lt_of_le hhb_base hr_base_le_m
    have hhb_ev : dist (hitBase c w) 0 < r_ev := by
      rw [dist_zero_right]; exact lt_of_lt_of_le hhb_base (le_trans (min_le_left _ _) (min_le_right _ _))
    obtain ⟨hwU, hsame⟩ := hRepC c w hhb_base hw3 hw4
    have hQ_in : AtlasInChart C_can.O (C_can.Q (hitBase c w) c.1 c.2 (hitDir w)) (lab.symm c) :=
      (s31b2a0a_atlasSame_symm hCcanObj.1.1 hsame).1
    refine ⟨hwU, hsame, s31b2a0a_canon_skyKod_pt hHit hCcanObj.1.1 hMatch.1 hMatch.2.2.2.2.1 halpha'_eq
      hRepC c w hhb_base (lt_of_lt_of_le hhb_m (min_le_right _ _)) hw3 hw4 (hFeq _ hhb_m)
      hM_nn (hM_bd c w hhb hw3 hw4) (hinv_bd _ hhb _)
      ((hr_ev hhb_ev).2.2.1 c.1 c.2 (hitDir w) (lab.symm c) hQ_in).2
      ((hr_ev hhb_ev).2.2.2.1.2.2.1 c.1 c.2 (hitDir w) (lab.symm c) hQ_in)
      ((hr_ev hhb_ev).1.2.2 c.1 c.2 (hitDir w) (lab.symm c) hQ_in)
      ((hr_ev hhb_ev).2.2.2.2.2.2.2.2 c.1 c.2 (hitDir w) (lab.symm c) hQ_in)⟩
  · intro c d w w' hhb hw3 hw4 hhb' hw3' hw4' ⟨s, τ, hhit⟩
    have hhb_base : ‖hitBase c w‖ < r_base := lt_of_lt_of_le hhb hr_c_le_base
    have hhb'_base : ‖hitBase d w'‖ < r_base := lt_of_lt_of_le hhb' hr_c_le_base
    exact s31b2a0a_canon_hit_atlasSame hHit hFcan_bd hO'_eq hphi'_spec' hMatch.1 hMatch.2.2.1
      hMatch.2.2.2.1 hFeq hγeq hr_base_le_m hr_base_le_tm c d w w' hhb_base hw3 hw4 hhb'_base
      hw3' hw4' (hRepC c w hhb_base hw3 hw4).1 (hRepC d w' hhb'_base hw3' hw4').1 s τ hhit

/-! ### 4. Main Theorem Assembly (`S3.1b2a0a`) -/

theorem S_h_4c2d_lorentz_canon_kodaira_v1_v1
    (hB1 : T_h_4c2d_lorentz_hit_symmetry_and_readout_v1)
    (hFlowRep : T_4_2_flow_reparam)
    (hGeodUniq : T_4_2_geodesic_unique)
    (hChart : T_4_3_sky_coord_chart) :
    T_h_4c2d_lorentz_canon_kodaira_v1 := by
  refine ⟨?_, ?_⟩
  · intro r_G ρ_N G gN φ hρ hG hgN hdet hφ hφ_in hIso
    exact s31b2a0a_isometry_global hρ hG hgN hdet hφ hφ_in hIso
  · intro Λ gN F_N γ_N ρ_N r_big Tm_N κ _ S_can C_can hHit hgN0 hRay hCan hCcan hRec hMatch
    exact s31b2a0a_skyKod_canon hB1.1.1 hGeodUniq hFlowRep hChart hHit hgN0 hRay hCan hCcan hRec hMatch

end ProjectiveTwistorEinsteinGerms.Cards

end
