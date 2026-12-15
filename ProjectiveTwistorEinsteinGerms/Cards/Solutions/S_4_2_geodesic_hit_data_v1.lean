module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_hit_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_flow_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_metric_conservation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_frame_near_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_chart_hit
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

/-- A matrix entrywise `ε`-close to the identity moves vectors by at most `4 ε ‖v‖`. -/
theorem S_4_2_geodesic_hit_data_v1.matvec_close (M : Matrix Index Index ℂ) (v : Point) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ a b, ‖M a b - (1 : Matrix Index Index ℂ) a b‖ ≤ ε) :
    ‖M.mulVec v - v‖ ≤ 4 * ε * ‖v‖ := by
  have he : M.mulVec v - v = (M - 1).mulVec v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [he]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  calc ‖(M - 1).mulVec v m‖ = ‖∑ b, (M - 1) m b * v b‖ := rfl
    _ ≤ ∑ b, ‖(M - 1) m b * v b‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Index, ε * ‖v‖ := by
        apply Finset.sum_le_sum
        intro b _
        rw [norm_mul]
        exact mul_le_mul (h m b) (norm_le_pi_norm v b) (norm_nonneg _) hε
    _ = 4 * ε * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

theorem S_4_2_geodesic_hit_data_v1.nullDir_norm (c : Bool × Bool) (z : ℂ × ℂ) (B : ℝ)
    (hB : 1 ≤ B) (h1 : ‖z.1‖ ≤ B) (h2 : ‖z.2‖ ≤ B) : ‖nullDir c z‖ ≤ B * B := by
  have hs : ∀ (a : Bool) (ζ : ℂ) (s : SpinIndex), ‖ζ‖ ≤ B → ‖p1Spinor a ζ s‖ ≤ B := by
    intro a ζ s hζ
    unfold p1Spinor
    split_ifs
    · rw [norm_one]
      exact hB
    · exact hζ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  rw [show nullDir c z p = p1Spinor c.1 z.1 p.1 * p1Spinor c.2 z.2 p.2 from rfl, norm_mul]
  exact mul_le_mul (hs _ _ _ h1) (hs _ _ _ h2) (norm_nonneg _) (by linarith)

theorem S_4_2_geodesic_hit_data_v1 (hA : T_4_2_geodesic_flow_exists)
    (hB : T_4_2_geodesic_metric_conservation) (hC : T_4_2_hit_implicit)
    (hE : T_4_2_frame_near_identity) (hH : T_4_2_chart_hit) : T_4_2_geodesic_hit_data := by
  unfold T_4_2_geodesic_flow_exists at hA
  unfold T_4_2_geodesic_metric_conservation at hB
  unfold T_4_2_hit_implicit at hC
  unfold T_4_2_frame_near_identity at hE
  unfold T_4_2_chart_hit at hH
  unfold T_4_2_geodesic_hit_data
  intro Λ g hg
  have hg0 : g 0 = metric := hg.2.2.1
  obtain ⟨ρ₀, hρ₀, h2, hflow⟩ := hA Λ g hg
  obtain ⟨RA, TA, γ, hRA, hTA, hanal, hgeo, hbd⟩ :=
    hflow 5 (1 / 100) (by norm_num) (by norm_num)
  obtain ⟨RE, F, hRE, hREρ, hF, hFc⟩ := hE g ρ₀ hρ₀ hg0 h2 (1 / 100) (by norm_num)
  set R := min (min RA RE) (TA / 3) with hR
  have hRpos : 0 < R := lt_min (lt_min hRA hRE) (by linarith)
  have hRA' : R ≤ RA := (min_le_left _ _).trans (min_le_left _ _)
  have hRE' : R ≤ RE := (min_le_left _ _).trans (min_le_right _ _)
  have hRT : 3 * R ≤ TA := by
    have := min_le_right (min RA RE) (TA / 3)
    linarith
  have hRρ : R < ρ₀ := lt_of_le_of_lt hRE' hREρ
  have hflowmono : ∀ r Tm : ℝ, r ≤ RA → Tm ≤ TA → IsGeodesicFlowOn g r 5 Tm γ := by
    intro r Tm hr hTm
    refine ⟨hgeo.1.mono fun q hq => ⟨lt_of_lt_of_le hq.1 hr, hq.2.1,
      lt_of_lt_of_le hq.2.2 hTm⟩, fun x k hx hk => ?_⟩
    obtain ⟨h0, hd0, hacc⟩ := hgeo.2 x k (lt_of_lt_of_le hx hr) hk
    exact ⟨h0, hd0, fun t ht => hacc t (lt_of_lt_of_le ht hTm)⟩
  have hframemono : ∀ r : ℝ, r ≤ RE → IsRadialFrameOn g r F := fun r hr =>
    ⟨hF.1, fun x hx => hF.2 x (Metric.ball_subset_ball hr hx)⟩
  have h4 : ∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < RE → ‖z.1‖ < 2 →
      ‖z.2‖ < 2 → ‖(F y).mulVec (nullDir d z)‖ < 5 := by
    intro d y z hy hz1 hz2
    have hn := S_4_2_geodesic_hit_data_v1.nullDir_norm d z 2 (by norm_num) hz1.le hz2.le
    have hc := S_4_2_geodesic_hit_data_v1.matvec_close (F y) (nullDir d z) (1 / 100)
      (by norm_num) (fun a b => (hFc y hy a b).1)
    calc ‖(F y).mulVec (nullDir d z)‖ =
          ‖((F y).mulVec (nullDir d z) - nullDir d z) + nullDir d z‖ := by rw [sub_add_cancel]
      _ ≤ ‖(F y).mulVec (nullDir d z) - nullDir d z‖ + ‖nullDir d z‖ := norm_add_le _ _
      _ ≤ 4 * (1 / 100) * (2 * 2) + 2 * 2 := by
          have := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 4 * (1 / 100))
          linarith
      _ < 5 := by norm_num
  have hρ5 : ∀ (x k : Point) (t : ℂ), ‖x‖ < RA → ‖k‖ < 5 → ‖t‖ < TA → ‖γ x k t‖ < ρ₀ :=
    fun x k t hx hk ht => (hbd x k t hx hk ht).1
  have hcons := hB g ρ₀ RA 5 TA γ h2 hgeo hρ5
  -- the derivative of the flow in time
  have hflowd : ∀ (x k : Point) (t : ℂ), ‖x‖ < RA → ‖k‖ < 5 → ‖t‖ < TA →
      HasDerivAt (γ x k) (deriv (γ x k) t) t := by
    intro x k t hx hk ht
    have hm : ((x, k, t) : Point × Point × ℂ) ∈ flowDom RA 5 TA := ⟨hx, hk, ht⟩
    have hin : DifferentiableAt ℂ (fun s : ℂ => ((x, k, s) : Point × Point × ℂ)) t := by
      fun_prop
    have hcomp := (hanal _ hm).differentiableAt.comp t hin
    exact hcomp.hasDerivAt
  -- generic hits
  have hgen : ∀ p : Index, ∃ τp : Point × Point → ℂ,
      (∀ q ∈ {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧ 1 / 50 < ‖q.2 p‖},
        ∀ t t' : ℂ, ‖t‖ < TA → ‖t'‖ < TA → γ q.1 q.2 t p = γ q.1 q.2 t' p → t = t') ∧
        DifferentiableOn ℂ τp {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧
          1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * TA} ∧
        ∀ q ∈ {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧
          1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * TA},
          ‖τp q‖ ≤ 2 * ‖q.1 p‖ / ‖q.2 p‖ ∧ γ q.1 q.2 (τp q) p = 0 := by
    intro p
    have hdiff : ∀ q : Point × Point, ‖q.1‖ < R → ‖q.2‖ < 5 → ∀ t : ℂ, ‖t‖ < TA →
        DifferentiableAt ℂ (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (q, t) := by
      intro q hq1 hq2 t ht
      have hm : ((q.1, q.2, t) : Point × Point × ℂ) ∈ flowDom RA 5 TA :=
        ⟨lt_of_lt_of_le hq1 hRA', hq2, ht⟩
      have hin : DifferentiableAt ℂ
          (fun qt : (Point × Point) × ℂ => ((qt.1.1, qt.1.2, qt.2) : Point × Point × ℂ))
          (q, t) := by fun_prop
      exact differentiableAt_pi.mp ((hanal _ hm).differentiableAt.comp (q, t) hin) p
    have hder : ∀ q : Point × Point, ‖q.1‖ < R → ‖q.2‖ < 5 → 1 / 50 < ‖q.2 p‖ →
        ∀ t : ℂ, ‖t‖ < TA →
        ‖deriv (fun s => (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (q, s)) t -
          q.2 p‖ ≤ ‖q.2 p‖ / 2 := by
      intro q hq1 hq2 hq3 t ht
      have h1 := hasDerivAt_pi.mp (hflowd q.1 q.2 t (lt_of_lt_of_le hq1 hRA') hq2 ht) p
      show ‖deriv (fun s => γ q.1 q.2 s p) t - q.2 p‖ ≤ ‖q.2 p‖ / 2
      rw [h1.deriv]
      have h2' := (hbd q.1 q.2 t (lt_of_lt_of_le hq1 hRA') hq2 ht).2
      have h3 : ‖deriv (γ q.1 q.2) t p - q.2 p‖ ≤ 1 / 100 :=
        (norm_le_pi_norm (deriv (γ q.1 q.2) t - q.2) p).trans h2'
      linarith
    have hopen1 : IsOpen {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧ 1 / 50 < ‖q.2 p‖} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
          (isOpen_lt continuous_const
            (continuous_norm.comp ((continuous_apply p).comp continuous_snd))))
    have hopen2 : IsOpen {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧
        1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * TA} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
          ((isOpen_lt continuous_const
            (continuous_norm.comp ((continuous_apply p).comp continuous_snd))).inter
            (isOpen_lt (continuous_const.mul
              (continuous_norm.comp ((continuous_apply p).comp continuous_fst)))
              ((continuous_norm.comp ((continuous_apply p).comp continuous_snd)).mul
                continuous_const))))
    obtain ⟨hinj, -⟩ := hC (Point × Point)
      {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧ 1 / 50 < ‖q.2 p‖}
      (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (fun q => q.2 p) TA (1 / 50)
      hopen1 (by norm_num) (fun q hq t ht => hdiff q hq.1 hq.2.1 t ht)
      (fun q hq => hq.2.2.le) (fun q hq t ht => hder q hq.1 hq.2.1 hq.2.2 t ht)
    obtain ⟨-, hex⟩ := hC (Point × Point)
      {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧ 1 / 50 < ‖q.2 p‖ ∧
        2 * ‖q.1 p‖ < ‖q.2 p‖ * TA}
      (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (fun q => q.2 p) TA (1 / 50)
      hopen2 (by norm_num) (fun q hq t ht => hdiff q hq.1 hq.2.1 t ht)
      (fun q hq => hq.2.2.1.le) (fun q hq t ht => hder q hq.1 hq.2.1 hq.2.2.1 t ht)
    obtain ⟨τp, hτd, hτp⟩ := hex fun q hq => by
      have h0 : γ q.1 q.2 0 = q.1 :=
        (hgeo.2 q.1 q.2 (lt_of_lt_of_le hq.1 hRA') hq.2.1).1
      show 2 * ‖γ q.1 q.2 0 p‖ < ‖q.2 p‖ * TA
      rw [h0]
      exact hq.2.2.2
    refine ⟨τp, fun q hq t t' ht ht' he => hinj q hq t t' ht ht' he, hτd, fun q hq => ?_⟩
    obtain ⟨hb, hz⟩ := hτp q hq
    have h0 : γ q.1 q.2 0 = q.1 :=
      (hgeo.2 q.1 q.2 (lt_of_lt_of_le hq.1 hRA') hq.2.1).1
    refine ⟨?_, hz⟩
    have hb' : ‖τp q‖ ≤ 2 * ‖γ q.1 q.2 0 p‖ / ‖q.2 p‖ := hb
    rwa [h0] at hb'
  choose τ' hτ' using hgen
  have hinj := fun p => (hτ' p).1
  have hτd := fun p => (hτ' p).2.1
  have hτp := fun p => (hτ' p).2.2
  have hγH : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < 5 → ‖t‖ < TA →
      γ x k 0 = x ∧ ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
      metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (g x) k k := by
    intro x k t hx hk ht
    have hx' := lt_of_lt_of_le hx hRA'
    exact ⟨(hgeo.2 x k hx' hk).1, (hbd x k t hx' hk ht).2, hcons x k t hx' hk ht⟩
  have hτH : ∀ p : Index,
      DifferentiableOn ℂ (fun q : Point × Point => τ' p (q.1, q.2))
        {q | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧ 1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * TA} ∧
      ∀ x k : Point, ‖x‖ < R → ‖k‖ < 5 → 1 / 50 < ‖k p‖ → 2 * ‖x p‖ < ‖k p‖ * TA →
        ‖τ' p (x, k)‖ ≤ 2 * ‖x p‖ / ‖k p‖ ∧ γ x k (τ' p (x, k)) p = 0 :=
    fun p => ⟨hτd p, fun x k hx hk hk' hxk => hτp p (x, k) ⟨hx, hk, hk', hxk⟩⟩
  have hanalR : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (flowDom R 5 TA) :=
    hanal.mono fun q hq => ⟨lt_of_lt_of_le hq.1 hRA', hq.2.1, hq.2.2⟩
  have hFcR : ∀ y : Point, ‖y‖ < R → ∀ a b : Index,
      ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
      ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 :=
    fun y hy => hFc y (lt_of_lt_of_le hy hRE')
  obtain ⟨hw, hs, hτc, hdiff, hhit⟩ := hH g F γ R 5 TA (fun p x k => τ' p (x, k)) hRpos hRT
    (by norm_num) (hframemono R hRE') hanalR hFcR hγH hτH
  refine ⟨F, γ, ρ₀, R, 5, TA, hRpos, hRT, hRρ, by norm_num, h2, ?_, hanalR, hFcR,
    fun x k t hx hk ht => (hγH x k t hx hk ht).2, ⟨fun p x k => τ' p (x, k), fun p => ⟨hτd p,
      fun x k hx hk hk' => ⟨fun t t' ht ht' he => hinj p (x, k) ⟨hx, hk, hk'⟩ t t' ht ht' he,
        fun hxk => hτp p (x, k) ⟨hx, hk, hk', hxk⟩⟩⟩⟩, hw, hs, hτc, hdiff, hhit⟩
  intro r Tm hr hrR hTm
  exact ⟨hframemono r (hrR.trans hRE'), hflowmono r Tm (hrR.trans hRA') hTm,
    fun d y z hy hz1 hz2 => h4 d y z (lt_of_lt_of_le hy (hrR.trans hRE')) hz1 hz2,
    fun x k t hx hk ht => hρ5 x k t (lt_of_lt_of_le hx (hrR.trans hRA')) hk
      (lt_of_lt_of_le ht hTm)⟩

end ProjectiveTwistorEinsteinGerms.Cards
