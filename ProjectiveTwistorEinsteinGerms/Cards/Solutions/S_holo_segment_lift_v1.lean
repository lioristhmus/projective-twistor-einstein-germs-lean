module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_segment_lift
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open AnalyticRadialLift Set Filter
open scoped Topology ENNReal

/-- The ramp `max 0 (min 1 u)`. -/
def S_holo_segment_lift_v1.ramp (u : ℝ) : ℝ := max 0 (min 1 u)

theorem S_holo_segment_lift_v1.ramp_continuous : Continuous S_holo_segment_lift_v1.ramp := by
  unfold S_holo_segment_lift_v1.ramp
  exact continuous_const.max (continuous_const.min continuous_id)

theorem S_holo_segment_lift_v1.ramp_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    S_holo_segment_lift_v1.ramp u = 0 := by
  unfold S_holo_segment_lift_v1.ramp
  rw [min_eq_right (hu.trans zero_le_one)]
  exact max_eq_left hu

theorem S_holo_segment_lift_v1.ramp_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    S_holo_segment_lift_v1.ramp u = 1 := by
  unfold S_holo_segment_lift_v1.ramp
  rw [min_eq_left hu]
  exact max_eq_right zero_le_one

/-- The hat weights `φ_k(s) = ramp (N s - k + 1) - ramp (N s - k)`. -/
def S_holo_segment_lift_v1.weight (N : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  S_holo_segment_lift_v1.ramp (N * s - k + 1) - S_holo_segment_lift_v1.ramp (N * s - k)

theorem S_holo_segment_lift_v1.weight_continuous (N : ℝ) (k : ℕ) :
    Continuous (fun s : ℝ => S_holo_segment_lift_v1.weight N k s) := by
  unfold S_holo_segment_lift_v1.weight
  exact (S_holo_segment_lift_v1.ramp_continuous.comp
      (((continuous_const.mul continuous_id).sub continuous_const).add continuous_const)).sub
    (S_holo_segment_lift_v1.ramp_continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const))

theorem S_holo_segment_lift_v1.weight_sum (N : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ k ∈ Finset.range (N + 1), S_holo_segment_lift_v1.weight (N : ℝ) k s = 1 := by
  have hstep : ∀ k : ℕ, S_holo_segment_lift_v1.weight (N : ℝ) k s =
      S_holo_segment_lift_v1.ramp ((N : ℝ) * s - (k : ℝ) + 1) -
        S_holo_segment_lift_v1.ramp ((N : ℝ) * s - ((k + 1 : ℕ) : ℝ) + 1) := by
    intro k
    unfold S_holo_segment_lift_v1.weight
    rw [show (N : ℝ) * s - ((k + 1 : ℕ) : ℝ) + 1 = (N : ℝ) * s - (k : ℝ) by push_cast; ring]
  rw [Finset.sum_congr rfl (fun k _ => hstep k), Finset.sum_range_sub']
  have hNs : 0 ≤ (N : ℝ) * s := mul_nonneg (Nat.cast_nonneg N) hs0
  have hNs1 : (N : ℝ) * s ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg N) hs1
  have h1 : 1 ≤ (N : ℝ) * s - ((0 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_zero]
    linarith
  have h2 : (N : ℝ) * s - ((N + 1 : ℕ) : ℝ) + 1 ≤ 0 := by
    push_cast
    linarith
  rw [S_holo_segment_lift_v1.ramp_of_one_le h1, S_holo_segment_lift_v1.ramp_of_nonpos h2, sub_zero]

theorem S_holo_segment_lift_v1.weight_support (N s : ℝ) (k : ℕ)
    (h : S_holo_segment_lift_v1.weight N k s ≠ 0) : -1 < N * s - k ∧ N * s - k < 1 := by
  unfold S_holo_segment_lift_v1.weight at h
  constructor
  · by_contra hc
    rw [not_lt] at hc
    apply h
    rw [S_holo_segment_lift_v1.ramp_of_nonpos (show N * s - k + 1 ≤ 0 by linarith),
      S_holo_segment_lift_v1.ramp_of_nonpos (show N * s - k ≤ 0 by linarith), sub_zero]
  · by_contra hc
    rw [not_lt] at hc
    apply h
    rw [S_holo_segment_lift_v1.ramp_of_one_le (show 1 ≤ N * s - k + 1 by linarith),
      S_holo_segment_lift_v1.ramp_of_one_le (show 1 ≤ N * s - k by linarith), sub_self]

/-- On the support of the `k`-th weight, the affine reparametrization of the `k`-th piece
returns the original time. -/
theorem S_holo_segment_lift_v1.center_eq (N k : ℕ) (s : ℝ) (hN : (0 : ℝ) < N) (hs : 0 ≤ s)
    (h : S_holo_segment_lift_v1.weight (N : ℝ) k s ≠ 0) :
    ((k - 1 : ℕ) : ℝ) / N + ((projIcc (0 : ℝ) 1 zero_le_one
      ((s - ((k - 1 : ℕ) : ℝ) / N) * N / 2) : ℝ)) * (2 / N) = s := by
  obtain ⟨h1, h2⟩ := S_holo_segment_lift_v1.weight_support (N : ℝ) s k h
  have hN0 : (N : ℝ) ≠ 0 := hN.ne'
  have he : (s - ((k - 1 : ℕ) : ℝ) / N) * N / 2 = ((N : ℝ) * s - ((k - 1 : ℕ) : ℝ)) / 2 := by
    rw [sub_mul, div_mul_cancel₀ _ hN0, mul_comm s (N : ℝ)]
  have hNs : 0 ≤ (N : ℝ) * s := mul_nonneg hN.le hs
  have hmem : ((s - ((k - 1 : ℕ) : ℝ) / N) * N / 2) ∈ Icc (0 : ℝ) 1 := by
    rw [he]
    cases k with
    | zero =>
      rw [Nat.zero_sub, Nat.cast_zero, sub_zero]
      rw [Nat.cast_zero, sub_zero] at h2
      exact ⟨by linarith, by linarith⟩
    | succ j =>
      rw [Nat.add_sub_cancel]
      push_cast at h1 h2
      exact ⟨by linarith, by linarith⟩
  rw [projIcc_of_mem zero_le_one hmem]
  show ((k - 1 : ℕ) : ℝ) / N + ((s - ((k - 1 : ℕ) : ℝ) / N) * N / 2) * (2 / N) = s
  have hcalc : (s - ((k - 1 : ℕ) : ℝ) / N) * N / 2 * (2 / N) =
      (s - ((k - 1 : ℕ) : ℝ) / N) * ((N : ℝ) * (N : ℝ)⁻¹) * ((2 : ℝ) * (2 : ℝ)⁻¹) := by
    ring
  rw [hcalc, mul_inv_cancel₀ hN0, mul_inv_cancel₀ two_ne_zero]
  ring

/-- Multiplication by a continuous weight after a continuous reparametrization. -/
def S_holo_segment_lift_v1.weightLin {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : C(Icc (0 : ℝ) 1, ℝ)) (τ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)) :
    C(Icc (0 : ℝ) 1, X) →ₗ[ℂ] C(Icc (0 : ℝ) 1, X) where
  toFun g := ⟨fun s => ((φ s : ℝ) : ℂ) • g (τ s),
    (Complex.continuous_ofReal.comp φ.continuous).smul (g.continuous.comp τ.continuous)⟩
  map_add' g h := by
    ext s
    show ((φ s : ℝ) : ℂ) • (g + h) (τ s) =
      ((φ s : ℝ) : ℂ) • g (τ s) + ((φ s : ℝ) : ℂ) • h (τ s)
    rw [ContinuousMap.add_apply, smul_add]
  map_smul' c g := by
    ext s
    show ((φ s : ℝ) : ℂ) • (c • g) (τ s) = c • (((φ s : ℝ) : ℂ) • g (τ s))
    rw [ContinuousMap.smul_apply, smul_comm]

def S_holo_segment_lift_v1.weightMap {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : C(Icc (0 : ℝ) 1, ℝ)) (τ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)) :
    C(Icc (0 : ℝ) 1, X) →L[ℂ] C(Icc (0 : ℝ) 1, X) :=
  (S_holo_segment_lift_v1.weightLin φ τ).mkContinuous ‖φ‖ (by
    intro g
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg g))).mpr ?_
    intro s
    show ‖((φ s : ℝ) : ℂ) • g (τ s)‖ ≤ ‖φ‖ * ‖g‖
    rw [norm_smul, Complex.norm_real]
    exact mul_le_mul (φ.norm_coe_le_norm s) (g.norm_coe_le_norm (τ s)) (norm_nonneg _)
      (norm_nonneg _))

/-- A uniform power-series radius along the compact segment `{p₀} × [0, 1]`. -/
theorem S_holo_segment_lift_v1.uniform_radius {E X : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (f : E × ℂ → X) (p₀ : E)
    (hf : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → AnalyticAt ℂ f (p₀, (s : ℂ))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 →
      ∃ P : FormalMultilinearSeries ℂ (E × ℂ) X,
        HasFPowerSeriesOnBall f P (p₀, (x : ℂ)) (ENNReal.ofReal δ) := by
  have hloc : ∀ c : Icc (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∃ P : FormalMultilinearSeries ℂ (E × ℂ) X,
        HasFPowerSeriesOnBall f P (p₀, ((c : ℝ) : ℂ)) (ENNReal.ofReal (2 * ε)) := by
    intro c
    obtain ⟨P, r, hP⟩ := hf c c.2
    obtain ⟨t, -, htpos, htr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hP.r_pos
    have ht : 0 < t := ENNReal.ofReal_pos.mp htpos
    have h2 : 2 * (t / 2) = t := by ring
    refine ⟨t / 2, half_pos ht, P, ?_⟩
    rw [h2]
    exact hP.mono htpos htr.le
  choose ε hε P hP using hloc
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ c : Icc (0 : ℝ) 1, Metric.ball (c : ℝ) (ε c) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hε _)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := hleb x hx
  have hxc : |x - (c : ℝ)| < ε c := by
    have h := hc (Metric.mem_ball_self hδ)
    rw [Metric.mem_ball, Real.dist_eq] at h
    exact h
  have hδε : δ / 2 < ε c := by
    have ha : x + δ / 2 ∈ Metric.ball (c : ℝ) (ε c) := hc (by
      rw [Metric.mem_ball, Real.dist_eq, show x + δ / 2 - x = δ / 2 by ring,
        abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have hb : x - δ / 2 ∈ Metric.ball (c : ℝ) (ε c) := hc (by
      rw [Metric.mem_ball, Real.dist_eq, show x - δ / 2 - x = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    rw [Metric.mem_ball, Real.dist_eq] at ha hb
    have ha' := (abs_lt.mp ha).2
    have hb' := (abs_lt.mp hb).1
    linarith
  have hyn : ‖(((0 : E), ((x - (c : ℝ) : ℝ) : ℂ)) : E × ℂ)‖ = |x - (c : ℝ)| := by
    show max ‖(0 : E)‖ ‖((x - (c : ℝ) : ℝ) : ℂ)‖ = |x - (c : ℝ)|
    rw [norm_zero, Complex.norm_real, Real.norm_eq_abs]
    exact max_eq_right (abs_nonneg _)
  have hnn : ((‖(((0 : E), ((x - (c : ℝ) : ℝ) : ℂ)) : E × ℂ)‖₊ : NNReal) : ℝ≥0∞) =
      ENNReal.ofReal |x - (c : ℝ)| := by
    rw [← hyn]
    exact (ofReal_norm _).symm
  have hlt : ((‖(((0 : E), ((x - (c : ℝ) : ℝ) : ℂ)) : E × ℂ)‖₊ : NNReal) : ℝ≥0∞) <
      ENNReal.ofReal (2 * ε c) := by
    rw [hnn]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hε c])).mpr (by linarith)
  have hch := (hP c).changeOrigin hlt
  have hcen : ((p₀, ((c : ℝ) : ℂ)) : E × ℂ) + ((0 : E), ((x - (c : ℝ) : ℝ) : ℂ)) =
      (p₀, (x : ℂ)) := by
    refine Prod.ext (show p₀ + 0 = p₀ from add_zero p₀) ?_
    show ((c : ℝ) : ℂ) + ((x - (c : ℝ) : ℝ) : ℂ) = (x : ℂ)
    push_cast
    ring
  rw [hcen] at hch
  refine ⟨_, hch.mono (ENNReal.ofReal_pos.mpr (half_pos hδ)) ?_⟩
  rw [hnn]
  apply ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_add (half_pos hδ).le (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- One piece: the lift of `σ ↦ f (p, c + σ w)` from the power series at `(p₀, c)`. -/
theorem S_holo_segment_lift_v1.piece {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (f : E × ℂ → X) (p₀ : E) (c w δ : ℝ) (P : FormalMultilinearSeries ℂ (E × ℂ) X)
    (hP : HasFPowerSeriesOnBall f P (p₀, (c : ℂ)) (ENNReal.ofReal δ)) (hw : |w| < δ) :
    ∃ L : E → C(Icc (0 : ℝ) 1, X), AnalyticAt ℂ L p₀ ∧
      ∀ᶠ p in 𝓝 p₀, ∀ s : Icc (0 : ℝ) 1, L p s = f (p, ((c + (s : ℝ) * w : ℝ) : ℂ)) := by
  have hg0 := hP.comp_sub (-(((0 : E), (c : ℂ)) : E × ℂ))
  have hcen : ((p₀, (c : ℂ)) : E × ℂ) + -(((0 : E), (c : ℂ)) : E × ℂ) = (p₀, 0) := by
    refine Prod.ext (show p₀ + -0 = p₀ by rw [neg_zero, add_zero]) ?_
    show (c : ℂ) + -(c : ℂ) = 0
    exact add_neg_cancel _
  rw [hcen] at hg0
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg w) hw
  have hrad : ENNReal.ofReal δ ≤ (liftSeries P).radius :=
    hg0.r_le.trans (radius_le_liftSeries P)
  have hmemE : ∀ z : E × ℂ, ‖z‖ < δ → z ∈ Metric.eball (0 : E × ℂ) (ENNReal.ofReal δ) := by
    intro z hz
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hz
  have hnorm : ∀ p : E, dist p p₀ < δ → ‖((p, (w : ℂ)) : E × ℂ) - (p₀, 0)‖ < δ := by
    intro p hp
    show max ‖p - p₀‖ ‖(w : ℂ) - 0‖ < δ
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm]
    exact max_lt hp hw
  refine ⟨fun p => (liftSeries P).sum (((p, (w : ℂ)) : E × ℂ) - (p₀, 0)), ?_, ?_⟩
  · have hpos : 0 < (liftSeries P).radius :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) hrad
    have hmem : (((p₀, (w : ℂ)) : E × ℂ) - (p₀, 0)) ∈
        Metric.eball (0 : E × ℂ) (liftSeries P).radius :=
      Metric.eball_subset_eball hrad (hmemE _ (hnorm p₀ (by rw [dist_self]; exact hδ)))
    have hsum := ((liftSeries P).hasFPowerSeriesOnBall hpos).analyticAt_of_mem hmem
    have hin : AnalyticAt ℂ (fun p : E => ((p, (w : ℂ)) : E × ℂ) - (p₀, 0)) p₀ :=
      (analyticAt_id.prod analyticAt_const).sub analyticAt_const
    exact AnalyticAt.comp (f := fun p : E => ((p, (w : ℂ)) : E × ℂ) - (p₀, 0)) hsum hin
  · filter_upwards [Metric.ball_mem_nhds p₀ hδ] with p hp
    intro s
    have hy := hmemE _ (hnorm p (Metric.mem_ball.mp hp))
    show (liftSeries P).sum (((p, (w : ℂ)) : E × ℂ) - (p₀, 0)) s =
      f (p, ((c + (s : ℝ) * w : ℝ) : ℂ))
    rw [liftedSum_apply _ P p₀ hg0 _ hy s]
    show f ((p, ((s : ℝ) : ℂ) * (w : ℂ)) - -(((0 : E), (c : ℂ)) : E × ℂ)) =
      f (p, ((c + (s : ℝ) * w : ℝ) : ℂ))
    congr 1
    rw [sub_neg_eq_add]
    refine Prod.ext (show p + 0 = p from add_zero p) ?_
    show ((s : ℝ) : ℂ) * (w : ℂ) + (c : ℂ) = ((c + (s : ℝ) * w : ℝ) : ℂ)
    push_cast
    ring

theorem S_holo_segment_lift_v1 : T_holo_segment_lift := by
  unfold T_holo_segment_lift
  intro E _ _ X _ _ _ f p₀ hf
  obtain ⟨δ, hδ, hser⟩ := S_holo_segment_lift_v1.uniform_radius f p₀ hf
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (div_pos two_pos hδ) hN
  have hw : |2 / (N : ℝ)| < δ := by
    rw [abs_of_pos (div_pos two_pos hNpos), div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have hcmem : ∀ k : ℕ, k ≤ N → ((k - 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, ?_⟩
    rw [div_le_one₀ hNpos]
    exact_mod_cast (Nat.sub_le k 1).trans hk
  have hpiece : ∀ k : ℕ, ∃ L : E → C(Icc (0 : ℝ) 1, X), AnalyticAt ℂ L p₀ ∧
      (k ≤ N → ∀ᶠ p in 𝓝 p₀, ∀ s : Icc (0 : ℝ) 1,
        L p s = f (p, ((((k - 1 : ℕ) : ℝ) / N + (s : ℝ) * (2 / N) : ℝ) : ℂ))) := by
    intro k
    by_cases hk : k ≤ N
    · obtain ⟨P, hP⟩ := hser _ (hcmem k hk)
      obtain ⟨L, hL, hv⟩ := S_holo_segment_lift_v1.piece f p₀ _ (2 / N) δ P hP hw
      exact ⟨L, hL, fun _ => hv⟩
    · exact ⟨fun _ => 0, analyticAt_const, fun h => absurd h hk⟩
  choose L hLa hLv using hpiece
  let φ : ℕ → C(Icc (0 : ℝ) 1, ℝ) := fun k =>
    ⟨fun s => S_holo_segment_lift_v1.weight (N : ℝ) k (s : ℝ),
      (S_holo_segment_lift_v1.weight_continuous (N : ℝ) k).comp continuous_subtype_val⟩
  let τ : ℕ → C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) := fun k =>
    ⟨fun s => projIcc (0 : ℝ) 1 zero_le_one (((s : ℝ) - ((k - 1 : ℕ) : ℝ) / N) * N / 2),
      continuous_projIcc.comp
        (((continuous_subtype_val.sub continuous_const).mul continuous_const).div_const 2)⟩
  refine ⟨fun p => ∑ k ∈ Finset.range (N + 1),
    S_holo_segment_lift_v1.weightMap (φ k) (τ k) (L k p), ?_, ?_⟩
  · exact Finset.analyticAt_fun_sum _ (fun k _ =>
      (ContinuousLinearMap.analyticAt (S_holo_segment_lift_v1.weightMap (X := X) (φ k) (τ k))
        (L k p₀)).comp (hLa k))
  · have hev : ∀ᶠ p in 𝓝 p₀, ∀ k ∈ Finset.range (N + 1), ∀ s : Icc (0 : ℝ) 1,
        L k p s = f (p, ((((k - 1 : ℕ) : ℝ) / N + (s : ℝ) * (2 / N) : ℝ) : ℂ)) :=
      (Filter.eventually_all_finset _).mpr
        (fun k hk => hLv k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    filter_upwards [hev] with p hp
    intro s
    show (∑ k ∈ Finset.range (N + 1),
      S_holo_segment_lift_v1.weightMap (φ k) (τ k) (L k p)) s = f (p, ((s : ℝ) : ℂ))
    rw [ContinuousMap.sum_apply]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        S_holo_segment_lift_v1.weightMap (φ k) (τ k) (L k p) s =
          ((S_holo_segment_lift_v1.weight (N : ℝ) k (s : ℝ) : ℝ) : ℂ) •
            f (p, ((s : ℝ) : ℂ)) := by
      intro k hk
      show ((S_holo_segment_lift_v1.weight (N : ℝ) k (s : ℝ) : ℝ) : ℂ) • L k p (τ k s) = _
      by_cases h0 : S_holo_segment_lift_v1.weight (N : ℝ) k (s : ℝ) = 0
      · simp only [h0, Complex.ofReal_zero, zero_smul]
      · rw [hp k hk (τ k s)]
        show ((S_holo_segment_lift_v1.weight (N : ℝ) k (s : ℝ) : ℝ) : ℂ) •
            f (p, ((((k - 1 : ℕ) : ℝ) / N + ((projIcc (0 : ℝ) 1 zero_le_one
              (((s : ℝ) - ((k - 1 : ℕ) : ℝ) / N) * N / 2) : ℝ)) * (2 / N) : ℝ) : ℂ)) = _
        rw [S_holo_segment_lift_v1.center_eq N k s hNpos s.2.1 h0]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Complex.ofReal_sum,
      S_holo_segment_lift_v1.weight_sum N s s.2.1 s.2.2, Complex.ofReal_one, one_smul]

end ProjectiveTwistorEinsteinGerms.Cards
