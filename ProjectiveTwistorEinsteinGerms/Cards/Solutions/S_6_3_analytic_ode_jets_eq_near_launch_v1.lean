module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_ode_jets_eq_near_launch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

theorem S_6_3_analytic_ode_jets_eq_near_launch_v1.analyticODEField_uniform_remainder
    (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum)
    (tail : T_6_3_geometric_tail)
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    (N : ℕ) (F : ℂ × S → S) (u₀ : S) (hol : AnalyticAt ℂ F (0, u₀))
    (zero : ∀ᶠ u in 𝓝 u₀, ∀ k ≤ N, ampTaylorCoeff (fun ε => F (ε, u)) k = 0) :
    ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧
      ∀ ε ∈ Metric.ball (0 : ℂ) r, ∀ u ∈ Metric.ball u₀ r,
        ‖F (ε, u)‖ ≤ C * ‖ε‖ ^ (N + 1) := by
  let M := ‖F (0, u₀)‖ + 1
  have Mnonneg : 0 ≤ M := add_nonneg (norm_nonneg _) zero_le_one
  have bd : ∀ᶠ p in 𝓝 ((0 : ℂ), u₀), ‖F p‖ < M :=
    hol.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
  have hz : ∀ᶠ p : ℂ × S in 𝓝 ((0 : ℂ), u₀),
      ∀ k ≤ N, ampTaylorCoeff (fun ε => F (ε, p.2)) k = 0 := by
    have hproj : Tendsto (fun p : ℂ × S => p.2) (𝓝 (0, u₀)) (𝓝 u₀) :=
      continuous_snd.continuousAt
    exact hproj.eventually zero
  obtain ⟨s, hs, ball⟩ := Metric.eventually_nhds_iff.mp
    (hol.eventually_analyticAt.and (bd.and hz))
  let R := s / 2
  have hR : 0 < R := half_pos hs
  have hRs : R < s := half_lt_self hs
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  refine ⟨r, 2 * M / R ^ (N + 1), hr,
    div_nonneg (mul_nonneg (by norm_num) Mnonneg) (pow_nonneg hR.le _), ?_⟩
  intro ε hε u hu
  have box (z : ℂ) (hz : ‖z‖ ≤ R) :
      AnalyticAt ℂ F (z, u) ∧ ‖F (z, u)‖ < M ∧
        ∀ k ≤ N, ampTaylorCoeff (fun d => F (d, u)) k = 0 := by
    apply ball
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right]
    exact ⟨hz.trans_lt hRs, (Metric.mem_ball.mp hu).trans (hrR.trans hRs)⟩
  let f := fun z : ℂ => F (z, u)
  have hd : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R) := by
    intro z hz
    have ha := (box z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).1
    have line : AnalyticAt ℂ (fun w : ℂ => (w, u)) z := analyticAt_id.prod analyticAt_const
    exact (ha.comp (f := fun w => (w, u)) line).differentiableAt.differentiableWithinAt
  have openDiff := hd.mono Metric.ball_subset_closedBall
  have sphere (z : ℂ) (hz : ‖z‖ = R) : ‖f z‖ ≤ M := (box z hz.le).2.1.le
  have small : ‖ε‖ < R / 2 := mem_ball_zero_iff.mp hε
  let q := ‖ε‖ / R
  have qnonneg : 0 ≤ q := div_nonneg (norm_nonneg _) hR.le
  have qhalf : q < 1 / 2 := (div_lt_iff₀ hR).mpr (by linarith)
  let a := fun k : ℕ => ε ^ k • ampTaylorCoeff f k
  have expansion : HasSum a (f ε) := series S f R ε openDiff (small.trans hrR)
  have terms (k : ℕ) : ‖a k‖ ≤ M * q ^ k := by
    change ‖ε ^ k • ampTaylorCoeff f k‖ ≤ _
    rw [norm_smul, norm_pow]
    calc
      _ ≤ ‖ε‖ ^ k * (M / R ^ k) := mul_le_mul_of_nonneg_left
        (coeff S f R M hR openDiff hd.continuousOn sphere k)
        (pow_nonneg (norm_nonneg _) _)
      _ = _ := by
        change ‖ε‖ ^ k * (M / R ^ k) = M * (‖ε‖ / R) ^ k
        rw [div_pow ‖ε‖ R]
        ring
  have zeroSum : ∑ k ∈ Finset.range (N + 1), a k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [a, f, (box 0 (by simpa using hR.le)).2.2 k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_zero]
  have result := tail S a (f ε) M q qnonneg (by linarith) expansion terms N
  rw [zeroSum, sub_zero] at result
  calc
    ‖F (ε, u)‖ ≤ M * q ^ (N + 1) / (1 - q) := result
    _ ≤ M * q ^ (N + 1) / (1 / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg Mnonneg (pow_nonneg qnonneg _)) (by norm_num) (by linarith)
    _ = _ := by
      change M * (‖ε‖ / R) ^ (N + 1) / (1 / 2) = _
      rw [div_pow ‖ε‖ R]
      ring

theorem S_6_3_analytic_ode_jets_eq_near_launch_v1.analyticODEJets_eq_near_launch_of_initialJets
    (ode : T_6_jet_ode_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    (N : ℕ) (V W : ℂ × S → S) (f g : ℂ × ℂ → S) (u₀ : S)
    (hV : AnalyticAt ℂ V (0, u₀)) (hW : AnalyticAt ℂ W (0, u₀))
    (hf : AnalyticAt ℂ f (0, 0)) (hg : AnalyticAt ℂ g (0, 0))
    (centers : f (0, 0) = u₀ ∧ g (0, 0) = u₀)
    (initial : ∀ k ≤ N, ampTaylorCoeff (fun ε => f (ε, 0) - g (ε, 0)) k = 0)
    (laws : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      HasDerivAt (fun t => f (p.1, t)) (V (p.1, f p)) p.2 ∧
      HasDerivAt (fun t => g (p.1, t)) (W (p.1, g p)) p.2)
    (fieldJet : ∀ᶠ u in 𝓝 u₀, ∀ k ≤ N,
      ampTaylorCoeff (fun ε => V (ε, u) - W (ε, u)) k = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ≤ N, ampTaylorCoeff (fun ε => f (ε, t) - g (ε, t)) k = 0 := by
  obtain ⟨r, C, hr, hC, remainder⟩ :=
    analyticODEField_uniform_remainder coeff series tail N (fun p => V p - W p) u₀
      (hV.sub hW) fieldJet
  let start := fun p : ℂ × S => (p.1, (0 : ℂ))
  have startA : AnalyticAt ℂ start (0, u₀) := analyticAt_fst.prod analyticAt_const
  have startDiff : AnalyticAt ℂ (fun p : ℂ × S => f (start p) - g (start p)) (0, u₀) :=
    AnalyticAt.comp_of_eq (hf.sub hg) startA rfl
  obtain ⟨a, C₀, ha, _, initialBound⟩ :=
    analyticODEField_uniform_remainder coeff series tail N _ u₀ startDiff
      (Filter.Eventually.of_forall fun _ => initial)
  obtain ⟨K, U, hU, lip⟩ := hW.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨l, hl, lU⟩ := Metric.mem_nhds_iff.mp hU
  let m := min r l
  have hm : 0 < m := lt_min hr hl
  let D := Metric.ball u₀ m
  have h0f := centers.1
  have h0g := centers.2
  have floc : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), f p ∈ D := by
    apply hf.continuousAt.tendsto.eventually
    rw [h0f]
    exact Metric.ball_mem_nhds u₀ hm
  have gloc : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), g p ∈ D := by
    apply hg.continuousAt.tendsto.eventually
    rw [h0g]
    exact Metric.ball_mem_nhds u₀ hm
  obtain ⟨δ, hδ, box⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and (floc.and (gloc.and laws))))
  let b := min m (min δ a)
  have hb : 0 < b := lt_min hm (lt_min hδ ha)
  have bm : b ≤ m := min_le_left _ _
  have bδ : b ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have ba : b ≤ a := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hb] with t ht
  let scale := fun s : ℝ => (s : ℂ) * t
  have scaled (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖scale s‖ < b := by
    change ‖(s : ℂ) * t‖ < b
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (mem_ball_zero_iff.mp ht)
  have launch (ε : ℂ) (hε : ε ∈ Metric.ball 0 b) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    box (y := (ε, scale s)) (by
      rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
      exact ⟨(mem_ball_zero_iff.mp hε).trans_le bδ, (scaled s hs).trans_le bδ⟩)
  let Vt : ℂ → ℝ → S → S := fun ε _ u => t • V (ε, u)
  let Wt : ℂ → ℝ → S → S := fun ε _ u => t • W (ε, u)
  let ft : ℂ → ℝ → S := fun ε s => f (ε, scale s)
  let gt : ℂ → ℝ → S := fun ε s => g (ε, scale s)
  have db (ε : ℂ) (hε : ε ∈ Metric.ball 0 b) (u : S) (hu : u ∈ D) :
      ‖V (ε, u) - W (ε, u)‖ ≤ C * ‖ε‖ ^ (N + 1) :=
    remainder ε (Metric.ball_subset_ball (bm.trans (min_le_left _ _)) hε)
      u (Metric.ball_subset_ball (min_le_left _ _) hu)
  have compare (ε : ℂ) (hε : ε ∈ Metric.ball 0 b) (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1)
      (u : S) (hu : u ∈ D) : ‖Vt ε s u - Wt ε s u‖ ≤ (‖t‖ * C) * ‖ε‖ ^ (N + 1) := by
    change ‖t • V (ε, u) - t • W (ε, u)‖ ≤ _
    rw [← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (db ε hε u hu) (norm_nonneg _)
  have lips (ε : ℂ) (hε : ε ∈ Metric.ball 0 b) (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) :
      LipschitzOnWith (‖t‖₊ * K) (Wt ε s) D := by
    have pU (u : S) (hu : u ∈ D) : (ε, u) ∈ U := by
      apply lU
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hε).trans_le (bm.trans (min_le_right _ _)),
        (Metric.mem_ball.mp hu).trans_le (min_le_right _ _)⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hs := lip.dist_le_mul (ε, u) (pU u hu) (ε, v) (pU v hv)
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg (x := u) (y := v))] at hs
    change dist (t • W (ε, u)) (t • W (ε, v)) ≤ _
    rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hs) (norm_nonneg _)
  have sol (ε : ℂ) (hε : ε ∈ Metric.ball 0 b) :
      ‖ft ε 0 - gt ε 0‖ ≤ C₀ * ‖ε‖ ^ (N + 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (ft ε) (Vt ε s (ft ε s)) (Icc 0 1) s ∧
        HasDerivWithinAt (gt ε) (Wt ε s (gt ε s)) (Icc 0 1) s ∧
        ft ε s ∈ D ∧ gt ε s ∈ D := by
    refine ⟨?_, fun s hs => ?_⟩
    · simpa only [ft, gt, scale, Complex.ofReal_zero, zero_mul, start] using
        initialBound ε (Metric.ball_subset_ball ba hε) u₀ (Metric.mem_ball_self ha)
    · obtain ⟨_, _, fD, gD, fL, gL⟩ := launch ε hε s hs
      let L : ℝ →L[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ t).restrictScalars ℝ).comp
        Complex.ofRealCLM
      have hL (y : ℝ) : L y = scale y := by
        simp only [L, scale, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          Complex.ofRealCLM_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      have fLc : HasFDerivAt (fun w => f (ε, w))
          ((ContinuousLinearMap.toSpanSingleton ℂ (V (ε, f (ε, scale s)))).restrictScalars ℝ)
          (L s) := by rw [hL]; exact fL.hasFDerivAt.restrictScalars ℝ
      have gLc : HasFDerivAt (fun w => g (ε, w))
          ((ContinuousLinearMap.toSpanSingleton ℂ (W (ε, g (ε, scale s)))).restrictScalars ℝ)
          (L s) := by rw [hL]; exact gL.hasFDerivAt.restrictScalars ℝ
      refine ⟨?_, ?_, fD, gD⟩
      · simpa only [Function.comp_def, ft, Vt, hL, scale, Complex.ofReal_one, one_mul,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply] using!
          (fLc.comp s L.hasFDerivAt).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)
      · simpa only [Function.comp_def, gt, Wt, hL, scale, Complex.ofReal_one, one_mul,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply] using!
          (gLc.comp s L.hasFDerivAt).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)
  have analytic (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      DifferentiableOn ℂ (fun ε => ft ε s) (Metric.ball 0 b) ∧
      DifferentiableOn ℂ (fun ε => gt ε s) (Metric.ball 0 b) := by
    have line (ε : ℂ) : AnalyticAt ℂ (fun z => (z, scale s)) ε :=
      analyticAt_id.prod analyticAt_const
    exact ⟨fun ε hε => ((launch ε hε s hs).1.comp
      (f := fun z => (z, scale s)) (line ε)).differentiableAt.differentiableWithinAt,
      fun ε hε => ((launch ε hε s hs).2.1.comp
        (f := fun z => (z, scale s)) (line ε)).differentiableAt.differentiableWithinAt⟩
  have result := (ode S N Vt Wt ft gt D b 1 (‖t‖ * C) C₀ (‖t‖₊ * K)
    hb compare lips sol analytic).2 1 ⟨zero_le_one, le_rfl⟩
  simpa only [ft, gt, scale, Complex.ofReal_one, one_mul] using result

theorem S_6_3_analytic_ode_jets_eq_near_launch_v1.main (ode : T_6_jet_ode_congruent) (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    (N : ℕ) (V W : ℂ × S → S) (f g : ℂ × ℂ → S) (u₀ : S)
    (hV : AnalyticAt ℂ V (0, u₀)) (hW : AnalyticAt ℂ W (0, u₀))
    (hf : AnalyticAt ℂ f (0, 0)) (hg : AnalyticAt ℂ g (0, 0))
    (initial : ∀ᶠ ε in 𝓝 (0 : ℂ), f (ε, 0) = u₀ ∧ g (ε, 0) = u₀)
    (laws : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      HasDerivAt (fun t => f (p.1, t)) (V (p.1, f p)) p.2 ∧
      HasDerivAt (fun t => g (p.1, t)) (W (p.1, g p)) p.2)
    (fieldJet : ∀ᶠ u in 𝓝 u₀, ∀ k ≤ N,
      ampTaylorCoeff (fun ε => V (ε, u) - W (ε, u)) k = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ≤ N, ampTaylorCoeff (fun ε => f (ε, t) - g (ε, t)) k = 0 := by
  apply analyticODEJets_eq_near_launch_of_initialJets ode coeff series tail N V W f g u₀
    hV hW hf hg initial.self_of_nhds _ laws fieldJet
  intro k hk
  have same : (fun ε => f (ε, 0) - g (ε, 0)) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
    filter_upwards [initial] with ε he
    rw [he.1, he.2, sub_self]
  unfold ampTaylorCoeff
  rw [same.iteratedDeriv_eq k, iteratedDeriv_fun_const_zero, smul_zero]

theorem S_6_3_analytic_ode_jets_eq_near_launch_v1 (h1 : T_6_jet_ode_congruent) (h2 : T_6_3_taylor_coeff_bound) (h3 : T_6_3_taylor_hasSum) (h4 : T_6_3_geometric_tail) : T_6_3_analytic_ode_jets_eq_near_launch :=
  @S_6_3_analytic_ode_jets_eq_near_launch_v1.main h1 h2 h3 h4

end ProjectiveTwistorEinsteinGerms.Cards
