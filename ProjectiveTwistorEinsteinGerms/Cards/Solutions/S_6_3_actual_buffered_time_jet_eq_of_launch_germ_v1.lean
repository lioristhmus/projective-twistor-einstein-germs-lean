module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_buffered_time_jet_eq_of_launch_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology

def S_6_3_actual_buffered_time_jet_eq_of_launch_germ_v1.timeTaylorCoeff (F : ℂ × ℂ → ℂ) (m : ℕ) (ε : ℂ) :=
  ampTaylorCoeff (fun t => F (ε, t)) m

theorem S_6_3_actual_buffered_time_jet_eq_of_launch_germ_v1.ampTaylorCoeff_tsum
    (holoderiv : T_holo_series_fderiv)
    (f : ℕ → ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (analytic : ∀ m, AnalyticOnNhd ℂ (f m) U)
    (bounds : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U ∧
      ∃ b : ℕ → ℝ, Summable b ∧ ∀ m y, y ∈ Metric.ball x r → ‖f m y‖ ≤ b m)
    (n : ℕ) :
    ampTaylorCoeff (fun ε => ∑' m, f m ε) n = ∑' m, ampTaylorCoeff (f m) n := by
  let F := fun ε => ∑' m, f m ε
  let d := fun k m => iteratedDeriv k (f m)
  have formal (k : ℕ) (m : ℕ) : AnalyticOnNhd ℂ (d k m) U := by
    induction k with
    | zero => simpa only [d, iteratedDeriv_zero] using analytic m
    | succ k ih =>
      change AnalyticOnNhd ℂ (iteratedDeriv (k + 1) (f m)) U
      rw [iteratedDeriv_succ]
      exact fun x hx => (ih x hx).deriv
  have step (k : ℕ) :
      Set.EqOn (iteratedDeriv k F) (fun x => ∑' m, d k m x) U ∧
      ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U ∧
        ∃ b : ℕ → ℝ, Summable b ∧ ∀ m y, y ∈ Metric.ball x r → ‖d k m y‖ ≤ b m := by
    induction k with
    | zero => exact ⟨by intro x hx; rfl, by simpa only [d, iteratedDeriv_zero] using bounds⟩
    | succ k ih =>
      have facts := holoderiv ℂ ℕ U (d k) hU
        (fun m => (formal k m).differentiableOn) ih.2
      refine ⟨?_, ?_⟩
      · intro x hx
        have eq := (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) ih.1).deriv_eq
        rw [iteratedDeriv_succ]
        refine eq.trans ?_
        have dx := facts.1 x hx (1 : ℂ)
        change deriv (fun y => ∑' m, d k m y) x = ∑' m, deriv (d k m) x at dx
        simpa only [d, iteratedDeriv_succ] using dx
      · intro x hx
        obtain ⟨r, hr, incl, b, sb, lim⟩ := facts.2 (1 : ℂ) x hx
        refine ⟨r, hr, incl, b, sb, fun m y hy => ?_⟩
        have hy' := lim m y hy
        change ‖deriv (d k m) y‖ ≤ b m at hy'
        simpa only [d, iteratedDeriv_succ] using hy'
  have eq := (step n).1 h0
  change iteratedDeriv n (fun ε => ∑' m, f m ε) 0 = ∑' m, iteratedDeriv n (f m) 0 at eq
  simp only [ampTaylorCoeff, smul_eq_mul, eq]
  exact (tsum_mul_left).symm

theorem S_6_3_actual_buffered_time_jet_eq_of_launch_germ_v1.timeTaylorCoeff_analytic
    (hc : T_6_amp_coeff_spatial_deriv) (F : ℂ × ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (joint : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r))
    (m : ℕ) : AnalyticOnNhd ℂ (timeTaylorCoeff F m) (Metric.ball (0 : ℂ) r) := by
  let swap := fun z : ℂ × ℂ => F (z.2, z.1)
  have hj : AnalyticOnNhd ℂ swap (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) := by
    rintro ⟨t, ε⟩ ⟨ht, hε⟩
    exact (joint (ε, t) ⟨hε, ht⟩).comp (f := fun z : ℂ × ℂ => (z.2, z.1))
      (analyticAt_snd.prod analyticAt_fst)
  exact (hc ℂ _ r swap Metric.isOpen_ball hr hj).1 m

theorem S_6_3_actual_buffered_time_jet_eq_of_launch_germ_v1.ampTaylorCoeff_times_constant (f : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    ampTaylorCoeff (fun ε => c * f ε) n = c * ampTaylorCoeff f n := by
  simp only [ampTaylorCoeff, smul_eq_mul, iteratedDeriv_const_mul_field]
  ring

theorem S_6_3_actual_buffered_time_jet_eq_of_launch_germ_v1.actualBufferedTime_ampCoeff
    (hc : T_6_amp_coeff_spatial_deriv) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (holoderiv : T_holo_series_fderiv)
    (F : ℂ × ℂ → ℂ) {T M : ℝ} (joint : AnalyticAt ℂ F (0, 0))
    (slices : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableOn ℂ (fun t => F (ε, t)) (Metric.ball (0 : ℂ) T) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) T, ‖F (ε, t)‖ ≤ M)
    (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) T) (n : ℕ) :
    ampTaylorCoeff (fun ε => F (ε, t)) n =
      ∑' m, t ^ m * ampTaylorCoeff (timeTaylorCoeff F m) n := by
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.mp joint.eventually_analyticAt
  obtain ⟨q, hq, allTime⟩ := Metric.eventually_nhds_iff.mp slices
  let a := min r q
  have ha : 0 < a := lt_min hr hq
  let U := Metric.ball (0 : ℂ) a
  have rect : AnalyticOnNhd ℂ F (U ×ˢ U) := by
    rintro ⟨ε, t⟩ ⟨hε, ht⟩
    apply near
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hε).trans_le (min_le_left _ _),
      (Metric.mem_ball.mp ht).trans_le (min_le_left _ _)⟩
  have timePoly (m : ℕ) := timeTaylorCoeff_analytic hc F ha rect m
  have hA (ε : ℂ) (he : ε ∈ U) :=
    allTime ((Metric.mem_ball.mp he).trans_le (min_le_right _ _))
  obtain ⟨R, htR, hRT⟩ := exists_between (mem_ball_zero_iff.mp ht)
  have hR : 0 < R := (norm_nonneg t).trans_lt htR
  have bounds (ε : ℂ) (he : ε ∈ U) (m : ℕ) :
      ‖timeTaylorCoeff F m ε‖ ≤ M / R ^ m := by
    have hdisc := (hA ε he).1
    have hclose : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) T :=
      Metric.closedBall_subset_ball hRT
    exact coeff ℂ (fun t => F (ε, t)) R M hR (hdisc.mono (Metric.ball_subset_ball hRT.le))
      (hdisc.continuousOn.mono hclose)
      (fun z hz => (hA ε he).2 z (mem_ball_zero_iff.mpr (by rw [hz]; exact hRT))) m
  let w := ‖t‖ / R
  have hw0 : 0 ≤ w := div_nonneg (norm_nonneg _) hR.le
  have hw1 : w < 1 := (div_lt_one hR).mpr htR
  let term := fun m : ℕ => fun ε : ℂ => t ^ m * timeTaylorCoeff F m ε
  have summableBound : Summable (fun m : ℕ => M * w ^ m) :=
    (summable_geometric_of_lt_one hw0 hw1).mul_left M
  have termBound (m : ℕ) (ε : ℂ) (he : ε ∈ U) : ‖term m ε‖ ≤ M * w ^ m := by
    change ‖t ^ m * timeTaylorCoeff F m ε‖ ≤ _
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖t‖ ^ m * (M / R ^ m) :=
        mul_le_mul_of_nonneg_left (bounds ε he m) (pow_nonneg (norm_nonneg _) _)
      _ = _ := by change _ = M * (‖t‖ / R) ^ m; rw [div_pow ‖t‖ R]; ring
  have sums : (fun ε => F (ε, t)) =ᶠ[𝓝 (0 : ℂ)] fun ε => ∑' m, term m ε := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) ha] with ε he
    have e := (series ℂ (fun s => F (ε, s)) T t (hA ε he).1 (mem_ball_zero_iff.mp ht)).tsum_eq
    simpa only [term, timeTaylorCoeff, smul_eq_mul] using e.symm
  have terms (m : ℕ) : AnalyticOnNhd ℂ (term m) U :=
    fun ε he => analyticAt_const.fun_mul (timePoly m ε he)
  have loc : ∀ x ∈ U, ∃ s : ℝ, 0 < s ∧ Metric.ball x s ⊆ U ∧
      ∃ b : ℕ → ℝ, Summable b ∧ ∀ m y, y ∈ Metric.ball x s → ‖term m y‖ ≤ b m := by
    intro x hx
    obtain ⟨s, hs, incl⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx)
    exact ⟨s, hs, incl, _, summableBound, fun m y hy => termBound m y (incl hy)⟩
  calc
    _ = ampTaylorCoeff (fun ε => ∑' m, term m ε) n := by
      unfold ampTaylorCoeff
      rw [sums.iteratedDeriv_eq n]
    _ = ∑' m, ampTaylorCoeff (term m) n :=
      ampTaylorCoeff_tsum holoderiv term Metric.isOpen_ball (Metric.mem_ball_self ha) terms loc n
    _ = _ := tsum_congr fun m => ampTaylorCoeff_times_constant _ _ _

theorem S_6_3_actual_buffered_time_jet_eq_of_launch_germ_v1.mixed_time_amplitude_coefficient
    (hc : T_6_amp_coeff_spatial_deriv) (F : ℂ × ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (joint : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r))
    (n m : ℕ) :
    ampTaylorCoeff (timeTaylorCoeff F m) n =
      ampTaylorCoeff (fun t => ampTaylorCoeff (fun ε => F (ε, t)) n) m := by
  have mixed := (hc ℂ _ r F Metric.isOpen_ball hr joint).2 n m 0 (Metric.mem_ball_self hr) (fun _ => 1)
  change iteratedDeriv m (fun t => ampTaylorCoeff (fun ε => F (ε, t)) n) 0 =
    ampTaylorCoeff (fun ε => iteratedDeriv m (fun t => F (ε, t)) 0) n at mixed
  change ampTaylorCoeff (fun ε => ((m.factorial : ℂ))⁻¹ *
    iteratedDeriv m (fun t => F (ε, t)) 0) n = _
  rw [ampTaylorCoeff_times_constant, ← mixed]
  rfl

theorem S_6_3_actual_buffered_time_jet_eq_of_launch_germ_v1.main (hc : T_6_amp_coeff_spatial_deriv) (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum) (holoderiv : T_holo_series_fderiv) (read : T_6_jet_coeff_trunc_formula) (extensionality : T_5_jet_coeff_basic)
    (N : ℕ) (F G : ℂ × ℂ → ℂ) {T M₁ M₂ : ℝ}
    (jointF : AnalyticAt ℂ F (0, 0)) (jointG : AnalyticAt ℂ G (0, 0))
    (slicesF : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableOn ℂ (fun t => F (ε, t)) (Metric.ball (0 : ℂ) T) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) T, ‖F (ε, t)‖ ≤ M₁)
    (slicesG : ∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableOn ℂ (fun t => G (ε, t)) (Metric.ball (0 : ℂ) T) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) T, ‖G (ε, t)‖ ≤ M₂)
    (launch : (fun t => jetTrunc N (fun ε => F (ε, t))) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => jetTrunc N (fun ε => G (ε, t)))) :
    Set.EqOn (fun t => jetTrunc N (fun ε => F (ε, t)))
      (fun t => jetTrunc N (fun ε => G (ε, t))) (Metric.ball (0 : ℂ) T) := by
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.mp
    (jointF.eventually_analyticAt.and jointG.eventually_analyticAt)
  have product (z : ℂ × ℂ) (h : z ∈ Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) :
      AnalyticAt ℂ F z ∧ AnalyticAt ℂ G z :=
    near (by rw [Prod.dist_eq]; exact max_lt h.1 h.2)
  intro t ht
  apply (extensionality N).2.2.2.2.2
  intro n hn
  rw [read, read, ite_eq_left hn, ite_eq_left hn,
    actualBufferedTime_ampCoeff hc coeff series holoderiv F jointF slicesF t ht n,
    actualBufferedTime_ampCoeff hc coeff series holoderiv G jointG slicesG t ht n]
  have same : (fun t => ampTaylorCoeff (fun ε => F (ε, t)) n) =ᶠ[𝓝 (0 : ℂ)]
      fun t => ampTaylorCoeff (fun ε => G (ε, t)) n := by
    filter_upwards [launch] with t ht'
    have e := congrArg (fun j => jetCoeff N j n) ht'
    rwa [read, read, ite_eq_left hn, ite_eq_left hn] at e
  apply tsum_congr
  intro m
  rw [mixed_time_amplitude_coefficient hc F hr (fun z hz => (product z hz).1),
    mixed_time_amplitude_coefficient hc G hr (fun z hz => (product z hz).2)]
  congr 1
  exact congrArg (fun z : ℂ => ((m.factorial : ℂ))⁻¹ • z) (same.iteratedDeriv_eq m)

theorem S_6_3_actual_buffered_time_jet_eq_of_launch_germ_v1 (h1 : T_6_amp_coeff_spatial_deriv) (h2 : T_6_3_taylor_coeff_bound) (h3 : T_6_3_taylor_hasSum) (h4 : T_holo_series_fderiv) (h5 : T_6_jet_coeff_trunc_formula) (h6 : T_5_jet_coeff_basic) : T_6_3_actual_buffered_time_jet_eq_of_launch_germ :=
  @S_6_3_actual_buffered_time_jet_eq_of_launch_germ_v1.main h1 h2 h3 h4 h5 h6

end ProjectiveTwistorEinsteinGerms.Cards
