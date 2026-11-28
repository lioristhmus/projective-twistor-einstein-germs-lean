module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_ode_field_uniform_remainder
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

theorem S_6_3_analytic_ode_field_uniform_remainder_v1.main (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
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

theorem S_6_3_analytic_ode_field_uniform_remainder_v1 (h1 : T_6_3_taylor_coeff_bound) (h2 : T_6_3_taylor_hasSum) (h3 : T_6_3_geometric_tail) : T_6_3_analytic_ode_field_uniform_remainder :=
  @S_6_3_analytic_ode_field_uniform_remainder_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
