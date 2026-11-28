module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_time_jet_eq_on_of_launch_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

theorem S_6_3_actual_time_jet_eq_on_of_launch_germ_v1.timeAmpCoeff_analyticAt (hc : T_6_amp_coeff_spatial_deriv)
    (f : ℂ × ℂ → ℂ) (m : ℕ) {t : ℂ} (hf : AnalyticAt ℂ f (0, t)) :
    AnalyticAt ℂ (fun s => ampTaylorCoeff (fun ε => f (ε, s)) m) t := by
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have product : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r ×ˢ Metric.ball t r) := by
    rintro ⟨ε, s⟩ ⟨hε, hs⟩
    exact ball (by rw [Prod.dist_eq]; exact max_lt hε hs)
  exact (hc ℂ _ r f Metric.isOpen_ball hr product).1 m t (Metric.mem_ball_self hr)

theorem S_6_3_actual_time_jet_eq_on_of_launch_germ_v1.main (hc : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula) (basic : T_5_jet_coeff_basic)
    (N : ℕ) {T : ℝ} (hT : 0 < T) (f g : ℂ × ℂ → ℂ)
    (hf : ∀ t ∈ Metric.ball (0 : ℂ) T, AnalyticAt ℂ f (0, t))
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) T, AnalyticAt ℂ g (0, t))
    (launch : (fun t => jetTrunc N (fun ε => f (ε, t))) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => jetTrunc N (fun ε => g (ε, t)))) :
    Set.EqOn (fun t => jetTrunc N (fun ε => f (ε, t)))
      (fun t => jetTrunc N (fun ε => g (ε, t))) (Metric.ball (0 : ℂ) T) := by
  intro t ht
  apply (basic N).2.2.2.2.2
  intro m hm
  rw [reads, reads, ite_eq_left hm, ite_eq_left hm]
  have source : AnalyticOnNhd ℂ (fun s => ampTaylorCoeff (fun ε => f (ε, s)) m)
      (Metric.ball (0 : ℂ) T) := fun s hs => timeAmpCoeff_analyticAt hc f m (hf s hs)
  have target : AnalyticOnNhd ℂ (fun s => ampTaylorCoeff (fun ε => g (ε, s)) m)
      (Metric.ball (0 : ℂ) T) := fun s hs => timeAmpCoeff_analyticAt hc g m (hg s hs)
  have same : (fun t => ampTaylorCoeff (fun ε => f (ε, t)) m) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => ampTaylorCoeff (fun ε => g (ε, t)) m) := by
    filter_upwards [launch] with t ht
    have h := congrArg (fun A => jetCoeff N A m) ht
    rwa [reads, reads, ite_eq_left hm, ite_eq_left hm] at h
  exact source.eqOn_of_preconnected_of_eventuallyEq target
    (convex_ball (0 : ℂ) T).isPreconnected (Metric.mem_ball_self hT) same ht

theorem S_6_3_actual_time_jet_eq_on_of_launch_germ_v1 (h1 : T_6_amp_coeff_spatial_deriv) (h2 : T_6_jet_coeff_trunc_formula) (h3 : T_5_jet_coeff_basic) : T_6_3_actual_time_jet_eq_on_of_launch_germ :=
  @S_6_3_actual_time_jet_eq_on_of_launch_germ_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
