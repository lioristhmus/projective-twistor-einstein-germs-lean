module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_holomorphic_of_joint_analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology BigOperators

theorem S_6_3_jet_holomorphic_of_joint_analytic_v1.main
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (N : ℕ) (F : ℂ × X → ℂ) {U : Set X}
    (aF : ∀ p ∈ U, AnalyticAt ℂ F (0,p)) :
    JetHolomorphicOn N (fun p => jetTrunc N (fun ε => F (ε,p))) U := by
  intro m
  have identify : (fun p => jetCoeff N (jetTrunc N (fun ε => F (ε,p))) m) =
      (fun p => if m ≤ N then ampTaylorCoeff (fun ε => F (ε,p)) m else 0) :=
    funext fun p => reads N (fun ε => F (ε,p)) m
  rw [identify]
  by_cases hm : m ≤ N
  · simp only [ite_eq_left hm]
    intro p hp
    obtain ⟨r,hr,inside⟩ := Metric.eventually_nhds_iff.mp (aF p hp).eventually_analyticAt
    have box : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ Metric.ball p r) := by
      rintro ⟨ε,x⟩ ⟨hε,hx⟩
      exact inside (by rw [Prod.dist_eq]; exact max_lt hε hx)
    exact ((commute X _ r F Metric.isOpen_ball hr box).1 m p
      (Metric.mem_ball_self hr)).differentiableAt.differentiableWithinAt
  · simp only [ite_eq_right hm]
    exact differentiableOn_const _

theorem S_6_3_jet_holomorphic_of_joint_analytic_v1 (h₁ : T_6_amp_coeff_spatial_deriv)
    (h₂ : T_6_jet_coeff_trunc_formula) : T_6_3_jet_holomorphic_of_joint_analytic := by
  unfold T_6_3_jet_holomorphic_of_joint_analytic
  exact S_6_3_jet_holomorphic_of_joint_analytic_v1.main h₁ h₂

end ProjectiveTwistorEinsteinGerms.Cards
