module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLinearODE
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AnalyticLinearInitialData

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] [Nontrivial F]

/-- A single actual fundamental operator on a common parameter/time ball.
The existing Volterra construction supplies the solution, not an input witness. -/
theorem exists_fundamental_operator (A : E × ℂ → F →L[ℂ] F) (q₀ : E)
    (hA : AnalyticAt ℂ A (q₀, 0)) :
    ∃ (P : E × ℂ → F →L[ℂ] F) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ P (Metric.ball (q₀, 0) r) ∧
      (∀ y : E × ℂ, y ∈ Metric.ball (q₀, 0) r → P (y.1, 0) = ContinuousLinearMap.id ℂ F) ∧
      (∀ y : E × ℂ, y ∈ Metric.ball (q₀, 0) r →
        HasDerivAt (fun z => P (y.1, z)) (-((A y).comp (P y))) y.2) := by
  have hEnd : AnalyticAt ℂ
      (fun y => ContinuousLinearMap.compL ℂ F F F (A y)) (q₀, 0) :=
    ((ContinuousLinearMap.compL ℂ F F F).analyticAt _).comp hA
  obtain ⟨P, r, hr, hP, h0, hD⟩ :=
    AnalyticLinearODE.exists_analytic_initialized_solution
      (fun y => ContinuousLinearMap.compL ℂ F F F (A y)) q₀ hEnd
      (ContinuousLinearMap.id ℂ F)
  refine ⟨P, r, hr, hP, h0, ?_⟩
  intro y hy
  simpa only [ContinuousLinearMap.compL_apply] using hD y hy

/-- Genuine jointly holomorphic solution for analytic parameter-dependent
initial data. One fundamental operator handles every column on the same ball. -/
theorem exists_variable_initialized_solution (A : E × ℂ → F →L[ℂ] F)
    (v : E → F) (q₀ : E) (hA : AnalyticAt ℂ A (q₀, 0)) (hv : AnalyticAt ℂ v q₀) :
    ∃ (U : E × ℂ → F) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ U (Metric.ball (q₀, 0) r) ∧
      ∀ y ∈ Metric.ball (q₀, 0) r,
        U (y.1, 0) = v y.1 ∧
        HasDerivAt (fun z => U (y.1, z)) (-(A y (U y))) y.2 := by
  obtain ⟨P, rP, hrP, hP, h0, hD⟩ := exists_fundamental_operator A q₀ hA
  obtain ⟨rv, hrv, hav⟩ := hv.exists_ball_analyticOnNhd
  let r := min rP rv
  have hr : 0 < r := lt_min hrP hrv
  have hdom (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) r) :
      y ∈ Metric.ball (q₀, 0) rP ∧ y.1 ∈ Metric.ball q₀ rv := by
    refine ⟨Metric.ball_subset_ball (min_le_left rP rv) hy, ?_⟩
    have hnorm : ‖y - (q₀, 0)‖ < rv := by
      have h := Metric.mem_ball.mp hy
      rw [dist_eq_norm] at h
      exact h.trans_le (min_le_right rP rv)
    exact Metric.mem_ball.mpr (by
      rw [dist_eq_norm]
      exact (norm_fst_le (y - (q₀, 0))).trans_lt hnorm)
  let U : E × ℂ → F := fun y => P y (v y.1)
  refine ⟨U, r, hr, ?_, ?_⟩
  · intro y hy
    exact ((ContinuousLinearMap.id ℂ (F →L[ℂ] F)).analyticAt_bilinear _).comp₂
      (hP y (hdom y hy).1) ((hav y.1 (hdom y hy).2).comp analyticAt_fst)
  · intro y hy
    constructor
    · change P (y.1, 0) (v y.1) = v y.1
      rw [h0 y (hdom y hy).1]
      rfl
    · have hd := (hD y (hdom y hy).1).clm_apply (hasDerivAt_const y.2 (v y.1))
      simpa only [U, neg_apply, ContinuousLinearMap.comp_apply,
        map_zero, add_zero] using hd

end ProjectiveTwistorEinsteinGerms.AnalyticLinearInitialData
