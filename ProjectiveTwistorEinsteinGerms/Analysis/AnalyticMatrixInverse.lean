module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Componentwise analytic matrix inverse in the existing Pi norm

Determinant and adjugate are actual finite scalar expressions. No alternative
matrix ring norm is installed, and no inverse existence is supplied as a field.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticMatrixInverse

open scoped BigOperators

variable {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Fintype n] [DecidableEq n]

theorem analyticAt_det (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) :
    AnalyticAt ℂ (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ
    (fun i _ => h (σ i) i))

theorem analyticAt_adjugate (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (i j : n) :
    AnalyticAt ℂ (fun y => (M y).adjugate i j) x := by
  simp_rw [Matrix.adjugate_apply]
  apply analyticAt_det
  intro a b
  by_cases ha : a = j
  · simp only [Matrix.updateRow_apply, ha, ite_true]
    exact analyticAt_const
  · simpa only [Matrix.updateRow_apply, ha, ite_false] using h a b

theorem analyticAt_inverse_component (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hx : (M x).det ≠ 0) (i j : n) :
    AnalyticAt ℂ (fun y => (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact ((analyticAt_det M h).fun_inv hx).fun_mul (analyticAt_adjugate M h i j)

omit [DecidableEq n] in
theorem analyticAt_entries (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) :
    AnalyticAt ℂ (fun y i j => M y i j) x :=
  AnalyticAt.pi (fun i => AnalyticAt.pi (fun j => h i j))

theorem analyticAt_inverse_entries (M : E → Matrix n n ℂ) {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hx : (M x).det ≠ 0) :
    AnalyticAt ℂ (fun y i j => (M y)⁻¹ i j) x :=
  analyticAt_entries _ (fun i j => analyticAt_inverse_component M h hx i j)

/- The full coordinate vector is exactly the same matrix. -/
omit [Fintype n] [DecidableEq n] in
theorem entries_reconstruct (M : Matrix n n ℂ) : Matrix.of (fun i j => M i j) = M := rfl

end ProjectiveTwistorEinsteinGerms.AnalyticMatrixInverse
