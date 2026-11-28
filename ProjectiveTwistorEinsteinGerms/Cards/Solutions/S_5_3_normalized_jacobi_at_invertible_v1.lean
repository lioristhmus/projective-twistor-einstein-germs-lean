module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_at_invertible
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_wronskians
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_jacobi_graph_curvature
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

abbrev S_5_3_normalized_jacobi_at_invertible_v1.Mat := Matrix (Fin 2) (Fin 2) ℂ

abbrev S_5_3_normalized_jacobi_at_invertible_v1.entries (F : ℂ → Mat) := fun t i j => F t i j

theorem S_5_3_normalized_jacobi_at_invertible_v1.jet {T : ℝ} {A B R : ℂ → Mat}
    (hd : ∀ t : ℂ, ‖t‖ < T → ∀ i j,
      HasDerivAt (fun s => A s i j) (B t i j) t ∧
      HasDerivAt (fun s => B s i j) (-(R t * A t) i j) t) {t : ℂ} (ht : ‖t‖ < T) :
    AnalyticAt ℂ (entries A) t ∧ matDeriv 1 (entries A) t = B t ∧
    matDeriv 2 (entries A) t + R t * A t = 0 := by
  have hb (s : ℂ) : s ∈ Metric.ball (0 : ℂ) T ↔ ‖s‖ < T := by simp only [Metric.mem_ball,dist_zero_right]
  have nei := Metric.isOpen_ball.mem_nhds ((hb t).mpr ht)
  have da (s : ℂ) (hs : ‖s‖ < T) : HasDerivAt (entries A) (fun i j => B s i j) s :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hd s hs i j).1
  have db : HasDerivAt (entries B) (fun i j => -(R t*A t) i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hd t ht i j).2
  have loc : deriv (entries A) =ᶠ[𝓝 t] entries B := by
    filter_upwards [nei] with s hs
    exact (da s ((hb s).mp hs)).deriv
  have a : AnalyticAt ℂ (entries A) t := by
    apply DifferentiableOn.analyticAt (s := Metric.ball 0 T) _ nei
    exact fun s hs => (da s ((hb s).mp hs)).differentiableAt.differentiableWithinAt
  refine ⟨a,?_,?_⟩
  · ext i j
    simpa only [matDeriv,iteratedDeriv_one,Matrix.of_apply,entries] using
      congrArg (fun f : Fin 2 → Fin 2 → ℂ => f i j) (da t ht).deriv
  · have e := (db.congr_of_eventuallyEq loc).deriv
    ext i j
    simpa only [matDeriv,iteratedDeriv_succ,iteratedDeriv_zero,Matrix.of_apply,entries,
      Matrix.add_apply,Matrix.zero_apply,add_eq_zero_iff_eq_neg] using
      congrArg (fun f : Fin 2 → Fin 2 → ℂ => f i j) e

theorem S_5_3_normalized_jacobi_at_invertible_v1.kernel (M N : Mat) (h : IsUnit M.det) (a b : Fin 2 → ℂ) :
    M.mulVec a + N.mulVec b = 0 ↔ a = -((M⁻¹*N).mulVec b) := by
  constructor
  · intro e
    have h' := congrArg (M⁻¹.mulVec ·) (eq_neg_of_add_eq_zero_left e)
    simpa only [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ h,Matrix.one_mulVec] using h'
  · rintro rfl
    rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv_cancel_left _ _ h,
      neg_add_cancel]

theorem S_5_3_normalized_jacobi_at_invertible_v1.main
    (wr : T_5_3_normalized_jacobi_wronskians)
    (graph : T_5_3_jacobi_graph_curvature)     (T : ℝ)
    (R Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (hT : 0 < T)
    (hs : ∀ t : ℂ, ‖t‖ < T → (R t).transpose = R t)
    (pair : IsNormalizedScreenJacobiPair T R Y V Z W) (t : ℂ)
    (htT : ‖t‖ < T) (hY : (Y t).det ≠ 0) :
    let S := fun s => (Y s)⁻¹ * Z s
    (S t).transpose = S t ∧ (matDeriv 1 S t).det ≠ 0 ∧
      (∀ a b : Fin 2 → ℂ, (Y t).mulVec a + (Z t).mulVec b = 0 ↔ a = -((S t).mulVec b)) ∧
      matrixSchwarzian S t = ((Y t)⁻¹ * R t * Y t).transpose ∧
      opticalPotential S t = (1/2 : ℂ) * (R t).trace := by
  intro S
  have dy := fun t ht i j => And.intro (pair.2.2.2.2 t ht i j).1 (pair.2.2.2.2 t ht i j).2.1
  have dz := fun t ht i j => (pair.2.2.2.2 t ht i j).2.2
  have near : ∀ᶠ s in 𝓝 t, ‖s‖ < T := (isOpen_lt continuous_norm continuous_const).mem_nhds htT
  have e := graph (entries Y) (entries Z) (R t) t (jet dy htT).1 (jet dz htT).1 hY
  have e' := e (by
    filter_upwards [near] with s h
    have hY' : Matrix.of (entries Y s) = Y s := by ext i j; rfl
    have hZ' : Matrix.of (entries Z s) = Z s := by ext i j; rfl
    simpa only [(jet dy h).2.1,(jet dz h).2.1,hY',hZ'] using wr T R Y V Z W hT hs pair s h)
    (jet dy htT).2.2
  exact ⟨e'.1,e'.2.1,kernel _ _ (isUnit_iff_ne_zero.mpr hY),e'.2.2⟩

theorem S_5_3_normalized_jacobi_at_invertible_v1 (h1 : T_5_3_normalized_jacobi_wronskians) (h2 : T_5_3_jacobi_graph_curvature) : T_5_3_normalized_jacobi_at_invertible :=
  @S_5_3_normalized_jacobi_at_invertible_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
