module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanCoframeODE
public import ProjectiveTwistorEinsteinGerms.Analysis.LinearCartanDefectUniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanCoframeExtension

open FiniteCurvature OriginalCartanTransport OriginalCartanColumnExtension
open OriginalCartanCoframeDefect OriginalCartanCoframeODE DirectionalDerivatives
open OriginalCartanNativePrimitives OriginalActualCoefficientJacobiR1 Filter
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
private theorem zero_slice_mem_ball (q q₀ : E) (r : ℝ)
    (hq : q ∈ Metric.ball q₀ r) : (q, (0 : ℂ)) ∈ Metric.ball (q₀, 0) r := by
  simpa only [Metric.mem_ball,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    sub_self,norm_zero,max_eq_left (norm_nonneg _)] using hq

/-- At zero time, old derivatives coincide with the previous actual columns
by local equality and the true Frechet slice chain rule. Pointwise mark
identity alone is not substituted for this neighborhood identity. -/
theorem old_defect_initial {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (e₀ : E → RecordPolynomial →ₐ[ℂ] ℂ)
    (b : E → Fin m → Column) (v : Fin m → E) (q₀ : E)
    (a : E × ℂ → Fin (m+1) → Column) (r : ℝ) (h : ExtensionLaw n e b v q₀ a r)
    (i j : Fin m) (q : E) (hq : q ∈ Metric.ball q₀ r)
    (h0 : ∀ p, e (q, 0) p = e₀ q p) :
    defect e a (extendedDirections v) i.castSucc j.castSucc (q, 0) =
      defect e₀ b v i j q := by
  have hq0 := zero_slice_mem_ball q q₀ r hq
  have hc (s : Fin m) : a (q, 0) s.castSucc = b q s := by
    simpa only [Fin.snoc_castSucc] using congrFun (h.2.1 (q, 0) hq0) s.castSucc
  have hg (s : Fin m) (k : Fin 10) :
      (fun u : E => a (u, 0) s.castSucc k) =ᶠ[𝓝 q] (fun u => b u s k) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hq) (fun u hu => by
      change a (u, 0) s.castSucc k = b u s k
      have hh := congrArg (fun f : Fin (m+1) → Column => f s.castSucc k)
        (h.2.1 (u, 0) (zero_slice_mem_ball u q₀ r hu))
      simpa only [Fin.snoc_castSucc] using! hh)
  have hd (s : Fin m) (k : Fin 10) (w : E) :
      directional (w, (0 : ℂ)) (fun y => a y s.castSucc k) (q, 0) =
        directional w (fun u => b u s k) q :=
    parameter_derivative_initial (fun y => a y s.castSucc k) (fun u => b u s k) q w
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (h.1 (q, 0) hq0) s.castSucc) k) (hg s k)
  have heq : e (q, 0) = e₀ q := DFunLike.ext _ _ (fun p => h0 p)
  funext k
  simp only [defect,extendedDirections,Fin.snoc_castSucc]
  rw [hd j k (v i),hd i k (v j),heq,hc i,hc j]

theorem defect_self_zero {N : ℕ} (e : E → RecordPolynomial →ₐ[ℂ] ℂ)
    (a : E → Fin N → Column) (v : Fin N → E) (i : Fin N) (y : E) :
    defect e a v i i y = 0 := by
  funext k
  change defect e a v i i y k = (0 : ℂ)
  have hs := congrFun (defect_skew e a v i i y) k
  simp only [Pi.neg_apply] at hs
  linear_combination (1/2 : ℂ)*hs

theorem analyticAt_coefficientOperator (n : Fin 10)
    (e : E → RecordPolynomial →ₐ[ℂ] ℂ) (x : E)
    (he : ∀ k l, AnalyticAt ℂ (fun y => e y (actualCoefficient n l k)) x) :
    AnalyticAt ℂ (fun y => coefficientOperator n (e y)) x := by
  apply Finset.univ.analyticAt_fun_sum
  intro k _
  apply Finset.univ.analyticAt_fun_sum
  intro l _
  exact (he k l).smul analyticAt_const

/-- Initialized old-old defect zero is a CONCLUSION from the previous-stage
coframe and the actual zero-time evaluation, not an extra input defect value. -/
theorem extension_old_defect_zero {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (e₀ : E → RecordPolynomial →ₐ[ℂ] ℂ)
    (b : E → Fin m → Column) (v : Fin m → E) (q₀ : E)
    (a : E × ℂ → Fin (m+1) → Column) (r : ℝ)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) r))
    (h : ExtensionLaw n e b v q₀ a r)
    (h0 : ∀ q ∈ Metric.ball q₀ r, ∀ p, e (q, 0) p = e₀ q p)
    (hprev : ∀ q ∈ Metric.ball q₀ r, ∀ i j, defect e₀ b v i j q = 0)
    (i j : Fin m) : ∀ y ∈ Metric.ball (q₀, 0) r,
    defect e a (extendedDirections v) i.castSucc j.castSucc y = 0 := by
  have hA : ContinuousOn (fun y => coefficientOperator n (e y)) (Metric.ball (q₀, 0) r) := by
    intro y hy
    exact (analyticAt_coefficientOperator n e y (fun k l => he _ y hy)).continuousAt.continuousWithinAt
  apply LinearCartanDefectUniqueness.zero_on_product_ball
    (fun y => coefficientOperator n (e y))
    (defect e a (extendedDirections v) i.castSucc j.castSucc) q₀ r hA
  · intro y hy
    exact old_defect_hasDerivAt n e b v q₀ a r he h i j y hy
  · intro q hq
    rw [old_defect_initial n e e₀ b v q₀ a r h i j q hq (h0 q hq)]
    exact hprev q hq i j

/-- One actual Cartan extension preserves ALL coframe equations on the SAME
product ball. The previous coframe is the induction hypothesis; analytic
evaluation, old negative ODEs and literal new column are the actual contracts. -/
theorem extension_all_defects_zero {m : ℕ} (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (e₀ : E → RecordPolynomial →ₐ[ℂ] ℂ)
    (b : E → Fin m → Column) (v : Fin m → E) (q₀ : E)
    (a : E × ℂ → Fin (m+1) → Column) (r : ℝ)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) r))
    (h : ExtensionLaw n e b v q₀ a r)
    (h0 : ∀ q ∈ Metric.ball q₀ r, ∀ p, e (q, 0) p = e₀ q p)
    (hprev : ∀ q ∈ Metric.ball q₀ r, ∀ i j, defect e₀ b v i j q = 0) :
    ∀ y ∈ Metric.ball (q₀, 0) r, ∀ i j, defect e a (extendedDirections v) i j y = 0 := by
  intro y hy i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases (defect_self_zero e a (extendedDirections v) (Fin.last m) y)
      (fun j => extension_mixed_defect_zero n e b v q₀ a r h j y hy) j
  · refine Fin.lastCases (extension_old_new_defect_zero n e b v q₀ a r h i y hy)
      (fun j => extension_old_defect_zero n e e₀ b v q₀ a r he h h0 hprev i j y hy) j

end ProjectiveTwistorEinsteinGerms.OriginalCartanCoframeExtension
