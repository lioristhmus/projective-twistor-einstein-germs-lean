module

public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCartanTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCartanJointAnchor

open Filter Set FiniteCurvature OriginalCartanTransport DirectionalDerivatives
open OriginalActualCoefficientJacobiR1
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Actual time slice derivative in the inherited product norm. -/
theorem time_slice_hasDerivAt (F : E × ℂ → ℂ) (y : E × ℂ)
    (hF : AnalyticAt ℂ F y) :
    HasDerivAt (fun z : ℂ => F (y.1, z))
      (directional ((0 : E), (1 : ℂ)) F y) y.2 := by
  have hl : HasDerivAt (fun z : ℂ => (y.1, z)) ((0 : E), (1 : ℂ)) y.2 := by
    simpa using ((hasDerivAt_const y.2 y.1).hasFDerivAt.prodMk
      (hasDerivAt_id y.2).hasFDerivAt).hasDerivAt
  exact hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq y.2 hl (Prod.eta y)

/-- The parameter partial of an actual joint analytic flow obeys the time
derivative identity by genuine mixed Frechet derivative commutation. -/
theorem parameter_time_interchange (F G : E × ℂ → ℂ) (y : E × ℂ) (v : E)
    (hF : AnalyticAt ℂ F y)
    (hT : ∀ᶠ w in 𝓝 y, HasDerivAt (fun z : ℂ => F (w.1, z)) (G w) w.2) :
    HasDerivAt (fun z : ℂ => directional (v, (0 : ℂ)) F (y.1, z))
      (directional (v, (0 : ℂ)) G y) y.2 := by
  have he : directional ((0 : E), (1 : ℂ)) F =ᶠ[𝓝 y] G := by
    filter_upwards [hF.eventually_analyticAt, hT] with w hw htw
    exact (time_slice_hasDerivAt F w hw).unique htw
  have hd := time_slice_hasDerivAt (directional (v, (0 : ℂ)) F) y
    (analyticAt_directional hF (v, (0 : ℂ)))
  apply hd.congr_deriv
  exact (directional_commute hF ((0 : E), (1 : ℂ)) (v, (0 : ℂ))).trans
    ((directional_congr (v, (0 : ℂ)) he).eq_of_nhds)

def parameterEvaluation (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ)
    (v : E) (p : RecordPolynomial) : E × ℂ → ℂ :=
  directional (v, (0 : ℂ)) (fun y => e y p)

def jointResidual (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ)
    (a : E × ℂ → Column) (v : E) (p : RecordPolynomial) (y : E × ℂ) : ℂ :=
  parameterEvaluation e v p y - ∑ k : Fin 10, a y k * e y (direction k p)

/-- Residual analyticity is derived from the actual joint evaluation and
column, rather than supplied as an independent Taylor-interface premise. -/
theorem analyticAt_jointResidual (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ)
    (a : E × ℂ → Column) (v : E) (p : RecordPolynomial) (y : E × ℂ)
    (he : ∀ q, AnalyticAt ℂ (fun w => e w q) y) (ha : AnalyticAt ℂ a y) :
    AnalyticAt ℂ (jointResidual e a v p) y := by
  apply (analyticAt_directional (he p) (v, (0 : ℂ))).sub
  apply Finset.univ.analyticAt_fun_sum
  intro k _
  exact (((ContinuousLinearMap.proj k : Column →L[ℂ] ℂ).analyticAt _).comp ha).mul
    (he (direction k p))

/-- On one actual joint analytic ball, the original flow equation, actual
column ODE and the initial anchor imply the anchor for every polynomial.
No mixed-partial, residual-analyticity or zero-on-domain hypothesis is added. -/
theorem joint_residual_zero_on_ball (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (a : E × ℂ → Column)
    (q₀ : E) (r : ℝ) (hr : 0 < r) (v : E)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) r))
    (ha : AnalyticOnNhd ℂ a (Metric.ball (q₀, 0) r))
    (hT : ∀ p y, y ∈ Metric.ball (q₀, 0) r →
      HasDerivAt (fun z : ℂ => e (y.1, z) p) (e y (direction n p)) y.2)
    (hA : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ k : Fin 10,
      HasDerivAt (fun z : ℂ => a (y.1, z) k)
        (-(∑ l : Fin 10, e y (actualCoefficient n l k) * a y l)) y.2)
    (h0 : ∀ q ∈ Metric.ball q₀ r, ∀ p, jointResidual e a v p (q, 0) = 0) :
    ∀ y ∈ Metric.ball (q₀, 0) r, ∀ p, jointResidual e a v p y = 0 := by
  have hprod (q : E) (hq : q ∈ Metric.ball q₀ r) (z : ℂ)
      (hz : z ∈ Metric.ball (0 : ℂ) r) : (q, z) ∈ Metric.ball (q₀, 0) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖q - q₀‖ ‖z - 0‖ < r
    exact max_lt_iff.mpr ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hq,
      by simpa only [Metric.mem_ball, dist_eq_norm] using hz⟩
  have hzero (q : E) (hq : q ∈ Metric.ball q₀ r) (p : RecordPolynomial)
      (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) : jointResidual e a v p (q, z) = 0 := by
    let eq : ℂ → RecordPolynomial →ₐ[ℂ] ℂ := fun t => e (q, t)
    let Wq : RecordPolynomial → ℂ → ℂ := fun f t => parameterEvaluation e v f (q, t)
    let aq : ℂ → Column := fun t => a (q, t)
    have hZ : ∀ f, AnalyticOnNhd ℂ (residual eq Wq aq f) (Metric.ball (0 : ℂ) r) := by
      intro f t ht
      exact (analyticAt_jointResidual e a v f (q, t)
        (fun b => he b (q, t) (hprod q hq t ht))
        (ha (q, t) (hprod q hq t ht))).comp
          (f := fun t : ℂ => (q, t)) (analyticAt_const.prod analyticAt_id)
    have hW : ∀ f t, t ∈ Metric.ball (0 : ℂ) r →
        HasDerivAt (Wq f) (Wq (direction n f) t) t := by
      intro f t ht
      have hj := hprod q hq t ht
      have htime : ∀ᶠ w in 𝓝 (q, t),
          HasDerivAt (fun z : ℂ => e (w.1, z) f) (e w (direction n f)) w.2 :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hj) (fun w hw => hT f w hw)
      exact parameter_time_interchange (fun y => e y f) (fun y => e y (direction n f))
        (q, t) v (he f (q, t) hj) htime
    exact residual_zero_on_domain n eq Wq aq (Metric.ball (0 : ℂ) r)
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.ball_mem_nhds _ hr) hZ
      (fun f t ht => hT f (q, t) (hprod q hq t ht)) hW
      (fun t ht => hA (q, t) (hprod q hq t ht)) (fun f => h0 q hq f) p z hz
  intro y hy p
  have hn : ‖y - (q₀, 0)‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hq : y.1 ∈ Metric.ball q₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_fst_le (y - (q₀, 0))).trans_lt hn
  have hz : y.2 ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_snd_le (y - (q₀, 0))).trans_lt hn
  exact hzero y.1 hq p y.2 hz

/-- A genuine one-step construction: the original column solution and its
anchor are conclusions from a joint analytic original flow and an analytic
initial column satisfying only the previous-stage anchor. -/
theorem exists_original_anchored_column (n : Fin 10)
    (e : E × ℂ → RecordPolynomial →ₐ[ℂ] ℂ) (b : E → Column)
    (q₀ : E) (R : ℝ) (hR : 0 < R) (v : E)
    (he : ∀ p, AnalyticOnNhd ℂ (fun y => e y p) (Metric.ball (q₀, 0) R))
    (hb : AnalyticAt ℂ b q₀)
    (hT : ∀ p y, y ∈ Metric.ball (q₀, 0) R →
      HasDerivAt (fun z : ℂ => e (y.1, z) p) (e y (direction n p)) y.2)
    (h0 : ∀ q ∈ Metric.ball q₀ R, ∀ p,
      parameterEvaluation e v p (q, 0) =
        ∑ k : Fin 10, b q k * e (q, 0) (direction k p)) :
    ∃ (a : E × ℂ → Column) (r : ℝ), 0 < r ∧ r ≤ R ∧
      AnalyticOnNhd ℂ a (Metric.ball (q₀, 0) r) ∧
      (∀ y ∈ Metric.ball (q₀, 0) r,
        a (y.1, 0) = b y.1 ∧
        HasDerivAt (fun z => a (y.1, z))
          (fun k => -(∑ l : Fin 10, e y (actualCoefficient n l k) * a y l)) y.2) ∧
      (∀ y ∈ Metric.ball (q₀, 0) r, ∀ p, jointResidual e a v p y = 0) := by
  have hcenter : (q₀, (0 : ℂ)) ∈ Metric.ball (q₀, 0) R := Metric.mem_ball_self hR
  obtain ⟨a, s, hs, ha, hdata⟩ := exists_original_column n e b q₀
    (fun k l => he (actualCoefficient n l k) (q₀, 0) hcenter) hb
  let r := min s R
  have hr : 0 < r := lt_min hs hR
  have hsub : Metric.ball (q₀, (0 : ℂ)) r ⊆ Metric.ball (q₀, 0) s :=
    Metric.ball_subset_ball (min_le_left s R)
  have hsubR : Metric.ball (q₀, (0 : ℂ)) r ⊆ Metric.ball (q₀, 0) R :=
    Metric.ball_subset_ball (min_le_right s R)
  refine ⟨a, r, hr, min_le_right s R, ha.mono hsub,
    (fun y hy => hdata y (hsub hy)), ?_⟩
  apply joint_residual_zero_on_ball n e a q₀ r hr v
    (fun p => (he p).mono hsubR) (ha.mono hsub)
    (fun p y hy => hT p y (hsubR hy))
  · intro y hy k
    exact (ContinuousLinearMap.proj k : Column →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt
      y.2 (hdata y (hsub hy)).2
  · intro q hq p
    have hq0 : (q, (0 : ℂ)) ∈ Metric.ball (q₀, 0) r := by
      simpa only [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub,
        Prod.snd_sub, sub_self, norm_zero, max_eq_left (norm_nonneg _)] using hq
    unfold jointResidual
    rw [(hdata (q, 0) (hsub hq0)).1]
    exact sub_eq_zero.mpr (h0 q (Metric.ball_subset_ball (min_le_right s R) hq) p)

end ProjectiveTwistorEinsteinGerms.OriginalCartanJointAnchor
