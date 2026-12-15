module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_wronskians
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_jacobi_graph_curvature
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev entries (F : ℂ → Mat) := fun t i j => F t i j
private theorem jet {T : ℝ} {A B R : ℂ → Mat}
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

private theorem kernel (M N : Mat) (h : IsUnit M.det) (a b : Fin 2 → ℂ) :
    M.mulVec a + N.mulVec b = 0 ↔ a = -((M⁻¹*N).mulVec b) := by
  constructor
  · intro e
    have h' := congrArg (M⁻¹.mulVec ·) (eq_neg_of_add_eq_zero_left e)
    simpa only [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ h,Matrix.one_mulVec] using h'
  · rintro rfl
    rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv_cancel_left _ _ h,
      neg_add_cancel]

theorem S_5_3_normalized_jacobi_graph_v1 (wr : T_5_3_normalized_jacobi_wronskians)
    (graph : T_5_3_jacobi_graph_curvature) : T_5_3_normalized_jacobi_graph := by
  intro T R Y V Z W hT hs pair S
  have dy := fun t ht i j => And.intro (pair.2.2.2.2 t ht i j).1 (pair.2.2.2.2 t ht i j).2.1
  have dz := fun t ht i j => (pair.2.2.2.2 t ht i j).2.2
  have hy0 := (jet dy (t := 0) (by simpa using hT)).1
  have an (i j : Fin 2) : AnalyticAt ℂ (fun t => Y t i j) 0 :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hy0 i) j
  have ad : AnalyticAt ℂ (fun t => (Y t).det) 0 := by
    simp only [Matrix.det_fin_two]
    exact ((an 0 0).mul (an 1 1)).sub ((an 0 1).mul (an 1 0))
  have hd0 : (Y 0).det ≠ 0 := by rw [pair.1,Matrix.det_one]; exact one_ne_zero
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp (ad.continuousAt.eventually_ne hd0)
  refine ⟨min d T,lt_min hd hT,min_le_right _ _,?_⟩
  intro t ht
  have htT := lt_of_lt_of_le ht (min_le_right _ _)
  have htd := lt_of_lt_of_le ht (min_le_left _ _)
  have hY : (Y t).det ≠ 0 := hsub (by simpa only [Metric.mem_ball,dist_zero_right] using htd)
  have near : ∀ᶠ s in 𝓝 t, ‖s‖ < T := (isOpen_lt continuous_norm continuous_const).mem_nhds htT
  have e := graph (entries Y) (entries Z) (R t) t (jet dy htT).1 (jet dz htT).1 hY
  have e' := e (by
    filter_upwards [near] with s h
    have hY' : Matrix.of (entries Y s) = Y s := by ext i j; rfl
    have hZ' : Matrix.of (entries Z s) = Z s := by ext i j; rfl
    simpa only [(jet dy h).2.1,(jet dz h).2.1,hY',hZ'] using wr T R Y V Z W hT hs pair s h)
    (jet dy htT).2.2
  exact ⟨hY,e'.1,e'.2.1,kernel _ _ (isUnit_iff_ne_zero.mpr hY),e'.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
