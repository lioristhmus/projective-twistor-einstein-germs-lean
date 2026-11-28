module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_iteratedFDeriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_comp_affine
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.RCLike.Lemmas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- Circle integrals only see the values on the circle. -/
theorem S_holo_circle_integral_iteratedFDeriv_v1.circ_congr (f g : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (h : ∀ z ∈ Metric.sphere c |R|, f z = g z) :
    circleIntegral f c R = circleIntegral g c R := by
  unfold circleIntegral
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  show deriv (circleMap c R) θ • f (circleMap c R θ) = deriv (circleMap c R) θ • g (circleMap c R θ)
  rw [h _ (circleMap_mem_sphere' c R θ)]

/-- One derivative under the circle integral, for an integrand analytic on an open set
containing `V × (circle)`. -/
theorem S_holo_circle_integral_iteratedFDeriv_v1.fderiv_eq (hcb : T_holo_fderiv_cauchy_bound)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (V : Set E) (W : Set (E × ℂ)) (Ψ : E × ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hW : IsOpen W) (hsub : V ×ˢ Metric.sphere c |R| ⊆ W) (hΨ : AnalyticOnNhd ℂ Ψ W)
    (x : E) (hx : x ∈ V) (w : E) :
    fderiv ℂ (fun y => circleIntegral (fun z => Ψ (y, z)) c R) x w =
      circleIntegral (fun z => fderiv ℂ (fun y => Ψ (y, z)) x w) c R := by
  unfold T_holo_fderiv_cauchy_bound at hcb
  have hProper : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  obtain ⟨u, v, hu, _, hxu, hsv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere c |R|) hW
    (fun q hq => hsub ⟨(Set.mem_singleton_iff.mp hq.1).symm ▸ hx, hq.2⟩)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.mp hu x (hxu (Set.mem_singleton x))
  have hη : 0 < ε / 3 := by linarith
  have hcl : Metric.closedBall x (2 * (ε / 3)) ⊆ u :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεu
  have hKW : Metric.closedBall x (2 * (ε / 3)) ×ˢ Metric.sphere c |R| ⊆ W :=
    fun q hq => huv ⟨hcl hq.1, hsv hq.2⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x (2 * (ε / 3))).prod
    (isCompact_sphere c |R|)).exists_bound_of_continuousOn (hΨ.continuousOn.mono hKW)
  have hin : ∀ z ∈ Metric.sphere c |R|, ∀ y ∈ Metric.ball x (2 * (ε / 3)), (y, z) ∈ W :=
    fun z hz y hy => hKW ⟨Metric.ball_subset_closedBall hy, hz⟩
  have hslice : ∀ z ∈ Metric.sphere c |R|, ∀ y ∈ Metric.ball x (2 * (ε / 3)),
      HasFDerivAt (fun y => Ψ (y, z)) ((fderiv ℂ Ψ (y, z)).comp
        (ContinuousLinearMap.inl ℂ E ℂ)) y := by
    intro z hz y hy
    have h1 : HasFDerivAt Ψ (fderiv ℂ Ψ (y, z)) (y, z) :=
      (hΨ (y, z) (hin z hz y hy)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun e : E => (e, z)) (ContinuousLinearMap.inl ℂ E ℂ) y :=
      hasFDerivAt_prodMk_left y z
    have h := h1.comp y h2
    exact h
  have hball : ∀ y ∈ Metric.ball x (ε / 3), Metric.ball y (ε / 3) ⊆
      Metric.ball x (2 * (ε / 3)) := by
    intro y hy q hq
    rw [Metric.mem_ball] at hy hq ⊢
    linarith [dist_triangle q y x]
  have hbd : ∀ z ∈ Metric.sphere c |R|, ∀ y ∈ Metric.ball x (ε / 3),
      ‖fderiv ℂ (fun y => Ψ (y, z)) y‖ ≤ C / (ε / 3) := by
    intro z hz y hy
    refine hcb E (fun y => Ψ (y, z)) y (ε / 3) C hη (fun q hq => ?_) (fun q hq => ?_)
    · exact (hslice z hz q (hball y hy hq)).differentiableAt.differentiableWithinAt
    · exact hC (q, z) ⟨Metric.ball_subset_closedBall (hball y hy hq), hz⟩
  have hderiv : (fun θ => deriv (circleMap c R) θ) = fun θ => circleMap 0 R θ * Complex.I :=
    funext (deriv_circleMap c R)
  have hdc : Continuous (fun θ => deriv (circleMap c R) θ) := by
    rw [hderiv]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hcontF : ∀ y ∈ Metric.ball x (2 * (ε / 3)),
      Continuous (fun θ => deriv (circleMap c R) θ • Ψ (y, circleMap c R θ)) := by
    intro y hy
    refine hdc.smul (hΨ.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_circleMap c R)) (fun θ => ?_))
    exact hin _ (circleMap_mem_sphere' c R θ) y hy
  have hx2 : x ∈ Metric.ball x (2 * (ε / 3)) := Metric.mem_ball_self (by linarith)
  have hcontF' : Continuous (fun θ => deriv (circleMap c R) θ •
      fderiv ℂ (fun y => Ψ (y, circleMap c R θ)) x) := by
    have hfd : Continuous (fun θ => (fderiv ℂ Ψ (x, circleMap c R θ)).comp
        (ContinuousLinearMap.inl ℂ E ℂ)) :=
      (hΨ.fderiv.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_circleMap c R))
        (fun θ => hin _ (circleMap_mem_sphere' c R θ) x hx2)).clm_comp continuous_const
    have heq : (fun θ => fderiv ℂ (fun y => Ψ (y, circleMap c R θ)) x) =
        fun θ => (fderiv ℂ Ψ (x, circleMap c R θ)).comp (ContinuousLinearMap.inl ℂ E ℂ) :=
      funext (fun θ => (hslice _ (circleMap_mem_sphere' c R θ) x hx2).fderiv)
    have hfd' : Continuous (fun θ => fderiv ℂ (fun y => Ψ (y, circleMap c R θ)) x) := by
      rw [heq]
      exact hfd
    exact hdc.smul hfd'
  have hmain : HasFDerivAt (fun y => ∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap c R) θ • Ψ (y, circleMap c R θ))
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap c R) θ • fderiv ℂ (fun y => Ψ (y, circleMap c R θ)) x) x := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y θ => deriv (circleMap c R) θ • Ψ (y, circleMap c R θ))
      (F' := fun y θ => deriv (circleMap c R) θ •
        fderiv ℂ (fun y' => Ψ (y', circleMap c R θ)) y)
      (bound := fun _ => |R| * (C / (ε / 3))) (Metric.ball_mem_nhds x hη) ?_
      ((hcontF x hx2).intervalIntegrable _ _) hcontF'.aestronglyMeasurable ?_
      intervalIntegrable_const ?_
    · filter_upwards [Metric.ball_mem_nhds x (by linarith : (0 : ℝ) < 2 * (ε / 3))] with y hy
      exact (hcontF y hy).aestronglyMeasurable
    · refine Eventually.of_forall (fun θ _ y hy => ?_)
      rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
      exact mul_le_mul_of_nonneg_left
        (hbd _ (circleMap_mem_sphere' c R θ) y hy) (abs_nonneg R)
    · refine Eventually.of_forall (fun θ _ y hy => ?_)
      have h := hslice _ (circleMap_mem_sphere' c R θ) y
        (Metric.ball_subset_ball (by linarith) hy)
      exact h.differentiableAt.hasFDerivAt.const_smul (deriv (circleMap c R) θ)
  have hI : (fun y => circleIntegral (fun z => Ψ (y, z)) c R) =
      fun y => ∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap c R) θ • Ψ (y, circleMap c R θ) := rfl
  rw [hI, hmain.fderiv,
    ContinuousLinearMap.intervalIntegral_apply (hcontF'.intervalIntegrable _ _)]
  rfl

theorem S_holo_circle_integral_iteratedFDeriv_v1 (h₁ : T_holo_osgood)
    (h₂ : T_holo_circle_integral_differentiable) (h₃ : T_holo_fderiv_cauchy_bound)
    (h₄ : T_holo_iteratedFDeriv_comp_affine) : T_holo_circle_integral_iteratedFDeriv := by
  unfold T_holo_circle_integral_iteratedFDeriv
  intro E _ _ _ V W Φ c R hV hW hsub hΦ n
  have h₁' := h₁
  unfold T_holo_osgood at h₁'
  unfold T_holo_circle_integral_differentiable at h₂
  unfold T_holo_iteratedFDeriv_comp_affine at h₄
  have hΦa : AnalyticOnNhd ℂ Φ W := h₁' (E × ℂ) W Φ hW hΦ
  -- the partial derivatives as analytic functions on `W`
  have hrel : ∀ (m : ℕ) (u : Fin m → E) (y : E) (z : ℂ), (y, z) ∈ W →
      iteratedFDeriv ℂ m (fun y' => Φ (y', z)) y u =
        iteratedFDeriv ℂ m Φ (y, z) (fun i => (u i, 0)) := by
    intro m u y z hyz
    have h := h₄ E (E × ℂ) Φ W (ContinuousLinearMap.inl ℂ E ℂ) ((0 : E), z) y m hW
      hΦa.contDiffOn_of_completeSpace (by simpa using hyz) u
    simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at h
    exact h
  have hΨa : ∀ (m : ℕ) (u : Fin m → E), AnalyticOnNhd ℂ
      (fun q : E × ℂ => iteratedFDeriv ℂ m Φ q (fun i => (u i, 0))) W := fun m u =>
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => E × ℂ) ℂ
      (fun i => (u i, 0))).comp_analyticOnNhd (hΦa.iteratedFDeriv m)
  have hIa : AnalyticOnNhd ℂ (fun y => circleIntegral (fun z => Φ (y, z)) c R) V := by
    refine h₁' E V _ hV (h₂ E V (fun y z => Φ (y, z)) c R hV (hΦ.continuousOn.mono hsub)
      (fun z hz => ?_))
    exact hΦ.comp (differentiable_id.prodMk (differentiable_const z)).differentiableOn
      (fun y hy => hsub ⟨hy, hz⟩)
  induction n with
  | zero =>
    intro x _ v
    simp only [iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro x hx v
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply
        ((hIa.iteratedFDeriv n) x hx).differentiableAt]
    have e1 : (fun y => iteratedFDeriv ℂ n
          (fun y => circleIntegral (fun z => Φ (y, z)) c R) y (Fin.tail v)) =ᶠ[𝓝 x]
        (fun y => circleIntegral (fun z => iteratedFDeriv ℂ n Φ (y, z)
          (fun i => (Fin.tail v i, 0))) c R) := by
      filter_upwards [hV.mem_nhds hx] with y hy
      rw [ih y hy (Fin.tail v)]
      exact S_holo_circle_integral_iteratedFDeriv_v1.circ_congr _ _ c R
        (fun z hz => hrel n (Fin.tail v) y z (hsub ⟨hy, hz⟩))
    rw [e1.fderiv_eq, S_holo_circle_integral_iteratedFDeriv_v1.fderiv_eq h₃ E V W _ c R hW hsub
      (hΨa n (Fin.tail v)) x hx (v 0)]
    refine S_holo_circle_integral_iteratedFDeriv_v1.circ_congr _ _ c R (fun z hz => ?_)
    have hxz : (x, z) ∈ W := hsub ⟨hx, hz⟩
    have hS : IsOpen {y : E | (y, z) ∈ W} :=
      hW.preimage (continuous_id.prodMk continuous_const)
    have hsl : AnalyticOnNhd ℂ (fun y => Φ (y, z)) {y : E | (y, z) ∈ W} := by
      intro y hy
      have h := (hΦa (y, z) hy).comp (f := fun y' : E => (y', z)) (x := y)
        (analyticAt_id.prod analyticAt_const)
      exact h
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply
        ((hsl.iteratedFDeriv n) x hxz).differentiableAt]
    have e2 : (fun y => iteratedFDeriv ℂ n Φ (y, z) (fun i => (Fin.tail v i, 0))) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℂ n (fun y' => Φ (y', z)) y (Fin.tail v)) := by
      filter_upwards [hS.mem_nhds hxz] with y hy
      exact (hrel n (Fin.tail v) y z hy).symm
    rw [e2.fderiv_eq]

end ProjectiveTwistorEinsteinGerms.Cards
