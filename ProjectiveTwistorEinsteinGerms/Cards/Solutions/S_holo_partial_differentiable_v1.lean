module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Points `y + z • v` with `y` near `x` and `z` small stay in a ball around `x`. -/
theorem S_holo_partial_differentiable_v1.mem_ball {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (x y v : E) (z : ℂ) (ρ r : ℝ) (hy : y ∈ Metric.ball x (ρ / 2))
    (hz : ‖z‖ ≤ r) (hrv : r * ‖v‖ ≤ ρ / 4) (hρ : 0 < ρ) :
    y + z • v ∈ Metric.ball x ρ := by
  rw [Metric.mem_ball] at hy ⊢
  have h1 : ‖z • v‖ ≤ r * ‖v‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg v)
  have h2 : dist (y + z • v) x ≤ dist y x + ‖z • v‖ := by
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖y + z • v - x‖ = ‖(y - x) + z • v‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖z • v‖ := norm_add_le _ _
  linarith

/-- The derivative of `z ↦ f (y + z • v)` at `0` is the directional derivative. -/
theorem S_holo_partial_differentiable_v1.deriv_line {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : E → ℂ) (y v : E) (hf : DifferentiableAt ℂ f y) :
    deriv (fun z : ℂ => f (y + z • v)) 0 = fderiv ℂ f y v := by
  have hg : HasDerivAt (fun z : ℂ => y + z • v) ((1 : ℂ) • v) 0 :=
    ((hasDerivAt_id' (x := (0 : ℂ))).smul_const v).const_add y
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
  rw [one_smul] at h
  exact h.deriv

theorem S_holo_partial_differentiable_v1 (h₁ : T_holo_circle_integral_differentiable) :
    T_holo_partial_differentiable := by
  have hc := h₁
  unfold T_holo_circle_integral_differentiable at hc
  unfold T_holo_partial_differentiable
  intro E _ _ _ U f v hU hf x hx
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have hv1 : ‖v‖ + 1 ≠ 0 := by positivity
  obtain ⟨r, hr, hrv⟩ : ∃ r : ℝ, 0 < r ∧ r * ‖v‖ ≤ ρ / 4 := by
    refine ⟨ρ / (4 * (‖v‖ + 1)), by positivity, ?_⟩
    calc ρ / (4 * (‖v‖ + 1)) * ‖v‖ ≤ ρ / (4 * (‖v‖ + 1)) * (‖v‖ + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = ρ / 4 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv1]
  have hmem : ∀ y ∈ Metric.ball x (ρ / 2), ∀ z : ℂ, ‖z‖ ≤ r → y + z • v ∈ U :=
    fun y hy z hz => hsub (S_holo_partial_differentiable_v1.mem_ball x y v z ρ r hy hz hrv hρ)
  have hU' : ∀ y ∈ Metric.ball x (ρ / 2), ∀ z : ℂ, ‖z‖ ≤ r →
      DifferentiableAt ℂ f (y + z • v) :=
    fun y hy z hz => hf.differentiableAt (hU.mem_nhds (hmem y hy z hz))
  -- Cauchy's formula for the derivative along the complex line through `y` in direction `v`.
  have hcauchy : ∀ y ∈ Metric.ball x (ρ / 2),
      circleIntegral (fun z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r =
        (2 * (Real.pi : ℂ) * Complex.I) • fderiv ℂ f y v := by
    intro y hy
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (y + z • v)) (Metric.closedBall 0 r) := by
      intro z hz
      have hz' : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
      exact ((hU' y hy z hz').comp z
        ((differentiableAt_const y).add (differentiableAt_id.smul_const v))).differentiableWithinAt
    have h0 : y + (0 : ℂ) • v = y := by simp
    have hfy : DifferentiableAt ℂ f y := by
      have := hU' y hy 0 (by simp [hr.le])
      rwa [h0] at this
    have hc0 : circleIntegral (fun z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r =
        (2 * (Real.pi : ℂ) * Complex.I) • deriv (fun z : ℂ => f (y + z • v)) 0 :=
      DifferentiableOn.deriv_eq_smul_circleIntegral hr hdiff
    rw [hc0, S_holo_partial_differentiable_v1.deriv_line f y v hfy]
  -- The circle integral is holomorphic in `y`.
  have habs : |r| = r := abs_of_pos hr
  have hD : DifferentiableOn ℂ
      (fun y => circleIntegral (fun z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r)
      (Metric.ball x (ρ / 2)) := by
    refine hc E (Metric.ball x (ρ / 2)) (fun y z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r
      Metric.isOpen_ball ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := hp
      have hz : ‖p.2‖ = r := by
        rw [habs] at hp2
        exact mem_sphere_zero_iff_norm.mp hp2
      have hne : p.2 - 0 ≠ 0 := by
        rw [sub_zero]
        intro h
        rw [h, norm_zero] at hz
        linarith
      show ContinuousWithinAt (fun q : E × ℂ => (1 / (q.2 - 0) ^ 2) • f (q.1 + q.2 • v)) _ p
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.fun_smul
      · exact continuousAt_const.div₀ ((continuous_snd.sub continuous_const).pow 2).continuousAt
          (pow_ne_zero 2 hne)
      · exact ContinuousAt.comp (f := fun q : E × ℂ => q.1 + q.2 • v)
          (hf.continuousOn.continuousAt (hU.mem_nhds (hmem p.1 hp1 p.2 hz.le)))
          (continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt
    · intro z hz y hy
      rw [habs] at hz
      have hz' : ‖z‖ ≤ r := (mem_sphere_zero_iff_norm.mp hz).le
      exact (((hU' y hy z hz').comp y
        (differentiableAt_id.add_const (z • v))).fun_const_smul
          (1 / (z - 0) ^ 2)).differentiableWithinAt
  have hD2 : DifferentiableOn ℂ (fun y => fderiv ℂ f y v) (Metric.ball x (ρ / 2)) := by
    refine (hD.const_smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).congr fun y hy => ?_
    show fderiv ℂ f y v = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      circleIntegral (fun z => (1 / (z - 0) ^ 2) • f (y + z • v)) 0 r
    rw [hcauchy y hy, smul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]
  exact (hD2.differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (half_pos hρ)))).differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards
