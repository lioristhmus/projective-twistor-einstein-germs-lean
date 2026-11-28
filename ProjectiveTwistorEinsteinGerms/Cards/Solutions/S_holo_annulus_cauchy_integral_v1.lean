module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_annulus_cauchy_integral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On a circle avoiding `ζ`, the integral of `dslope g ζ` splits into two Cauchy-type pieces. -/
theorem S_holo_annulus_cauchy_integral_v1.split (g : ℂ → ℂ) (ζ : ℂ) (R : ℝ) (hR : 0 < R)
    (hne : ‖ζ‖ ≠ R) (hg : ContinuousOn g (Metric.sphere 0 R)) :
    circleIntegral (dslope g ζ) 0 R =
      circleIntegral (fun z : ℂ => (z - ζ)⁻¹ * g z) 0 R -
        g ζ * circleIntegral (fun z : ℂ => (z - ζ)⁻¹) 0 R := by
  have hz : ∀ z ∈ Metric.sphere (0 : ℂ) R, z - ζ ≠ 0 := by
    intro z hz h
    apply hne
    rw [← sub_eq_zero.1 h]
    exact mem_sphere_zero_iff_norm.1 hz
  have hinv : ContinuousOn (fun z : ℂ => (z - ζ)⁻¹) (Metric.sphere 0 R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hz
  have e1 : circleIntegral (dslope g ζ) 0 R =
      circleIntegral (fun z : ℂ => (z - ζ)⁻¹ * g z - g ζ * (z - ζ)⁻¹) 0 R := by
    refine circleIntegral.integral_congr hR.le (fun z hzs => ?_)
    show dslope g ζ z = (z - ζ)⁻¹ * g z - g ζ * (z - ζ)⁻¹
    rw [dslope_of_ne g (sub_ne_zero.1 (hz z hzs)), slope_def_module, smul_eq_mul]
    ring
  have i1 : CircleIntegrable (fun z : ℂ => (z - ζ)⁻¹ * g z) 0 R :=
    (hinv.mul hg).circleIntegrable hR.le
  have i2 : CircleIntegrable (fun z : ℂ => g ζ * (z - ζ)⁻¹) 0 R :=
    ((continuousOn_const (c := g ζ)).mul hinv).circleIntegrable hR.le
  rw [e1, circleIntegral.integral_sub i1 i2, circleIntegral.integral_const_mul]

theorem S_holo_annulus_cauchy_integral_v1 : T_holo_annulus_cauchy_integral := by
  unfold T_holo_annulus_cauchy_integral
  intro g R1 R2 ζ h1 hζ1 hζ2 hg
  have hR2 : 0 < R2 := h1.trans (hζ1.trans hζ2)
  have hopen : IsOpen {z : ℂ | R1 < ‖z‖ ∧ ‖z‖ < R2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : {z : ℂ | R1 < ‖z‖ ∧ ‖z‖ < R2} ⊆ {z : ℂ | R1 ≤ ‖z‖ ∧ ‖z‖ ≤ R2} :=
    fun z hz => show R1 ≤ ‖z‖ ∧ ‖z‖ ≤ R2 from ⟨hz.1.le, hz.2.le⟩
  have hdA : ∀ z : ℂ, R1 < ‖z‖ → ‖z‖ < R2 → DifferentiableAt ℂ g z := fun z a b =>
    hg.differentiableAt (Filter.mem_of_superset
      (hopen.mem_nhds (show R1 < ‖z‖ ∧ ‖z‖ < R2 from ⟨a, b⟩)) hsub)
  have hcont : ContinuousOn (dslope g ζ) (Metric.closedBall (0 : ℂ) R2 \ Metric.ball 0 R1) := by
    have hnhds : {z : ℂ | R1 ≤ ‖z‖ ∧ ‖z‖ ≤ R2} ∈ nhds ζ :=
      Filter.mem_of_superset (hopen.mem_nhds (show R1 < ‖ζ‖ ∧ ‖ζ‖ < R2 from ⟨hζ1, hζ2⟩)) hsub
    refine ((continuousOn_dslope hnhds).2 ⟨hg.continuousOn, hdA ζ hζ1 hζ2⟩).mono ?_
    intro z hz
    exact show R1 ≤ ‖z‖ ∧ ‖z‖ ≤ R2 from
      ⟨not_lt.1 (fun h => hz.2 (mem_ball_zero_iff.2 h)), mem_closedBall_zero_iff.1 hz.1⟩
  have heq := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable h1
    (hζ1.trans hζ2).le (Set.countable_singleton ζ) hcont (fun z hz => by
      have hne : z ≠ ζ := fun h => hz.2 (Set.mem_singleton_iff.2 h)
      exact (differentiableAt_dslope_of_ne hne).2 (hdA z
        (not_le.1 (fun h => hz.1.2 (mem_closedBall_zero_iff.2 h))) (mem_ball_zero_iff.1 hz.1.1)))
  have hsph : ∀ R : ℝ, R1 ≤ R → R ≤ R2 → ContinuousOn g (Metric.sphere 0 R) := fun _ a b =>
    hg.continuousOn.mono (fun z hz => show R1 ≤ ‖z‖ ∧ ‖z‖ ≤ R2 by
      rw [mem_sphere_zero_iff_norm.1 hz]
      exact ⟨a, b⟩)
  have hne1 : ∀ z ∈ Metric.closedBall (0 : ℂ) R1, z - ζ ≠ 0 := by
    intro z hz h
    have hz' := mem_closedBall_zero_iff.1 hz
    rw [sub_eq_zero.1 h] at hz'
    linarith
  have i1 : circleIntegral (fun z : ℂ => (z - ζ)⁻¹) 0 R1 = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable h1.le Set.countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hne1)
      (fun z hz => (differentiableAt_id.sub_const ζ).inv
        (hne1 z (Metric.ball_subset_closedBall hz.1)))
  have i2 : circleIntegral (fun z : ℂ => (z - ζ)⁻¹) 0 R2 = 2 * Real.pi * Complex.I :=
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 hζ2)
  rw [S_holo_annulus_cauchy_integral_v1.split g ζ R2 hR2 (ne_of_lt hζ2)
      (hsph R2 (hζ1.trans hζ2).le le_rfl),
    S_holo_annulus_cauchy_integral_v1.split g ζ R1 h1 (ne_of_gt hζ1)
      (hsph R1 le_rfl (hζ1.trans hζ2).le), i1, i2] at heq
  linear_combination heq

end ProjectiveTwistorEinsteinGerms.Cards
