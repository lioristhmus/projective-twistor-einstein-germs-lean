module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_fiber_cauchy
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Points with `‖x‖ ≤ r` and `1/s ≤ |z| ≤ s` lie in the overlap. -/
theorem S_3_1_cech_fiber_cauchy_v1.mem (δ ρ r s : ℝ) (hs : 1 < s) (hsρ : s < ρ) (hr : 0 < r)
    (hrs : r * s < δ) (x : CechFiber) (z : ℂ) (hx : ‖x‖ ≤ r) (hz1 : s⁻¹ ≤ ‖z‖)
    (hz2 : ‖z‖ ≤ s) : (x, z) ∈ cechOverlapDomain δ ρ := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (inv_pos.2 hs0) hz1
  have hzinv : ‖z‖⁻¹ ≤ s := inv_le_of_inv_le₀ hs0 hz1
  have hrδ : r < δ := lt_of_le_of_lt (le_mul_of_one_le_right hr.le hs.le) hrs
  show (‖x‖ < δ ∧ ‖z‖ < ρ) ∧ z ≠ 0 ∧ (‖(fun i => x i / z)‖ < δ ∧ ‖z⁻¹‖ < ρ)
  refine ⟨⟨lt_of_le_of_lt hx hrδ, lt_of_le_of_lt hz2 hsρ⟩, norm_pos_iff.1 hz0,
    (pi_norm_lt_iff (hr.trans hrδ)).2 (fun i => ?_), ?_⟩
  · show ‖x i / z‖ < δ
    rw [norm_div, div_eq_mul_inv]
    calc ‖x i‖ * ‖z‖⁻¹ ≤ r * s :=
          mul_le_mul (le_trans (norm_le_pi_norm x i) hx) hzinv (inv_nonneg.2 hz0.le) hr.le
      _ < δ := hrs
  · rw [norm_inv]
    exact lt_of_le_of_lt hzinv hsρ

/-- Cauchy formula on a disc, in the kernel form `w⁻¹ (1 - y/w)⁻¹`. -/
theorem S_3_1_cech_fiber_cauchy_v1.disc (g : ℂ → ℂ) (R : ℝ) (y : ℂ) (hy : ‖y‖ < R)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 R)) :
    circleIntegral (fun w : ℂ => w⁻¹ * ((1 - y / w)⁻¹ * g w)) 0 R =
      2 * Real.pi * Complex.I * g y := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg y) hy
  have H := hg.circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hy)
  simp only [smul_eq_mul] at H
  rw [← H]
  refine circleIntegral.integral_congr hR.le (fun w hw => ?_)
  have hw0 : w ≠ 0 := Metric.ne_of_mem_sphere hw hR.ne'
  show w⁻¹ * ((1 - y / w)⁻¹ * g w) = (w - y)⁻¹ * g w
  rw [← mul_assoc, ← mul_inv, mul_sub, mul_one, mul_div_cancel₀ y hw0]

theorem S_3_1_cech_fiber_cauchy_v1 : T_3_1_cech_fiber_cauchy := by
  unfold T_3_1_cech_fiber_cauchy
  intro F δ ρ r s hs hsρ hr hrs hF x z c d hx hz1 hz2
  have hx0 : ‖x 0‖ < r := lt_of_le_of_lt (norm_le_pi_norm x 0) hx
  have hx1 : ‖x 1‖ < r := lt_of_le_of_lt (norm_le_pi_norm x 1) hx
  have hmem : ∀ w0 w1 : ℂ, ‖w0‖ ≤ r → ‖w1‖ ≤ r → ((![w0, w1] : CechFiber), z) ∈
      cechOverlapDomain δ ρ := fun _ _ h0 h1 =>
    S_3_1_cech_fiber_cauchy_v1.mem δ ρ r s hs hsρ hr hrs _ z
      ((pi_norm_le_iff_of_nonneg hr.le).2 (Fin.forall_fin_two.2 ⟨h0, h1⟩)) hz1 hz2
  have d0 : ∀ w1 : ℂ, ‖w1‖ ≤ r →
      DifferentiableOn ℂ (fun w0 : ℂ => F (![w0, w1], z)) (Metric.closedBall 0 r) := by
    intro w1 h1
    have hm : Differentiable ℂ (fun w0 : ℂ => ((![w0, w1] : CechFiber), z)) :=
      (differentiable_pi.2 (Fin.forall_fin_two.2
        ⟨differentiable_id, differentiable_const w1⟩)).prodMk (differentiable_const z)
    exact hF.comp hm.differentiableOn
      (fun w0 hw0 => hmem w0 w1 (mem_closedBall_zero_iff.1 hw0) h1)
  have d1 : DifferentiableOn ℂ (fun w1 : ℂ => F (![x 0, w1], z)) (Metric.closedBall 0 r) := by
    have hm : Differentiable ℂ (fun w1 : ℂ => ((![x 0, w1] : CechFiber), z)) :=
      (differentiable_pi.2 (Fin.forall_fin_two.2
        ⟨differentiable_const (x 0), differentiable_id⟩)).prodMk (differentiable_const z)
    exact hF.comp hm.differentiableOn
      (fun w1 hw1 => hmem (x 0) w1 hx0.le (mem_closedBall_zero_iff.1 hw1))
  have inner : ∀ w1 ∈ Metric.sphere (0 : ℂ) r,
      circleIntegral (fun w0 : ℂ => w0⁻¹ * w1⁻¹ * c *
          ((1 - x 0 / w0)⁻¹ * ((1 - x 1 / w1)⁻¹ * (d * F (![w0, w1], z))))) 0 r =
        2 * Real.pi * Complex.I *
          (w1⁻¹ * ((1 - x 1 / w1)⁻¹ * (c * d * F (![x 0, w1], z)))) := by
    intro w1 hw1
    have h1 : ‖w1‖ ≤ r := (mem_sphere_zero_iff_norm.1 hw1).le
    have e : (fun w0 : ℂ => w0⁻¹ * w1⁻¹ * c *
          ((1 - x 0 / w0)⁻¹ * ((1 - x 1 / w1)⁻¹ * (d * F (![w0, w1], z))))) =
        fun w0 : ℂ => (w1⁻¹ * (1 - x 1 / w1)⁻¹ * c * d) *
          (w0⁻¹ * ((1 - x 0 / w0)⁻¹ * F (![w0, w1], z))) := by
      funext w0
      ring
    have hd : circleIntegral (fun w0 : ℂ => w0⁻¹ * ((1 - x 0 / w0)⁻¹ * F (![w0, w1], z))) 0 r =
        2 * Real.pi * Complex.I * F (![x 0, w1], z) :=
      S_3_1_cech_fiber_cauchy_v1.disc (fun w0 : ℂ => F (![w0, w1], z)) r (x 0) hx0 (d0 w1 h1)
    rw [e, circleIntegral.integral_const_mul, hd]
    ring
  have hd1 : circleIntegral (fun w1 : ℂ =>
        w1⁻¹ * ((1 - x 1 / w1)⁻¹ * (c * d * F (![x 0, w1], z)))) 0 r =
      2 * Real.pi * Complex.I * (c * d * F (![x 0, x 1], z)) :=
    S_3_1_cech_fiber_cauchy_v1.disc (fun w1 : ℂ => c * d * F (![x 0, w1], z)) r (x 1) hx1
      ((differentiableOn_const (c * d)).mul d1)
  have hxx : (![x 0, x 1] : CechFiber) = x := by
    funext i
    fin_cases i <;> rfl
  rw [circleIntegral.integral_congr hr.le inner, circleIntegral.integral_const_mul, hd1, hxx]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
