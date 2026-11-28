module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_iterated_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_fiber_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_annulus_cauchy_integral
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Points with `‖x‖ ≤ r` and `1/s ≤ |z| ≤ s` lie in the overlap. -/
theorem S_3_1_cech_iterated_cauchy_v1.mem (δ ρ r s : ℝ) (hs : 1 < s) (hsρ : s < ρ) (hr : 0 < r)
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

/-- The coefficient functional with `n = a = 0`. -/
theorem S_3_1_cech_iterated_cauchy_v1.coeff00 (r t : ℝ) (h : ℤ) (G : CechPt → ℂ) :
    cechCoeff r t 0 0 h G = ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ 3 * circleIntegral (fun z : ℂ =>
      circleIntegral (fun w1 : ℂ => circleIntegral (fun w0 : ℂ =>
        w0⁻¹ * w1⁻¹ * z ^ (-h - 1) * G (![w0, w1], z)) 0 r) 0 r) 0 t := by
  unfold cechCoeff
  rw [show (-((0 - 0 : ℕ) : ℤ) - 1) = -1 by norm_num]
  simp only [zpow_neg_one]

theorem S_3_1_cech_iterated_cauchy_v1.inv3 (X : ℂ) (hX : X ≠ 0) : X⁻¹ ^ 3 * X ^ 2 = X⁻¹ := by
  have h3 : X⁻¹ ^ 3 = X⁻¹ ^ 2 * X⁻¹ := by ring
  rw [h3, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hX, one_pow, one_mul]

theorem S_3_1_cech_iterated_cauchy_v1 (hfib : T_3_1_cech_fiber_cauchy)
    (hann : T_holo_annulus_cauchy_integral) : T_3_1_cech_iterated_cauchy := by
  unfold T_3_1_cech_iterated_cauchy
  intro F δ ρ r s hs hsρ hr hrs hF p hp hp1 hp2
  have hfib' := hfib
  unfold T_3_1_cech_fiber_cauchy at hfib'
  have hann' := hann
  unfold T_holo_annulus_cauchy_integral at hann'
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsi : s⁻¹ ≤ s := (inv_lt_one_of_one_lt₀ hs).le.trans hs.le
  have hC : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have eO : ∀ z ∈ Metric.sphere (0 : ℂ) s,
      circleIntegral (fun w1 : ℂ => circleIntegral (fun w0 : ℂ =>
        w0⁻¹ * w1⁻¹ * z ^ (-(0 : ℤ) - 1) * ((1 - p.1 0 / (![w0, w1], z).1 0)⁻¹ *
          ((1 - p.1 1 / (![w0, w1], z).1 1)⁻¹ *
            ((1 - p.2 / (![w0, w1], z).2)⁻¹ * F (![w0, w1], z))))) 0 r) 0 r =
        (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * ((z - p.2)⁻¹ * F (p.1, z)) := by
    intro z hz
    have hzn : ‖z‖ = s := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z ≠ 0 := Metric.ne_of_mem_sphere hz hs0.ne'
    refine (hfib' F δ ρ r s hs hsρ hr hrs hF p.1 z (z ^ (-(0 : ℤ) - 1)) (1 - p.2 / z)⁻¹ hp
      (by rw [hzn]; exact hsi) hzn.le).trans ?_
    rw [show (-(0 : ℤ) - 1) = -1 by norm_num, zpow_neg_one, ← mul_assoc z⁻¹, ← mul_inv, mul_sub,
      mul_one, mul_div_cancel₀ p.2 hz0]
  have eI : ∀ z ∈ Metric.sphere (0 : ℂ) s⁻¹,
      circleIntegral (fun w1 : ℂ => circleIntegral (fun w0 : ℂ =>
        w0⁻¹ * w1⁻¹ * z ^ (-(-1 : ℤ) - 1) * ((1 - p.1 0 / (![w0, w1], z).1 0)⁻¹ *
          ((1 - p.1 1 / (![w0, w1], z).1 1)⁻¹ *
            ((p.2 - (![w0, w1], z).2)⁻¹ * F (![w0, w1], z))))) 0 r) 0 r =
        (2 * (Real.pi : ℂ) * Complex.I) ^ 2 * ((p.2 - z)⁻¹ * F (p.1, z)) := by
    intro z hz
    have hzn : ‖z‖ = s⁻¹ := mem_sphere_zero_iff_norm.1 hz
    refine (hfib' F δ ρ r s hs hsρ hr hrs hF p.1 z (z ^ (-(-1 : ℤ) - 1)) (p.2 - z)⁻¹ hp
      hzn.ge (by rw [hzn]; exact hsi)).trans ?_
    rw [show (-(-1 : ℤ) - 1) = 0 by norm_num, zpow_zero, one_mul]
  have hg : DifferentiableOn ℂ (fun z : ℂ => F (p.1, z)) {z : ℂ | s⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ s} :=
    hF.comp ((differentiable_const p.1).prodMk differentiable_id).differentiableOn
      (fun z hz => S_3_1_cech_iterated_cauchy_v1.mem δ ρ r s hs hsρ hr hrs p.1 z hp.le hz.1 hz.2)
  have hA : circleIntegral (fun z : ℂ => (z - p.2)⁻¹ * F (p.1, z)) 0 s -
      circleIntegral (fun z : ℂ => (z - p.2)⁻¹ * F (p.1, z)) 0 s⁻¹ =
      2 * Real.pi * Complex.I * F (p.1, p.2) :=
    hann' (fun z : ℂ => F (p.1, z)) s⁻¹ s p.2 (inv_pos.2 hs0) hp1 hp2 hg
  have hneg : circleIntegral (fun z : ℂ => (p.2 - z)⁻¹ * F (p.1, z)) 0 s⁻¹ =
      -1 * circleIntegral (fun z : ℂ => (z - p.2)⁻¹ * F (p.1, z)) 0 s⁻¹ := by
    rw [← circleIntegral.integral_const_mul]
    congr 1
    funext z
    rw [← neg_sub z p.2, inv_neg]
    ring
  rw [S_3_1_cech_iterated_cauchy_v1.coeff00, S_3_1_cech_iterated_cauchy_v1.coeff00,
    circleIntegral.integral_congr hs0.le eO,
    circleIntegral.integral_congr (inv_pos.2 hs0).le eI,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    ← mul_assoc, ← mul_assoc, S_3_1_cech_iterated_cauchy_v1.inv3 _ hC, hneg]
  calc _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (circleIntegral (fun z : ℂ => (z - p.2)⁻¹ * F (p.1, z)) 0 s -
          circleIntegral (fun z : ℂ => (z - p.2)⁻¹ * F (p.1, z)) 0 s⁻¹) := by ring
    _ = F p := by rw [hA, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]

end ProjectiveTwistorEinsteinGerms.Cards
