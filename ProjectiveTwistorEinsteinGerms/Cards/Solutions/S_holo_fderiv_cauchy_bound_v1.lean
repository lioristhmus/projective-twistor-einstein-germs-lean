module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Directional Cauchy estimate: for `0 < s < R` and `v ≠ 0`,
`‖f'(x) v‖ * s ≤ C * ‖v‖`, from the one-variable estimate on the disc of radius `s / ‖v‖`
for `z ↦ f (x + z • v)`. -/
theorem S_holo_fderiv_cauchy_bound_v1.dir {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : E → ℂ) (x : E) (R C s : ℝ) (hs : 0 < s) (hsR : s < R)
    (hf : DifferentiableOn ℂ f (Metric.ball x R)) (hC : ∀ y ∈ Metric.ball x R, ‖f y‖ ≤ C)
    (v : E) (hv : ‖v‖ ≠ 0) :
    ‖fderiv ℂ f x v‖ * s ≤ C * ‖v‖ := by
  have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hr0 : 0 < s / ‖v‖ := div_pos hs hvpos
  have hgd : ∀ z : ℂ, HasDerivAt (fun w : ℂ => x + w • v) ((1 : ℂ) • v) z := fun z =>
    ((hasDerivAt_id' z).smul_const v).const_add x
  have hmaps : Set.MapsTo (fun w : ℂ => x + w • v) (Metric.closedBall 0 (s / ‖v‖))
      (Metric.ball x R) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖z‖ * ‖v‖ ≤ s / ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg v)
      _ = s := div_mul_cancel₀ s hv
      _ < R := hsR
  have hdiff : DifferentiableOn ℂ (f ∘ fun w : ℂ => x + w • v)
      (Metric.closedBall 0 (s / ‖v‖)) :=
    hf.comp (fun z _ => (hgd z).differentiableAt.differentiableWithinAt) hmaps
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
    (hdiff.diffContOnCl_ball subset_rfl)
    (fun z hz => hC _ (hmaps (Metric.sphere_subset_closedBall hz)))
  have hfx : HasFDerivAt f (fderiv ℂ f x) x :=
    (hf.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hs.trans hsR)))).hasFDerivAt
  have hder : deriv (f ∘ fun w : ℂ => x + w • v) 0 = fderiv ℂ f x v := by
    rw [(hfx.comp_hasDerivAt_of_eq (0 : ℂ) (hgd 0) (by simp)).deriv, one_smul]
  rw [hder, le_div_iff₀ hr0] at hb
  calc ‖fderiv ℂ f x v‖ * s = ‖fderiv ℂ f x v‖ * (s / ‖v‖) * ‖v‖ := by
        rw [mul_assoc, div_mul_cancel₀ s hv]
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg v)

theorem S_holo_fderiv_cauchy_bound_v1 : T_holo_fderiv_cauchy_bound := by
  unfold T_holo_fderiv_cauchy_bound
  intro E _ _ f x R C hR hf hC
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (Metric.mem_ball_self hR))
  refine ContinuousLinearMap.opNorm_le_bound' _ (div_nonneg hC0 hR.le) fun v hv => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hR]
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  rcases le_or_gt a 0 with h0 | h0
  · exact h0.trans (mul_nonneg hC0 (norm_nonneg v))
  have hL : 0 < ‖fderiv ℂ f x v‖ := by
    by_contra hn
    have h' : ‖fderiv ℂ f x v‖ = 0 := le_antisymm (not_lt.1 hn) (norm_nonneg _)
    rw [h', zero_mul] at ha
    exact lt_irrefl _ (h0.trans ha)
  have hsR : a / ‖fderiv ℂ f x v‖ < R := by
    rw [div_lt_iff₀ hL, mul_comm]
    exact ha
  have key := S_holo_fderiv_cauchy_bound_v1.dir f x R C (a / ‖fderiv ℂ f x v‖)
    (div_pos h0 hL) hsR hf hC v hv
  rwa [mul_div_cancel₀ a hL.ne'] at key

end ProjectiveTwistorEinsteinGerms.Cards
