module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an32_time_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

/-!
# Proof solution for `T_6_2_an32_time_clock` (Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter
open scoped Topology

private theorem s_an32_clock_sub_le (hclock : T_6_2_an20_clock1) {f : ℂ → ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖f t - 1‖ ≤ 1 / 2) :
    ∀ t ∈ ball (0 : ℂ) ρ, ‖an20Clock1 f t - t‖ ≤ 1 / 2 * ‖t‖ := by
  obtain ⟨h0, hd, -, -, -, -⟩ := hclock hρ hf hb
  intro t ht
  have hder : ∀ s ∈ ball (0 : ℂ) ρ,
      HasDerivWithinAt (fun s => an20Clock1 f s - s) (f s - 1) (ball (0 : ℂ) ρ) s :=
    fun s hs => ((hd s hs).sub (hasDerivAt_id' s)).hasDerivWithinAt
  have key := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
    (mem_ball_self hρ) ht
  simp only [h0, sub_zero] at key
  exact key

private theorem s_an32_clockInv_norm_le (hclock : T_6_2_an20_clock1)
    {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖f t - 1‖ ≤ 1 / 2) :
    ∀ v ∈ ball (0 : ℂ) (ρ / 2), ‖an20ClockInv1 f ρ v‖ ≤ 2 * ‖v‖ := by
  obtain ⟨-, -, -, -, hT, -⟩ := hclock hρ hf hb
  intro v hv
  obtain ⟨hm, he⟩ := hT v hv
  have h1 := s_an32_clock_sub_le hclock hρ hf hb _ hm
  rw [he] at h1
  have h2 : ‖an20ClockInv1 f ρ v‖ ≤ ‖v‖ + ‖v - an20ClockInv1 f ρ v‖ :=
    calc ‖an20ClockInv1 f ρ v‖ = ‖v - (v - an20ClockInv1 f ρ v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v‖ + ‖v - an20ClockInv1 f ρ v‖ := norm_sub_le _ _
  linarith

private theorem s_an32_clockInv_hasDerivAt (hclock : T_6_2_an20_clock1)
    {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖f t - 1‖ ≤ 1 / 2) :
    ∀ v ∈ ball (0 : ℂ) (ρ / 2),
      HasDerivAt (an20ClockInv1 f ρ) (f (an20ClockInv1 f ρ v))⁻¹ v := by
  obtain ⟨-, hd, -, hA, hT, -⟩ := hclock hρ hf hb
  intro v hv
  have hinvd : HasDerivAt (an20ClockInv1 f ρ) (deriv (an20ClockInv1 f ρ) v) v :=
    (hA v hv).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun w => an20Clock1 f (an20ClockInv1 f ρ w))
      (f (an20ClockInv1 f ρ v) * deriv (an20ClockInv1 f ρ) v) v :=
    (hd _ (hT v hv).1).comp v hinvd
  have hid : HasDerivAt (fun w => an20Clock1 f (an20ClockInv1 f ρ w)) 1 v := by
    have hev : (fun w => an20Clock1 f (an20ClockInv1 f ρ w)) =ᶠ[𝓝 v] fun w => w := by
      filter_upwards [isOpen_ball.mem_nhds hv] with w hw
      exact (hT w hw).2
    exact (hasDerivAt_id' v).congr_of_eventuallyEq hev
  have hone : f (an20ClockInv1 f ρ v) * deriv (an20ClockInv1 f ρ) v = 1 := hcomp.unique hid
  rw [eq_inv_of_mul_eq_one_right hone] at hinvd
  exact hinvd

/-- Proof of `T_6_2_an32_time_clock` from `T_6_2_an20_clock1`. -/
theorem S_6_2_an32_time_clock_v1 (hclock : T_6_2_an20_clock1) : T_6_2_an32_time_clock := by
  intro Φ ρ δ₁ a ha hδ h4 hΦ hb
  have hρ : 0 < ρ := by linarith
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hf : DifferentiableOn ℂ (fun t => Φ t ^ 2) (ball (0 : ℂ) ρ) :=
    fun t ht => ((hΦ t ht).differentiableAt.pow 2).differentiableWithinAt
  obtain ⟨hu0, _, hbound, hA, hT, hTu⟩ := hclock hρ hf hb
  have hne : ∀ t ∈ ball (0 : ℂ) ρ, Φ t ≠ 0 := by
    intro t ht h0
    have h1 := hb t ht
    rw [h0] at h1
    norm_num at h1
  have hsa : ∀ s ∈ ball (0 : ℂ) (2 * ‖a‖ * δ₁), ‖s / a‖ < 2 * δ₁ := by
    intro s hs
    rw [norm_div, div_lt_iff₀ hapos]
    have := mem_ball_zero_iff.mp hs
    linarith
  have hsa' : ∀ s ∈ ball (0 : ℂ) (2 * ‖a‖ * δ₁), s / a ∈ ball (0 : ℂ) (ρ / 2) := by
    intro s hs
    rw [mem_ball_zero_iff]
    have := hsa s hs
    linarith
  have htρ : ∀ s ∈ ball (0 : ℂ) (2 * ‖a‖ * δ₁), an32Time Φ ρ a s ∈ ball (0 : ℂ) ρ :=
    fun s hs => (hT _ (hsa' s hs)).1
  have hU0 : (0 : ℂ) ∈ ball (0 : ℂ) (2 * ‖a‖ * δ₁) :=
    mem_ball_self (mul_pos (mul_pos two_pos hapos) hδ)
  have ht0 : an32Time Φ ρ a 0 = 0 := by
    have h := (hTu 0 (mem_ball_self (by linarith))).2
    rw [hu0] at h
    show an20ClockInv1 (fun t => Φ t ^ 2) ρ (0 / a) = 0
    rw [zero_div]
    exact h
  have hderiv : ∀ s ∈ ball (0 : ℂ) (2 * ‖a‖ * δ₁), HasDerivAt (an32Time Φ ρ a)
      ((a * (fun s => Φ (an32Time Φ ρ a s)) s ^ 2)⁻¹) s := by
    intro s hs
    have hI := s_an32_clockInv_hasDerivAt hclock hρ hf hb (s / a) (hsa' s hs)
    have hdiv : HasDerivAt (fun x : ℂ => x / a) (1 / a) s := (hasDerivAt_id' s).div_const a
    have hc : HasDerivAt (an32Time Φ ρ a)
        (((fun t => Φ t ^ 2) (an20ClockInv1 (fun t => Φ t ^ 2) ρ (s / a)))⁻¹ * (1 / a)) s :=
      hI.comp s hdiv
    refine hc.congr_deriv ?_
    show (Φ (an32Time Φ ρ a s) ^ 2)⁻¹ * (1 / a) = (a * Φ (an32Time Φ ρ a s) ^ 2)⁻¹
    ring
  have hanal : ∀ u ∈ ball (0 : ℂ) (2 * ‖a‖ * δ₁), AnalyticAt ℂ (an32Time Φ ρ a) u := by
    intro u hu
    have hlin : AnalyticAt ℂ (fun s : ℂ => s / a) u := analyticAt_id.div analyticAt_const ha
    exact AnalyticAt.comp_of_eq (hA (u / a) (hsa' u hu)) hlin rfl
  refine ⟨isOpen_ball, convex_ball _ _, hU0, ht0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht0]
    exact hne 0 (mem_ball_self hρ)
  · intro s hs
    rw [mem_ball_zero_iff]
    have h1 := s_an32_clockInv_norm_le hclock hρ hf hb (s / a) (hsa' s hs)
    have h2 := hsa s hs
    show ‖an20ClockInv1 (fun t => Φ t ^ 2) ρ (s / a)‖ < 4 * δ₁
    linarith
  · intro u hu
    exact (hderiv u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [(hderiv u hu).deriv]
    exact inv_ne_zero (mul_ne_zero ha (pow_ne_zero 2 (hne _ (htρ u hu))))
  · intro u hu
    refine ⟨hanal u hu, AnalyticAt.comp_of_eq (hΦ _ (htρ u hu)) (hanal u hu) rfl,
      hne _ (htρ u hu), ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hu] with s hs
    exact hderiv s hs
  · intro t ht
    have htρ' : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff] at ht ⊢
      linarith
    have h1 := hbound t htρ'
    have h2 := mem_ball_zero_iff.mp ht
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖a‖ * ‖an20Clock1 (fun t => Φ t ^ 2) t‖ ≤ ‖a‖ * (3 / 2 * ‖t‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ < ‖a‖ * (2 * δ₁) := mul_lt_mul_of_pos_left (by linarith) hapos
      _ = 2 * ‖a‖ * δ₁ := by ring

end ProjectiveTwistorEinsteinGerms.Cards
