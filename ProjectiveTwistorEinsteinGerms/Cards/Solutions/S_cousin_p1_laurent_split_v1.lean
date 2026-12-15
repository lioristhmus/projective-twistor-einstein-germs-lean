module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_annulus_cauchy_integral
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_laurent_split
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set Metric

/-- The inner Cauchy integral: `∮_{r₁} u^{k+1} t^k (1 - t u)⁻¹ g(t) dt = -∮_{r₁} (t - ζ)⁻¹ g(t) dt`
for `u = ζ⁻¹`, when `∮_{r₁} t^j g = 0` for `j < k`. -/
theorem S_cousin_p1_laurent_split_v1.inner (g : ℂ → ℂ) (ζ : ℂ) (r₁ : ℝ) (hr₁ : 0 < r₁)
    (hζ : r₁ < ‖ζ‖) (hg : ContinuousOn g (sphere (0 : ℂ) r₁)) (k : ℕ)
    (hv : ∀ j : ℕ, j < k → (∮ t in C(0, r₁), t ^ j * g t) = 0) :
    (∮ t in C(0, r₁), ζ⁻¹ ^ (k + 1) * (t ^ k * ((1 - t * ζ⁻¹)⁻¹ * g t))) =
      -∮ t in C(0, r₁), (t - ζ)⁻¹ * g t := by
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; linarith
  have hne : ∀ t ∈ sphere (0 : ℂ) r₁, 1 - t * ζ⁻¹ ≠ 0 := by
    intro t ht h
    have h1 : t * ζ⁻¹ = 1 := by linear_combination -h
    have h2 : ‖t‖ = ‖ζ‖ := by
      have := congrArg norm h1
      rw [norm_mul, norm_inv, norm_one, ← div_eq_mul_inv,
        div_eq_one_iff_eq (norm_pos_iff.2 hζ0).ne'] at this
      exact this
    rw [mem_sphere_zero_iff_norm] at ht
    linarith
  have hcw : ContinuousOn (fun t : ℂ => (1 - t * ζ⁻¹)⁻¹) (sphere (0 : ℂ) r₁) :=
    (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).inv₀ hne
  induction k with
  | zero =>
    have e : EqOn (fun t => ζ⁻¹ ^ (0 + 1) * (t ^ 0 * ((1 - t * ζ⁻¹)⁻¹ * g t)))
        (fun t => (-1 : ℂ) * ((t - ζ)⁻¹ * g t)) (sphere (0 : ℂ) r₁) := by
      intro t _
      show ζ⁻¹ ^ (0 + 1) * (t ^ 0 * ((1 - t * ζ⁻¹)⁻¹ * g t)) = (-1 : ℂ) * ((t - ζ)⁻¹ * g t)
      have hkey : t - ζ = -ζ * (1 - t * ζ⁻¹) := by
        linear_combination (-t) * mul_inv_cancel₀ hζ0
      rw [hkey, mul_inv, inv_neg]
      ring
    rw [circleIntegral.integral_congr hr₁.le e, circleIntegral.integral_const_mul, neg_one_mul]
  | succ k ih =>
    have ih' := ih (fun j hj => hv j (Nat.lt_succ_of_lt hj))
    have e : EqOn (fun t => ζ⁻¹ ^ (k + 1 + 1) * (t ^ (k + 1) * ((1 - t * ζ⁻¹)⁻¹ * g t)))
        (fun t => ζ⁻¹ ^ (k + 1) * (t ^ k * ((1 - t * ζ⁻¹)⁻¹ * g t)) -
          ζ⁻¹ ^ (k + 1) * (t ^ k * g t)) (sphere (0 : ℂ) r₁) := by
      intro t ht
      have hw : (1 - t * ζ⁻¹) * (1 - t * ζ⁻¹)⁻¹ = 1 := mul_inv_cancel₀ (hne t ht)
      show ζ⁻¹ ^ (k + 1 + 1) * (t ^ (k + 1) * ((1 - t * ζ⁻¹)⁻¹ * g t)) =
        ζ⁻¹ ^ (k + 1) * (t ^ k * ((1 - t * ζ⁻¹)⁻¹ * g t)) - ζ⁻¹ ^ (k + 1) * (t ^ k * g t)
      linear_combination (-(ζ⁻¹ ^ (k + 1) * t ^ k * g t)) * hw
    have i1 : CircleIntegrable (fun t => ζ⁻¹ ^ (k + 1) * (t ^ k * ((1 - t * ζ⁻¹)⁻¹ * g t)))
        0 r₁ :=
      (continuousOn_const.mul ((continuousOn_id.pow k).mul (hcw.mul hg))).circleIntegrable
        hr₁.le
    have i2 : CircleIntegrable (fun t => ζ⁻¹ ^ (k + 1) * (t ^ k * g t)) 0 r₁ :=
      (continuousOn_const.mul ((continuousOn_id.pow k).mul hg)).circleIntegrable hr₁.le
    rw [circleIntegral.integral_congr hr₁.le e, circleIntegral.integral_sub i1 i2, ih',
      circleIntegral.integral_const_mul, hv k (Nat.lt_succ_self k), mul_zero, sub_zero]


theorem S_cousin_p1_laurent_split_v1 (hA : T_holo_annulus_cauchy_integral)
    (hCI : T_holo_circle_integral_differentiable) : T_cousin_p1_laurent_split := by
  intro E _ _ _ P F n ρ₁ ρ₂ r₁ r₂ hP hρ₁ h1 h2 h3 h4 hF hv
  have hr₁ : 0 < r₁ := lt_trans hρ₁ h1
  have hr₂ : 0 < r₂ := by linarith
  set Ann : Set ℂ := {ζ : ℂ | ρ₁ < ‖ζ‖ ∧ ‖ζ‖ < ρ₂}
  have hAnn : IsOpen Ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hFc : ContinuousOn F (P ×ˢ Ann) := hF.continuousOn
  -- the slice `g = F(x, ·)` is holomorphic on the annulus
  have hslice : ∀ x ∈ P, DifferentiableOn ℂ (fun t => F (x, t)) Ann := fun x hx =>
    hF.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
      (fun t ht => ⟨hx, ht⟩)
  have inAnn : ∀ t : ℂ, r₁ ≤ ‖t‖ → ‖t‖ ≤ r₂ → t ∈ Ann := fun t ha hb =>
    ⟨by linarith, by linarith⟩
  -- the outer and inner Cauchy integrals
  refine ⟨fun p => -((2 * (Real.pi : ℂ) * I)⁻¹ *
      ∮ t in C(0, r₂), (t - p.2)⁻¹ * F (p.1, t)),
    fun p => (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∮ t in C(0, r₁), t ^ n * ((1 - t * p.2)⁻¹ * F (p.1, t)), ?_, ?_, ?_⟩
  · have hd := hCI (E × ℂ) (P ×ˢ ball (0 : ℂ) r₂) (fun p t => (t - p.2)⁻¹ * F (p.1, t)) 0 r₂
      (hP.prod isOpen_ball) ?_ ?_
    · exact (hd.const_mul _).neg
    · apply ContinuousOn.mul
      · refine (continuous_snd.sub (continuous_snd.comp continuous_fst)).continuousOn.inv₀ ?_
        intro q hq h
        have hq1 : ‖q.1.2‖ < r₂ := mem_ball_zero_iff.1 hq.1.2
        have hq2 : ‖q.2‖ = |r₂| := mem_sphere_zero_iff_norm.1 hq.2
        have e : q.2 = q.1.2 := sub_eq_zero.1 h
        rw [abs_of_pos hr₂, e] at hq2
        linarith
      · refine hFc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
          (fun q hq => ⟨hq.1.1, inAnn _ ?_ ?_⟩)
        · rw [mem_sphere_zero_iff_norm.1 hq.2, abs_of_pos hr₂]; linarith
        · exact ((mem_sphere_zero_iff_norm.1 hq.2).trans (abs_of_pos hr₂)).le
    · intro t ht
      have ht' : ‖t‖ = r₂ := by rw [mem_sphere_zero_iff_norm.1 ht, abs_of_pos hr₂]
      apply DifferentiableOn.mul
      · refine (differentiable_snd.differentiableOn.const_sub t).inv ?_
        intro p hp h
        have hp1 : ‖p.2‖ < r₂ := mem_ball_zero_iff.1 hp.2
        rw [← sub_eq_zero.1 h, ht'] at hp1
        exact lt_irrefl _ hp1
      · exact hF.comp (differentiable_fst.prodMk (differentiable_const t)).differentiableOn
          (fun p hp => ⟨hp.1, inAnn _ (by linarith) (by linarith)⟩)
  · have hd := hCI (E × ℂ) (P ×ˢ ball (0 : ℂ) r₁⁻¹)
      (fun p t => t ^ n * ((1 - t * p.2)⁻¹ * F (p.1, t))) 0 r₁ (hP.prod isOpen_ball) ?_ ?_
    · exact hd.const_mul _
    · have hne : ∀ q ∈ (P ×ˢ ball (0 : ℂ) r₁⁻¹) ×ˢ sphere (0 : ℂ) |r₁|, 1 - q.2 * q.1.2 ≠ 0 := by
        intro q hq h
        have hq1 : ‖q.1.2‖ < r₁⁻¹ := mem_ball_zero_iff.1 hq.1.2
        have hq2 : ‖q.2‖ = r₁ := by rw [mem_sphere_zero_iff_norm.1 hq.2, abs_of_pos hr₁]
        have h1' : ‖q.2 * q.1.2‖ = 1 := by
          rw [← sub_eq_zero.1 h, norm_one]
        rw [norm_mul, hq2] at h1'
        have : r₁ * ‖q.1.2‖ < r₁ * r₁⁻¹ := mul_lt_mul_of_pos_left hq1 hr₁
        rw [mul_inv_cancel₀ hr₁.ne'] at this
        linarith
      refine (continuous_snd.pow n).continuousOn.mul (ContinuousOn.mul ?_ ?_)
      · exact (continuous_const.sub (continuous_snd.mul
          (continuous_snd.comp continuous_fst))).continuousOn.inv₀ hne
      · refine hFc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
          (fun q hq => ⟨hq.1.1, inAnn _ ?_ ?_⟩)
        · exact ((mem_sphere_zero_iff_norm.1 hq.2).trans (abs_of_pos hr₁)).ge
        · rw [mem_sphere_zero_iff_norm.1 hq.2, abs_of_pos hr₁]; linarith
    · intro t ht
      have ht' : ‖t‖ = r₁ := by rw [mem_sphere_zero_iff_norm.1 ht, abs_of_pos hr₁]
      refine (differentiableOn_const _).mul (DifferentiableOn.mul ?_ ?_)
      · refine ((differentiable_snd.differentiableOn.const_mul t).const_sub 1).inv ?_
        intro p hp h
        have hp1 : ‖p.2‖ < r₁⁻¹ := mem_ball_zero_iff.1 hp.2
        have h1' : ‖t * p.2‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
        rw [norm_mul, ht'] at h1'
        have : r₁ * ‖p.2‖ < r₁ * r₁⁻¹ := mul_lt_mul_of_pos_left hp1 hr₁
        rw [mul_inv_cancel₀ hr₁.ne'] at this
        linarith
      · exact hF.comp (differentiable_fst.prodMk (differentiable_const t)).differentiableOn
          (fun p hp => ⟨hp.1, inAnn _ (by linarith) (by linarith)⟩)
  · intro x hx ζ hζ1 hζ2
    set g : ℂ → ℂ := fun t => F (x, t)
    have hgd := hslice x hx
    have hgc : ContinuousOn g (sphere (0 : ℂ) r₁) :=
      hgd.continuousOn.mono (fun t ht => inAnn t (mem_sphere_zero_iff_norm.1 ht).ge
        (by rw [mem_sphere_zero_iff_norm.1 ht]; linarith))
    -- the vanishing moments move from radius 1 to radius r₁
    have hv' : ∀ j : ℕ, j < n → (∮ t in C(0, r₁), t ^ j * g t) = 0 := by
      intro j hj
      have hrad := circleIntegral_eq_of_differentiable_on_annulus_off_countable
        (c := 0) (f := fun t => t ^ j * g t) hr₁ h2.le countable_empty ?_ ?_
      · rw [← hrad]
        exact hv x hx j hj
      · exact ((continuousOn_id.pow j).mul hgd.continuousOn).mono (fun t ht => inAnn t
          (by simpa using ht.2) (by have := mem_closedBall_zero_iff.1 ht.1; linarith))
      · intro t ht
        have hta : t ∈ Ann := ⟨by
          have := ht.1.2
          rw [mem_closedBall_zero_iff, not_le] at this
          linarith, by have := mem_ball_zero_iff.1 ht.1.1; linarith⟩
        exact ((differentiableAt_id.pow j).mul (hgd.differentiableAt (hAnn.mem_nhds hta)))
    have hin := S_cousin_p1_laurent_split_v1.inner g ζ r₁ hr₁ hζ1 hgc n hv'
    have hann := hA g r₁ r₂ ζ hr₁ hζ1 hζ2
      (hgd.mono (fun t ht => inAnn t ht.1 ht.2))
    have hconst := circleIntegral.integral_const_mul (ζ⁻¹ ^ (n + 1))
      (fun t => t ^ n * ((1 - t * ζ⁻¹)⁻¹ * g t)) 0 r₁
    have hzp : ζ ^ (-((n : ℤ) + 1)) = ζ⁻¹ ^ (n + 1) := by
      rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) from (Nat.cast_succ n).symm,
        zpow_natCast, inv_pow]
    have hc : (2 * (Real.pi : ℂ) * I)⁻¹ * (2 * (Real.pi : ℂ) * I) = 1 :=
      inv_mul_cancel₀ two_pi_I_ne_zero
    show g ζ = ζ ^ (-((n : ℤ) + 1)) * ((2 * (Real.pi : ℂ) * I)⁻¹ *
        ∮ t in C(0, r₁), t ^ n * ((1 - t * ζ⁻¹)⁻¹ * g t)) -
      -((2 * (Real.pi : ℂ) * I)⁻¹ * ∮ t in C(0, r₂), (t - ζ)⁻¹ * g t)
    rw [hzp]
    linear_combination (2 * (Real.pi : ℂ) * I)⁻¹ * hconst - (2 * (Real.pi : ℂ) * I)⁻¹ * hin -
      (2 * (Real.pi : ℂ) * I)⁻¹ * hann - g ζ * hc

end ProjectiveTwistorEinsteinGerms.Cards
