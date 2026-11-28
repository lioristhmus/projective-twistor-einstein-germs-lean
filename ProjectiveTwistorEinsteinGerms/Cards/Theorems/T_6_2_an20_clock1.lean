module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Statement card: single-ray clock and its concrete analytic inverse (`an20_clock1`, Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1243, L1271.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- Single-ray clock `an20Clock1 f` and its concrete analytic inverse `an20ClockInv1 f ρ`
on `ball 0 (ρ / 2)` for a holomorphic rate `f` within `1/2` of `1` on `ball 0 ρ`. -/
def T_6_2_an20_clock1 : Prop :=
  ∀ {f : ℂ → ℂ} {ρ : ℝ}, 0 < ρ → DifferentiableOn ℂ f (ball (0 : ℂ) ρ) →
    (∀ t ∈ ball (0 : ℂ) ρ, ‖f t - 1‖ ≤ 1 / 2) →
    an20Clock1 f 0 = 0 ∧
    (∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (an20Clock1 f) (f t) t) ∧
    (∀ t ∈ ball (0 : ℂ) ρ, ‖an20Clock1 f t‖ ≤ 3 / 2 * ‖t‖) ∧
    AnalyticOnNhd ℂ (an20ClockInv1 f ρ) (ball (0 : ℂ) (ρ / 2)) ∧
    (∀ v ∈ ball (0 : ℂ) (ρ / 2),
      an20ClockInv1 f ρ v ∈ ball (0 : ℂ) ρ ∧ an20Clock1 f (an20ClockInv1 f ρ v) = v) ∧
    (∀ t ∈ ball (0 : ℂ) (ρ / 3),
      an20Clock1 f t ∈ ball (0 : ℂ) (ρ / 2) ∧ an20ClockInv1 f ρ (an20Clock1 f t) = t)

end ProjectiveTwistorEinsteinGerms.Cards
