module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic

/-!
# Statement card: normalized-ray clock on the tube time disc (`an32_time_clock`, Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1243, L1271–1275.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter
open scoped Topology

/-- Normalized-ray clock properties on the tube time disc `ball 0 (2 * ‖a‖ * δ₁)`. -/
def T_6_2_an32_time_clock : Prop :=
  ∀ {Φ : ℂ → ℂ} {ρ δ₁ : ℝ} {a : ℂ}, a ≠ 0 → 0 < δ₁ → 4 * δ₁ ≤ ρ →
    (∀ t ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ Φ t) →
    (∀ t ∈ ball (0 : ℂ) ρ, ‖Φ t ^ 2 - 1‖ ≤ 1 / 2) →
    IsOpen (ball (0 : ℂ) (2 * ‖a‖ * δ₁)) ∧ Convex ℝ (ball (0 : ℂ) (2 * ‖a‖ * δ₁)) ∧
    (0 : ℂ) ∈ ball (0 : ℂ) (2 * ‖a‖ * δ₁) ∧
    an32Time Φ ρ a 0 = 0 ∧ Φ (an32Time Φ ρ a 0) ≠ 0 ∧
    Set.MapsTo (an32Time Φ ρ a) (ball (0 : ℂ) (2 * ‖a‖ * δ₁)) (ball (0 : ℂ) (4 * δ₁)) ∧
    DifferentiableOn ℂ (an32Time Φ ρ a) (ball (0 : ℂ) (2 * ‖a‖ * δ₁)) ∧
    (∀ u ∈ ball (0 : ℂ) (2 * ‖a‖ * δ₁), deriv (an32Time Φ ρ a) u ≠ 0) ∧
    (∀ u ∈ ball (0 : ℂ) (2 * ‖a‖ * δ₁),
      AnalyticAt ℂ (an32Time Φ ρ a) u ∧ AnalyticAt ℂ (fun s => Φ (an32Time Φ ρ a s)) u ∧
      Φ (an32Time Φ ρ a u) ≠ 0 ∧
      ∀ᶠ s in 𝓝 u, HasDerivAt (an32Time Φ ρ a)
        ((a * (fun s => Φ (an32Time Φ ρ a s)) s ^ 2)⁻¹) s) ∧
    (∀ t ∈ ball (0 : ℂ) (5 / 4 * δ₁),
      a * an20Clock1 (fun t => Φ t ^ 2) t ∈ ball (0 : ℂ) (2 * ‖a‖ * δ₁))

end ProjectiveTwistorEinsteinGerms.Cards
