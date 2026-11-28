module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1

/-!
# Statement card: parametrized inverse and holomorphic clock family (Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1243–1275.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter
open scoped Topology

/-- Parametrized analytic inverse (`an14_paramInverse`) and holomorphic clock family
(`an18_clock`) on `Ω ×ˢ ball 0 ρ`. -/
def T_6_2_an18_clock_family : Prop :=
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {Ω : Set E}, IsOpen Ω → ∀ {ρ : ℝ}, 0 < ρ → ∀ (u : E × ℂ → ℂ) (h : E → ℂ → ℂ),
      AnalyticOnNhd ℂ u (Ω ×ˢ ball (0 : ℂ) ρ) →
      (∀ p ∈ Ω, u (p, 0) = 0) →
      (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun s => u (p, s)) (h p t) t) →
      (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h p t - 1‖ ≤ 1 / 2) →
      ∃ T : E × ℂ → ℂ, AnalyticOnNhd ℂ T (Ω ×ˢ ball (0 : ℂ) (ρ / 2)) ∧
        (∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2),
          T (p, w) ∈ ball (0 : ℂ) ρ ∧ u (p, T (p, w)) = w) ∧
        (∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2), ∀ t ∈ ball (0 : ℂ) ρ,
          u (p, t) = w → t = T (p, w)) ∧
        (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) (ρ / 3),
          u (p, t) ∈ ball (0 : ℂ) (ρ / 2) ∧ T (p, u (p, t)) = t) ∧
        ∀ p ∈ Ω, ∀ t₁ ∈ ball (0 : ℂ) ρ, ∀ t₂ ∈ ball (0 : ℂ) ρ,
          ‖t₁ - t₂‖ ≤ 2 * ‖u (p, t₁) - u (p, t₂)‖) ∧
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
      {Ω : Set E}, IsOpen Ω → ∀ {ρ : ℝ}, 0 < ρ → ∀ (h : E × ℂ → ℂ),
      DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρ) →
      (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h (p, t) - 1‖ ≤ 1 / 2) →
      AnalyticOnNhd ℂ (an18Clock h) (Ω ×ˢ ball (0 : ℂ) ρ) ∧
      (∀ p ∈ Ω, an18Clock h (p, 0) = 0) ∧
      (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
        HasDerivAt (fun s => an18Clock h (p, s)) (h (p, t)) t) ∧
      (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖an18Clock h (p, t)‖ ≤ 3 / 2 * ‖t‖) ∧
      ∃ T : E × ℂ → ℂ, AnalyticOnNhd ℂ T (Ω ×ˢ ball (0 : ℂ) (ρ / 2)) ∧
        (∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2),
          T (p, w) ∈ ball (0 : ℂ) ρ ∧ an18Clock h (p, T (p, w)) = w) ∧
        (∀ p ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2), ∀ t ∈ ball (0 : ℂ) ρ,
          an18Clock h (p, t) = w → t = T (p, w)) ∧
        (∀ p ∈ Ω, ∀ t ∈ ball (0 : ℂ) (ρ / 3),
          an18Clock h (p, t) ∈ ball (0 : ℂ) (ρ / 2) ∧ T (p, an18Clock h (p, t)) = t) ∧
        ∀ p ∈ Ω, ∀ t₁ ∈ ball (0 : ℂ) ρ, ∀ t₂ ∈ ball (0 : ℂ) ρ,
          ‖t₁ - t₂‖ ≤ 2 * ‖an18Clock h (p, t₁) - an18Clock h (p, t₂)‖)

end ProjectiveTwistorEinsteinGerms.Cards
