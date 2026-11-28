module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1

/-!
# Theorem 6.3 Helper H1: Explicit Two-Sided Moser and Evaluation Inverses

Extracts the explicit two-sided Moser inverses (`M_i⁻¹ ∘ M_i = id` on `B.D.chart i`,
`M_i ∘ M_i⁻¹ = id` on a uniform open neighborhood `V i ⊇ StoredSkyCore (.moser i true 0)`),
Moser multiplier inverses, two-sided four-point evaluation inverses (`E_4 ∘ E_4⁻¹ = id` on
`ball 0 B.D.pointRadius`, `E_4⁻¹ ∘ E_4 = id` on a uniform ball `ball 0 rE`), and density inverses
from `IsLaunchAnalyticNormalization P a W B` across `a.retained × closedBall 0 B.Tc`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 (L1240–1242, L1266), §6.3 (L1290, L1305).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- Two-sided Moser, Moser-multiplier, evaluation, and density inverses for an analytic
normalization `B` across `‖ε‖ ≤ B.Tc`. -/
def T_6_3_two_sided_inverses_v1 : Prop :=
  ∀ (k : ℕ) (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationInput a →
    IsLaunchAnalyticNormalization P a W B →
    (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i, ∀ z ∈ B.D.chart i,
      storedMoser (B.Y p ε) i true (storedMoser (B.Y p ε) i false z) = z ∧
      B.Y p ε (.moserMultiplier i false) z * B.Y p ε (.moserMultiplier i true) z = 1 ∧
      B.Y p ε (.moserMultiplier i true) z * B.Y p ε (.moserMultiplier i false) z = 1) ∧
    (∃ V : K5Chart → Set P9Pt,
      (∀ i, IsOpen (V i) ∧ StoredSkyCore (.moser i true 0) ⊆ V i ∧
        ∀ q : Fin 5, V i ⊆ B.D.core (.moser i true q)) ∧
      ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i, ∀ w ∈ V i,
        storedMoser (B.Y p ε) i true w ∈ B.D.chart i ∧
        storedMoser (B.Y p ε) i false (storedMoser (B.Y p ε) i true w) = w) ∧
    (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      ∀ x ∈ Metric.ball (0 : MPt) B.D.pointRadius,
        storedEval (B.Y p ε) false (storedEval (B.Y p ε) true x) = x ∧
        B.Y p ε (.density false) x * B.Y p ε (.density true) x = 1 ∧
        B.Y p ε (.density true) x * B.Y p ε (.density false) x = 1) ∧
    (∃ rE : ℝ, 0 < rE ∧ rE ≤ B.D.pointRadius ∧
      ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x ∈ Metric.ball (0 : MPt) rE,
        storedEval (B.Y p ε) false x ∈ Metric.ball (0 : MPt) B.D.pointRadius ∧
        storedEval (B.Y p ε) true (storedEval (B.Y p ε) false x) = x)

end ProjectiveTwistorEinsteinGerms.Cards

end
