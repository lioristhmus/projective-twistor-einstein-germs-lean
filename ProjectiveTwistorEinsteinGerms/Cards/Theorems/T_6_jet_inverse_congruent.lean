module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Inverse maps with an `ε`-parameter: let `G₁, G₂ : ℂ × S → S` differ by at most
`C |ε|^{N+1}` on `D`, let `G₂(ε, ·)` be inverse-Lipschitz on `D` with constant `c > 0`, and let
`X₁, X₂` be holomorphic on `|ε| < r` with values in `D` and `G₁(ε, X₁ ε) = G₂(ε, X₂ ε)`.
Then the Taylor coefficients `a_0, …, a_N` of `X₁ − X₂` at `0` vanish. The equation
`G₁(ε, X₁ ε) = G₂(ε, X₂ ε)` plays the role of a common target; no regularity of `G₁, G₂` in `ε`
is assumed. -/
def T_6_jet_inverse_congruent : Prop :=
  ∀ (S : Type) [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    (N : ℕ) (G₁ G₂ : ℂ × S → S) (X₁ X₂ : ℂ → S) (D : Set S) (r c C : ℝ), 0 < r → 0 < c →
    (∀ ε ∈ Metric.ball (0 : ℂ) r, ∀ u ∈ D, ‖G₁ (ε, u) - G₂ (ε, u)‖ ≤ C * ‖ε‖ ^ (N + 1)) →
    (∀ ε ∈ Metric.ball (0 : ℂ) r, ∀ u ∈ D, ∀ v ∈ D,
      c * ‖u - v‖ ≤ ‖G₂ (ε, u) - G₂ (ε, v)‖) →
    DifferentiableOn ℂ X₁ (Metric.ball 0 r) → DifferentiableOn ℂ X₂ (Metric.ball 0 r) →
    (∀ ε ∈ Metric.ball (0 : ℂ) r, X₁ ε ∈ D ∧ X₂ ε ∈ D ∧ G₁ (ε, X₁ ε) = G₂ (ε, X₂ ε)) →
      ∀ n ≤ N, ampTaylorCoeff (fun ε => X₁ ε - X₂ ε) n = 0

end ProjectiveTwistorEinsteinGerms.Cards
