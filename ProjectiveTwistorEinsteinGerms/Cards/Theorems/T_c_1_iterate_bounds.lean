module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Iterated Cauchy estimates for coordinate derivatives on `ℂ^4` (sup norm).
1. On an open set `U`, holomorphy of `g` is inherited by every iterate `(∂_a)^n g`,
   `(−εΔ_y)^n g` and `(∂_2² + ∂_3²)^n g`.
2. If `g` is holomorphic on the ball `B(y, ρ)` and bounded there by `N`, and `n δ < ρ` with
   `δ > 0`, then at the center `‖(∂_a)^n g (y)‖ ≤ N / δ^n`,
   `‖(−εΔ_y)^n g (y)‖ ≤ N (12/δ²)^n` for `‖ε‖ ≤ 1`, and `‖(∂_2² + ∂_3²)^n g (y)‖ ≤ N (8/δ²)^n`. -/
def T_c_1_iterate_bounds : Prop :=
  (∀ (U : Set C1Pt) (g : C1Pt → ℂ), IsOpen U → DifferentiableOn ℂ g U → ∀ n : ℕ,
    (∀ a : Fin 4, DifferentiableOn ℂ ((c1D a)^[n] g) U) ∧
    (∀ ε : ℂ, DifferentiableOn ℂ ((c1WaveStep ε)^[n] g) U) ∧
    DifferentiableOn ℂ (c1LapTan^[n] g) U) ∧
  ∀ (g : C1Pt → ℂ) (y : C1Pt) (ρ δ N : ℝ) (n : ℕ), 0 < δ → (n : ℝ) * δ < ρ →
    DifferentiableOn ℂ g (Metric.ball y ρ) → (∀ z ∈ Metric.ball y ρ, ‖g z‖ ≤ N) →
      (∀ a : Fin 4, ‖(c1D a)^[n] g y‖ ≤ N / δ ^ n) ∧
      (∀ ε : ℂ, ‖ε‖ ≤ 1 → ‖(c1WaveStep ε)^[n] g y‖ ≤ N * (12 / δ ^ 2) ^ n) ∧
      ‖c1LapTan^[n] g y‖ ≤ N * (8 / δ ^ 2) ^ n

end ProjectiveTwistorEinsteinGerms.Cards
