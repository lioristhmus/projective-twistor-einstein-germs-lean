module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Iterated Cauchy estimate for the tangential Laplacian `Δ' = ∂_2² + ∂_3²` of the proof of
Lemma C.1: if `h` is holomorphic on `D_R^4` and `‖h‖ ≤ N` there, then every iterate
`(Δ')^j h` is holomorphic on `D_R^4`, and for `ρ < R` and `y ∈ D_ρ^4`,
`‖(Δ')^j h (y)‖ ≤ N 2^j (2j+1)^{2j} / (R - ρ)^{2j}`. -/
def T_c_1_lapTan_bound : Prop :=
  ∀ (R N : ℝ) (h : C1Pt → ℂ), DifferentiableOn ℂ h (c1Polydisc R) →
    (∀ x ∈ c1Polydisc R, ‖h x‖ ≤ N) →
      (∀ j : ℕ, DifferentiableOn ℂ (c1LapTan^[j] h) (c1Polydisc R)) ∧
      ∀ (j : ℕ) (ρ : ℝ), ρ < R → ∀ y ∈ c1Polydisc ρ,
        ‖(c1LapTan^[j] h) y‖ ≤ N * 2 ^ j * (2 * (j : ℝ) + 1) ^ (2 * j) / (R - ρ) ^ (2 * j)

end ProjectiveTwistorEinsteinGerms.Cards
