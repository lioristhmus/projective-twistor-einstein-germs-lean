module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Uniform estimate for the normal series: for every weight `m` and constants
`0 ≤ A`, `0 < B` there are a standard neighborhood `(δ, ρ)` and a summable sequence
`u`, depending only on `(m, A, B)`, such that for every array `c` with
`‖c n a j‖ ≤ A * B ^ n` the degree-`n` part of the normal series is bounded by `u n`
at every point of the overlap. -/
def T_3_1_cech_normal_uniform_bound : Prop :=
  ∀ (m : ℤ) (A B : ℝ), 0 ≤ A → 0 < B →
    ∃ δ ρ : ℝ, 0 < δ ∧ 1 < ρ ∧ ∃ u : ℕ → ℝ, Summable u ∧
      ∀ c : ℕ → ℕ → ℕ → ℂ, (∀ n a j : ℕ, ‖c n a j‖ ≤ A * B ^ n) →
        ∀ n : ℕ, ∀ p ∈ cechOverlapDomain δ ρ, ‖cechNormalTerm m c n p‖ ≤ u n

end ProjectiveTwistorEinsteinGerms.Cards
