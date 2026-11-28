module

public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Geometric tail bound: if `Σ a_n = s` in a normed group and `‖a_n‖ ≤ M q^n` with
`0 ≤ q < 1`, then `‖s − Σ_{n ≤ N} a_n‖ ≤ M q^{N+1} / (1 − q)` for every `N`. -/
def T_6_3_geometric_tail : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] (a : ℕ → E) (s : E) (M q : ℝ),
    0 ≤ q → q < 1 → HasSum a s → (∀ n, ‖a n‖ ≤ M * q ^ n) →
      ∀ N : ℕ, ‖s - ∑ n ∈ Finset.range (N + 1), a n‖ ≤ M * q ^ (N + 1) / (1 - q)

end ProjectiveTwistorEinsteinGerms.Cards
