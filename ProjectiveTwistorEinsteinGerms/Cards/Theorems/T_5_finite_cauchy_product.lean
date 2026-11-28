module

public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Finite Cauchy product: if `u i = 0` and `v i = 0` for `i ≥ n`, then
`Σ_{k<2n} Σ_{j≤k} u_j v_{k-j} = (Σ_{i<n} u_i)(Σ_{j<n} v_j)` in any ring. -/
def T_5_finite_cauchy_product : Prop :=
  ∀ (A : Type) [Ring A] (n : ℕ) (u v : ℕ → A), (∀ i, n ≤ i → u i = 0) →
    (∀ i, n ≤ i → v i = 0) →
    ∑ k ∈ Finset.range (2 * n), ∑ j ∈ Finset.range (k + 1), u j * v (k - j) =
      (∑ i ∈ Finset.range n, u i) * ∑ j ∈ Finset.range n, v j

end ProjectiveTwistorEinsteinGerms.Cards
