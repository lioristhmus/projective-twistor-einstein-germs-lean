module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Coefficient bound for a polynomial on the unit circle: if a polynomial of degree at most
`d` is bounded by `E` on `|x| = 1`, then each of its coefficients is bounded by `E`. -/
def T_3_1_residue_unit_circle_coeff : Prop :=
  ∀ (d : ℕ) (q : ℕ → ℂ) (E : ℝ),
    (∀ x : ℂ, ‖x‖ = 1 → ‖∑ k ∈ Finset.range (d + 1), q k * x ^ k‖ ≤ E) →
      ∀ k : ℕ, k ≤ d → ‖q k‖ ≤ E

end ProjectiveTwistorEinsteinGerms.Cards
