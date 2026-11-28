module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_derived_dual_class

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Forward coefficient multiplier (used for U-04c): on the surviving indices `a ≤ r`,
`j ≤ r + 4` the multiplier `(r-a)! a! / ((r+4-j)! j!)` is at most `2^{r+4}`. -/
def T_5_derived_dual_forward_bound : Prop :=
  ∀ (c : ℕ → ℕ → ℕ → ℂ) (r a j : ℕ), a ≤ r → j ≤ r + 4 →
    ‖derivedDualArray c (r + 4) j a‖ ≤ (2 : ℝ) ^ (r + 4) * ‖c r a j‖

end ProjectiveTwistorEinsteinGerms.Cards
