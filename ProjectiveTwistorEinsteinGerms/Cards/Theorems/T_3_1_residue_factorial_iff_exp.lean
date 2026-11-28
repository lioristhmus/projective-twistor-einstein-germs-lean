module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The factorial bound on a complete list is equivalent to the exponential bound on its
encoder array: `‖U_r‖_ev ≤ C r! R₀^{-r}` for some `C, R₀ > 0` if and only if
`|c_{n,a,j}| ≤ A Bⁿ` for some `A ≥ 0`, `B > 0`, for both chiralities. -/
def T_3_1_residue_factorial_iff_exp : Prop :=
  (∀ U : (r : ℕ) → Spinor.FreePlus ℂ r,
    ResidueFactorialPlus U ↔ CechExpBounded (residuePlusArray U)) ∧
  (∀ U : (r : ℕ) → Spinor.FreeMinus ℂ r,
    ResidueFactorialMinus U ↔ CechExpBounded (residueMinusArray U))

end ProjectiveTwistorEinsteinGerms.Cards
