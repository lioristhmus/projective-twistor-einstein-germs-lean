module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_derived_dual_class

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Exponential bounds with explicit constants (used for U-04c and the family version):
if `c` is supported in weight `-6` and `|c_{n,a,j}| ≤ A Bⁿ` with `B > 0`, then
`|derivedDualArray c n j a| ≤ A (2 max(B,1))ⁿ`; if `d` is supported in weight `2` and
`|d_{n,j,a}| ≤ A Bⁿ` with `B > 0`, then `|derivedDualInverseArray d r a j| ≤ 2¹⁶ A B⁴ (2⁵ B)^r`. -/
def T_5_derived_dual_exp_transfer : Prop :=
  (∀ (c : ℕ → ℕ → ℕ → ℂ) (A B : ℝ), 0 < B → CechSupported (-6) c →
    (∀ n a j : ℕ, ‖c n a j‖ ≤ A * B ^ n) →
    ∀ n j a : ℕ, ‖derivedDualArray c n j a‖ ≤ A * (2 * max B 1) ^ n) ∧
  (∀ (d : ℕ → ℕ → ℕ → ℂ) (A B : ℝ), 0 < B → CechSupported 2 d →
    (∀ n j a : ℕ, ‖d n j a‖ ≤ A * B ^ n) →
    ∀ r a j : ℕ, ‖derivedDualInverseArray d r a j‖ ≤ 2 ^ 16 * A * B ^ 4 * (2 ^ 5 * B) ^ r)

end ProjectiveTwistorEinsteinGerms.Cards
