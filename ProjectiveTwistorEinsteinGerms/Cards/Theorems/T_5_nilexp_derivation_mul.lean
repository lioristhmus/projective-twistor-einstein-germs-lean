module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_nilpotent_exp

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The truncated exponential of a nilpotent derivation is multiplicative: if `D` is a
`ℂ`-linear map of the algebra `A` with `D (x y) = D x · y + x · D y` and `D^n = 0`, then
`nilExp n D (x y) = nilExp n D x · nilExp n D y`. -/
def T_5_nilexp_derivation_mul : Prop :=
  ∀ (A : Type) [Ring A] [Algebra ℂ A] (D : Module.End ℂ A) (n : ℕ),
    (∀ x y : A, D (x * y) = D x * y + x * D y) → D ^ n = 0 →
    ∀ x y : A, nilExp n D (x * y) = nilExp n D x * nilExp n D y

end ProjectiveTwistorEinsteinGerms.Cards
