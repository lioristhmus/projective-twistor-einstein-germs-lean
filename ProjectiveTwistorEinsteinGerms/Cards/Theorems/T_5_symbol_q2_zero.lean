module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `𝒬₂ = 0` (manuscript D.4, 3246): every constant trace-free symmetric two-tensor is the
trace-free Hessian of a quadratic polynomial. -/
def T_5_symbol_q2_zero : Prop :=
  ∀ A ∈ d5SymTF 0, A ∈ d5HessImage 2

end ProjectiveTwistorEinsteinGerms.Cards
