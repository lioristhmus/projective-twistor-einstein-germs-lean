module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- Coefficients of a truncation `A_m → A_n` (`n ≤ m`): the coefficients of degree `≤ n`
are kept and the others become `0`. -/
def T_5_jet_coeff_truncate : Prop :=
  ∀ (n m : ℕ) (h : n ≤ m) (a : JetAlgebra m) (k : ℕ),
    jetCoeff n (truncate h a) k = if k ≤ n then jetCoeff m a k else 0

end ProjectiveTwistorEinsteinGerms.Cards
