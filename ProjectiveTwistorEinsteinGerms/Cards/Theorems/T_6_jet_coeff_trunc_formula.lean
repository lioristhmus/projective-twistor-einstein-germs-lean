module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The existing coefficient reader on `A_N` recovers each retained Taylor coefficient
and vanishes above degree `N`. -/
def T_6_jet_coeff_trunc_formula : Prop :=
  ∀ (N : ℕ) (f : ℂ → ℂ) (k : ℕ),
    jetCoeff N (jetTrunc N f) k = if k ≤ N then ampTaylorCoeff f k else 0

end ProjectiveTwistorEinsteinGerms.Cards
