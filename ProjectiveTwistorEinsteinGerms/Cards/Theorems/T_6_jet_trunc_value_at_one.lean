module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- `X_N(1)` of a jet truncation (manuscript 1297): evaluating the coefficient polynomial of
`j_ε^N f` at one gives the degree-`N` Taylor polynomial of `f` at one, `Σ_{n ≤ N} a_n`. -/
def T_6_jet_trunc_value_at_one : Prop :=
  ∀ (N : ℕ) (f : ℂ → ℂ), polynomialValueAtOne N (jetTrunc N f) = ampTaylorPoly f N 1

end ProjectiveTwistorEinsteinGerms.Cards
