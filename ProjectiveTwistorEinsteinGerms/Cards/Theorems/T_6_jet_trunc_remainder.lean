module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Taylor remainder with analytic quotient: if `f` is analytic at `0`, there is `h` analytic at
`0` with `f ε = T_N f(ε) + ε^{N+1} h(ε)` for every `ε`, `T_N f` the degree-`N` Taylor polynomial. -/
def T_6_jet_trunc_remainder : Prop :=
  ∀ (N : ℕ) (f : ℂ → ℂ), AnalyticAt ℂ f 0 →
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      ∀ ε : ℂ, f ε = (jetTruncPoly N f).eval ε + ε ^ (N + 1) * h ε

end ProjectiveTwistorEinsteinGerms.Cards
