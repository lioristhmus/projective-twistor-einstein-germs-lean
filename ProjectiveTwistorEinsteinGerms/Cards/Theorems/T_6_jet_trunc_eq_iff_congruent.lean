module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For `f, g` analytic at `0`, `j_ε^N f = j_ε^N g` iff `f ≡ g mod ε^{N+1}` (the difference is
`ε^{N+1}` times a function analytic at `0`, near `0`). -/
def T_6_jet_trunc_eq_iff_congruent : Prop :=
  ∀ (N : ℕ) (f g : ℂ → ℂ), AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
    (jetTrunc N f = jetTrunc N g ↔ JetCongruent N f g)

end ProjectiveTwistorEinsteinGerms.Cards
