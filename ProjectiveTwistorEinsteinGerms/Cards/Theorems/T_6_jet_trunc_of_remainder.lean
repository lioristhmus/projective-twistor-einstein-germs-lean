module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- Characterisation of `j_ε^N`: if near `0` one has `f ε = P(ε) + ε^{N+1} h(ε)` with `P` a
polynomial and `h` analytic at `0`, then `j_ε^N f` is the class of `P` in `A_N`. -/
def T_6_jet_trunc_of_remainder : Prop :=
  ∀ (N : ℕ) (f h : ℂ → ℂ) (P : Polynomial ℂ), AnalyticAt ℂ h 0 →
    (∀ᶠ ε in nhds (0 : ℂ), f ε = P.eval ε + ε ^ (N + 1) * h ε) →
      jetTrunc N f = AdjoinRoot.mk (vanishingPolynomial N) P

end ProjectiveTwistorEinsteinGerms.Cards
