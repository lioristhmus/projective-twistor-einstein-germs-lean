module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Amplitude.Truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- Compatibility under truncation (manuscript 1302): for `n ≤ m`, the restriction
`A_m → A_n` sends `j_ε^m f` to `j_ε^n f`. No assumption on `f`. -/
def T_6_jet_trunc_truncate : Prop :=
  ∀ (n m : ℕ) (h : n ≤ m) (f : ℂ → ℂ), truncate h (jetTrunc m f) = jetTrunc n f

end ProjectiveTwistorEinsteinGerms.Cards
