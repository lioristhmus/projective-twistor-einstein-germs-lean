module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- The residue (value at `ε = 0`) of `j_ε^N f` is `f 0`. -/
def T_6_jet_trunc_residue : Prop :=
  ∀ (N : ℕ) (f : ℂ → ℂ), residue N (jetTrunc N f) = f 0

end ProjectiveTwistorEinsteinGerms.Cards
