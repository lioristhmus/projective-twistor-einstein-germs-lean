module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Amplitude
open scoped Topology

/-- Internal auxiliary card (§6.3): amplitude truncation to `A_N` sends the difference of two
functions analytic at `0` to the difference of their truncations. -/
def T_6_3_jet_trunc_sub : Prop :=
  ∀ (N : ℕ) (f g : ℂ → ℂ), AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g

end ProjectiveTwistorEinsteinGerms.Cards
