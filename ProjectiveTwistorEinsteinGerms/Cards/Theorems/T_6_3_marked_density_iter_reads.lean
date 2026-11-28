module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- The independently computed finite branch reads the Taylor jet of any
analytic density with the given measured square and chosen central value. -/
def T_6_3_marked_density_iter_reads : Prop :=
  ∀ (N : ℕ), ∀ (s : JetAlgebra N), ∀ (f : ℂ → ℂ), (AnalyticAt ℂ f 0) → (f 0 ≠ 0) → (s = jetTrunc N (fun e => f e^2)) → markedDensityIter N s (f 0) N = jetTrunc N f

end ProjectiveTwistorEinsteinGerms.Cards
