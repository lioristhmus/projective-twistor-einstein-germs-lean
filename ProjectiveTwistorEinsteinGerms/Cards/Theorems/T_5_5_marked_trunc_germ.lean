module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (Theorem 6.3): amplitude truncation only depends on the germ at
amplitude zero. -/
def T_5_5_marked_trunc_germ : Prop :=
  ∀ {n : ℕ} {f g : ℂ → ℂ}, f =ᶠ[𝓝 0] g → jetTrunc n f = jetTrunc n g

end ProjectiveTwistorEinsteinGerms.Cards
