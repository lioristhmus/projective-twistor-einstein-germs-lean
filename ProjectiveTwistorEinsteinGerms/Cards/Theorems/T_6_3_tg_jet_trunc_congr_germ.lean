module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter
open scoped Topology

/-- Amplitude jets only see the germ at `ε = 0`. -/
def T_6_3_tg_jet_trunc_congr_germ : Prop :=
  ∀ (N : ℕ), ∀ {f : ℂ → ℂ}, ∀ {g : ℂ → ℂ}, (f =ᶠ[𝓝 0] g) → jetTrunc N f = jetTrunc N g

end ProjectiveTwistorEinsteinGerms.Cards
