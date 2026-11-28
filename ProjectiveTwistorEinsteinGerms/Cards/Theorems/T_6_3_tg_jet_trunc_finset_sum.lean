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

/-- Jets of a finite sum of analytic families. -/
def T_6_3_tg_jet_trunc_finset_sum : Prop :=
  ∀ (N : ℕ), ∀ {ι : Type}, ∀ (s : Finset ι), ∀ (h : ι → ℂ → ℂ), (∀ k ∈ s, AnalyticAt ℂ (h k) 0) → jetTrunc N (fun ε => ∑ k ∈ s, h k ε) = ∑ k ∈ s, jetTrunc N (h k)

end ProjectiveTwistorEinsteinGerms.Cards
