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

/-- The inverse density: inverses in `A_N` are unique. -/
def T_6_3_jet_trunc_inv_congr : Prop :=
  ∀ (N : ℕ), ∀ {f : ℂ → ℂ}, ∀ {g : ℂ → ℂ}, (AnalyticAt ℂ f 0) → (AnalyticAt ℂ g 0) → (f 0 ≠ 0) → (g 0 ≠ 0) → (jetTrunc N f = jetTrunc N g) → jetTrunc N (fun ε => (f ε)⁻¹) = jetTrunc N (fun ε => (g ε)⁻¹)

end ProjectiveTwistorEinsteinGerms.Cards
