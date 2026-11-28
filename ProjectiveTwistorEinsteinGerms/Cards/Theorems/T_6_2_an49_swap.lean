module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1

/-!
# Statement card: sky replacement preserves analytic normalization (`AN49SwapStatement`, Supplier #3)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1278.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Replacing the normalized skies outside `ball 0 B.D.pointRadius` preserves the full
successor analytic normalization predicate `IsLaunchAnalyticNormalization`. -/
def T_6_2_an49_swap : Prop :=
  AN49SwapStatement

end ProjectiveTwistorEinsteinGerms.Cards
