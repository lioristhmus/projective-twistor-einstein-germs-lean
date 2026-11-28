module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open AnalyticRadialLift Filter
open scoped Topology Interval
local notation "MoserPath" => C(Segment, P9Pt)

/-- Composition with the prescribed time-dependent field is holomorphic in
the original parameters and the trajectory near the stationary central
trajectory. The identity holds at every time in the compact segment. -/
def T_6_3_actual_moser_time_field_path_composition : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ (Y : U × ℂ × P9Pt → P9Pt), ∀ (p₀ : U), ∀ (z₀ : P9Pt), (∀ t : Segment, AnalyticAt ℂ Y (p₀, ((t : ℝ) : ℂ), z₀)) → ∃ N : U × MoserPath → MoserPath,
      AnalyticAt ℂ N (p₀, ContinuousMap.const Segment z₀) ∧
      ∀ᶠ q in 𝓝 (p₀, ContinuousMap.const Segment z₀),
        ∀ t : Segment, N q t = Y (q.1, ((t : ℝ) : ℂ), q.2 t)

end ProjectiveTwistorEinsteinGerms.Cards
