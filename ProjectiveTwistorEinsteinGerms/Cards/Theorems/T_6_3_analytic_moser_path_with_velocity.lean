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

/-- Construct the analytic family of trajectories on the entire segment
from the actual prescribed time-dependent field. A stationary trajectory
whose spatial field derivative is zero has the identity first jet in the
initial point, at every time of this same trajectory. -/
def T_6_3_analytic_moser_path_with_velocity : Prop :=
  ∀ {U : Type}, ∀ [NormedAddCommGroup U], ∀ [NormedSpace ℂ U], ∀ [CompleteSpace U], ∀ (Y : U × ℂ × P9Pt → P9Pt), ∀ (p₀ : U), ∀ (z₀ : P9Pt), ∀ (initial : Segment), (∀ t : Segment, AnalyticAt ℂ Y (p₀, ((t : ℝ) : ℂ), z₀)) → (∀ t : Segment, Y (p₀, ((t : ℝ) : ℂ), z₀) = 0) → (∀ t : Segment,
      HasFDerivAt (fun w => Y (p₀, ((t : ℝ) : ℂ), w)) (0 : P9Pt →L[ℂ] P9Pt) z₀) → ∃ Φ V : U × P9Pt → MoserPath, AnalyticAt ℂ Φ (p₀,z₀) ∧
      Φ (p₀,z₀) = ContinuousMap.const Segment z₀ ∧
      AnalyticAt ℂ V (p₀,z₀) ∧
      (∀ᶠ q in 𝓝 (p₀,z₀),
        Φ q = ContinuousMap.const Segment q.2 + moserPrimitiveFrom initial (V q) ∧
        ∀ t : Segment, V q t = Y (q.1, ((t : ℝ) : ℂ), Φ q t)) ∧
      (∀ᶠ q in 𝓝 (p₀,z₀), ∀ t : Segment, Φ q t = q.2 +
        (∫ s in (initial : ℝ)..(t : ℝ),
          Y (q.1, ((Set.projIcc 0 1 zero_le_one s : ℝ) : ℂ),
            Φ q (Set.projIcc 0 1 zero_le_one s)))) ∧
      ∀ t : Segment, HasFDerivAt (fun w => Φ (p₀,w) t) (ContinuousLinearMap.id ℂ P9Pt) z₀

end ProjectiveTwistorEinsteinGerms.Cards
