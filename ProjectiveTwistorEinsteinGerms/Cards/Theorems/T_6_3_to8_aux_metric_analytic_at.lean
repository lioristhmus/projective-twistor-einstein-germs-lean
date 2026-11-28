module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter Metric
open ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback
open scoped Topology

/-- The entries of `σ² · (Φ(u.1, ·))^* g_{u.1}` at `u.2` are jointly analytic at `(0, 0)`. -/
def T_6_3_to8_aux_metric_analytic_at : Prop :=
  ∀ (Φ : ℂ × MPt → MPt), (AnalyticAt ℂ Φ (0, 0)) → (Φ (0, 0) = 0) → ∀ (σ : ℂ × MPt → ℂ), (AnalyticAt ℂ σ (0, 0)) → ∀ (g : ℂ → CoordinateFields.MetricField), ∀ {r : ℝ}, (0 < r) → (∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => g u.1 u.2 a b)
      (ball 0 r ×ˢ ball 0 r)) → ∀ (a : Index), ∀ (b : Index), AnalyticAt ℂ (fun u : ℂ × MPt =>
      ((σ u ^ 2) • pullback (fun y => Φ (u.1, y)) (g u.1) u.2) a b) (0, 0)

end ProjectiveTwistorEinsteinGerms.Cards
