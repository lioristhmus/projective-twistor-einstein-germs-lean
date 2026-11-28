module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_sky_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CoordinateFields FixedTangent Filter Metric
open scoped Topology BigOperators

/-- One spatial ball and one amplitude disk for the ten-equation readout.
Only the sampled gradients of the chosen graph lift are required analytic
at the marked point. Nothing about its optical scale is presumed. -/
def T_5_moser_trial_metric_v1 : Prop :=
  ∀ (f : ℂ → MPt → K5Dir → ℂ),
    (∀ j i, AnalyticAt ℂ (fun b : ℂ × MPt =>
      nineSpinEntries (nineGraphCovectors (f b.1) b.2 j) i) (0, 0)) →
    (∀ j i, nineSpinEntries (nineGraphCovectors (f 0) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i)) →
    trialMetricOfGraph f 0 0 = metric ∧
    (∀ i j, AnalyticAt ℂ (fun b : ℂ × MPt => trialMetricOfGraph f b.1 b.2 i j) (0, 0)) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ e in 𝓝 (0 : ℂ), IsNineDirectionMetric r (f e) (trialMetricOfGraph f e)

end ProjectiveTwistorEinsteinGerms.Cards
