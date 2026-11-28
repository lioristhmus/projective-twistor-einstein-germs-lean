module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (§6.3). A local equality at launch extends to the entire common time disc on which
both actual families are jointly analytic at zero amplitude. The conclusion
uses exactly that time disc, at each truncation order. -/
def T_6_3_actual_time_jet_eq_on_of_launch_germ : Prop :=
  ∀ (N : ℕ) {T : ℝ},
    (0 < T) →
    ∀ (f g : ℂ × ℂ → ℂ),
    (∀ t ∈ Metric.ball (0 : ℂ) T, AnalyticAt ℂ f (0, t)) →
    (∀ t ∈ Metric.ball (0 : ℂ) T, AnalyticAt ℂ g (0, t)) →
    ((fun t => jetTrunc N (fun ε => f (ε, t))) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => jetTrunc N (fun ε => g (ε, t)))) →
    (Set.EqOn (fun t => jetTrunc N (fun ε => f (ε, t)))
    (fun t => jetTrunc N (fun ε => g (ε, t))) (Metric.ball (0 : ℂ) T))

end ProjectiveTwistorEinsteinGerms.Cards
