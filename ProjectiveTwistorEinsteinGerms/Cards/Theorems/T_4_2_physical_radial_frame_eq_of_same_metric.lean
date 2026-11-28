module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_radial_frame_column

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Internal auxiliary card (Proposition 4.2). The two actual radial frames have the same columns along the same radial
segment. The initialized frame is the fixed marked identity. -/
def T_4_2_physical_radial_frame_eq_of_same_metric : Prop :=
  ∀ {g h : MetricField} {E F : Point → Matrix Index Index ℂ} {R : ℝ},
    (IsRadialFrameOn g R E) →
    (IsRadialFrameOn h R F) →
    (∀ y : Point, ‖y‖ < R →
      (∀ a b, AnalyticAt ℂ (fun z => g z a b) y) ∧ (g y).det ≠ 0) →
    (∀ y : Point, ‖y‖ < R →
      (∀ a b, AnalyticAt ℂ (fun z => h z a b) y) ∧ (h y).det ≠ 0) →
    (Set.EqOn g h (Metric.ball (0 : Point) R)) →
    ∀ (x : Point),
    (‖x‖ < R) →
    (E x = F x)

end ProjectiveTwistorEinsteinGerms.Cards
