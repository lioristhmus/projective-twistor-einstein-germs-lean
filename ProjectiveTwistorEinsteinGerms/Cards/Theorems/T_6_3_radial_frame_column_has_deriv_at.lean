module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_radial_frame_column
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The actual radial frame equation gives a time ODE on each radial line,
including its center. At zero use continuity of the actual derivative. -/
def T_6_3_radial_frame_column_has_deriv_at : Prop :=
  ∀ {g : MetricField}, ∀ {E : Point → Matrix Index Index ℂ}, ∀ {R : ℝ}, (IsRadialFrameOn g R E) → (∀ y : Point, ‖y‖ < R →
      (∀ a b, AnalyticAt ℂ (fun z => g z a b) y) ∧ (g y).det ≠ 0) → ∀ (x : Point), ∀ (j : Index), ∀ (t : ℂ), (‖t • x‖ < R) → HasDerivAt (radialFrameColumn E x j)
      (-christoffelAction g (t • x) x (radialFrameColumn E x j t)) t

end ProjectiveTwistorEinsteinGerms.Cards
