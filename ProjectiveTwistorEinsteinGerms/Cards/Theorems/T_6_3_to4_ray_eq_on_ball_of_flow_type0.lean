module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Matrix
open scoped Topology NNReal

/-- (Universe `Type`, i.e. level 0, version of the card `T_6_3_to4_ray_eq_on_ball_of_flow`.) Local uniqueness for a holomorphic autonomous ODE on a disc around `0`. -/
def T_6_3_to4_ray_eq_on_ball_of_flow_type0 : Prop :=
  ∀ {E : Type}, ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ {x : ℂ → E}, ∀ {y : ℂ → E}, ∀ {V : E → E}, ∀ {W : Set E}, ∀ {K : ℝ≥0}, ∀ {η : ℝ}, (LipschitzOnWith K V W) → (∀ t ∈ Metric.ball (0 : ℂ) η, x t ∈ W ∧ HasDerivAt x (V (x t)) t) → (∀ t ∈ Metric.ball (0 : ℂ) η, y t ∈ W ∧ HasDerivAt y (V (y t)) t) → (x 0 = y 0) → Set.EqOn x y (Metric.ball (0 : ℂ) η)

end ProjectiveTwistorEinsteinGerms.Cards
