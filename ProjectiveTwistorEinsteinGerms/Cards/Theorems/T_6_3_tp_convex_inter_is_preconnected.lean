module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

/-- Two convex parameter domains have a preconnected intersection. -/
def T_6_3_tp_convex_inter_is_preconnected : Prop :=
  ∀ {U : Set ℂ}, ∀ {V : Set ℂ}, (Convex ℝ U) → (Convex ℝ V) → IsPreconnected (U ∩ V)

end ProjectiveTwistorEinsteinGerms.Cards
