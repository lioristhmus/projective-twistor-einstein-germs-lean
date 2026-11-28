module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp_convex_inter_is_preconnected
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set

open scoped Topology BigOperators

/-- Two convex parameter domains have a preconnected intersection. -/
private theorem tp_convex_inter_isPreconnected {U V : Set ℂ} (hU : Convex ℝ U) (hV : Convex ℝ V) :
    IsPreconnected (U ∩ V) :=
  (hU.inter hV).isPreconnected

/-- The card `T_6_3_tp_convex_inter_is_preconnected`. -/
theorem S_6_3_tp_convex_inter_is_preconnected_v1 :
    T_6_3_tp_convex_inter_is_preconnected := by
  unfold T_6_3_tp_convex_inter_is_preconnected
  intro U V hU hV
  exact @tp_convex_inter_isPreconnected U V hU hV

end ProjectiveTwistorEinsteinGerms.Cards
