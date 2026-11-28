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

/-- Coordinates of a vector in the span of the native graph vectors. -/
def T_6_3_tp2_native_coords : Prop :=
  ∀ (z : P9Pt), ∀ (c : Fin 2 → ℂ), ∀ (T : Fin 2 → Fin 2 → ℂ), ∀ (v : P9Pt), (v = ∑ k, c k • (nativeOpticalE z k + ∑ l, T k l • nativeOpticalF z l)) → v 2 = c 0 ∧ v 4 = c 1 ∧ v 1 = c 0 * T 0 0 + c 1 * T 1 0 ∧
      v 3 = -(c 0 * T 0 1 + c 1 * T 1 1)

end ProjectiveTwistorEinsteinGerms.Cards
