module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp2_native_coords
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set

open scoped Topology BigOperators

/-- Coordinates of a vector in the span of the native graph vectors. -/
private theorem tp2_native_coords (z : P9Pt) (c : Fin 2 → ℂ) (T : Fin 2 → Fin 2 → ℂ) (v : P9Pt)
    (hv : v = ∑ k, c k • (nativeOpticalE z k + ∑ l, T k l • nativeOpticalF z l)) :
    v 2 = c 0 ∧ v 4 = c 1 ∧ v 1 = c 0 * T 0 0 + c 1 * T 1 0 ∧
      v 3 = -(c 0 * T 0 1 + c 1 * T 1 1) := by
  subst hv
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      nativeOpticalE, nativeOpticalF, Matrix.cons_val] <;> ring

/-- The card `T_6_3_tp2_native_coords`. -/
theorem S_6_3_tp2_native_coords_v1 :
    T_6_3_tp2_native_coords := by
  unfold T_6_3_tp2_native_coords
  intro z c T v hv
  exact @tp2_native_coords z c T v hv

end ProjectiveTwistorEinsteinGerms.Cards
