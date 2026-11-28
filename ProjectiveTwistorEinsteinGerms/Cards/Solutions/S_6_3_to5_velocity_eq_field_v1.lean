module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_velocity_eq_field
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- A vector `v` with `g(v, e_k) = ∇_k` for every coordinate vector `e_k`, `g` invertible, is
`(gᵀ)⁻¹ ∇`. -/
private theorem to5_velocity_eq_field {A : Matrix Index Index ℂ} (hA : A.det ≠ 0) {v grad : MPt}
    (h : ∀ k : Index, metricPair A v (Pi.single k 1) = grad k) :
    v = (Matrix.transpose A)⁻¹.mulVec grad := by
  have hvA : Matrix.vecMul v A = grad := by
    funext k
    have hk := h k
    rw [metricPair, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hk
    exact hk
  have hdet : IsUnit (Matrix.transpose A).det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hA
  rw [← hvA, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- The card `T_6_3_to5_velocity_eq_field`. -/
theorem S_6_3_to5_velocity_eq_field_v1 :
    T_6_3_to5_velocity_eq_field := by
  unfold T_6_3_to5_velocity_eq_field
  intro A hA v grad h
  exact @to5_velocity_eq_field A hA v grad h

end ProjectiveTwistorEinsteinGerms.Cards
