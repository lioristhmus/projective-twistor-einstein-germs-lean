module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_metric_christoffel_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_matrix_inv_differentiableAt
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_coord_partial_fderiv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature

/-- On an open neighborhood of the mark where `g` is holomorphic and nondegenerate, the first
coordinate derivatives of `g` are holomorphic (`coordPartial = fderiv` on the basis,
`T_4_coord_partial_fderiv`, and `T_holo_partial_differentiable`), and the inverse matrix is
differentiable (`T_matrix_inv_differentiableAt`); the Christoffel symbols are sums of products
of these. -/
theorem S_metric_christoffel_differentiable_v1 (hinv : T_matrix_inv_differentiableAt)
    (hP : T_holo_partial_differentiable) (hCP : T_4_coord_partial_fderiv) :
    T_metric_christoffel_differentiable := by
  intro g h
  obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.1 h
  have hgd : ∀ b c, DifferentiableOn ℂ (fun y => g y b c) V := fun b c y hy =>
    ((hV y hy).1 b c).differentiableWithinAt
  have hfirst : ∀ i b c, DifferentiableOn ℂ (fun y => metricFirst g y i b c) V := by
    intro i b c
    refine (hP Point V (fun y => g y b c) (Pi.single i 1) hVo (hgd b c)).congr fun y hy => ?_
    exact (hCP (fun y => g y b c) y ((hV y hy).1 b c)).1 i
  filter_upwards [hVo.mem_nhds h0V] with x hx
  intro a b m
  have hd : ∀ i b c, DifferentiableAt ℂ (fun y => metricFirst g y i b c) x := fun i b c =>
    (hfirst i b c).differentiableAt (hVo.mem_nhds hx)
  have hlow : ∀ n, DifferentiableAt ℂ (fun y => lowerConnection (metricFirst g y) a b n) x := by
    intro n
    simp only [lowerConnection, div_eq_mul_inv]
    exact (((hd a b n).fun_add (hd b a n)).fun_sub (hd n a b)).mul_const _
  have hinvd : ∀ r s, DifferentiableAt ℂ (fun y => (g y)⁻¹ r s) x :=
    hinv Point Index g x (fun r s => (hV x hx).1 r s) (hV x hx).2
  simp only [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse,
    Matrix.mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun n _ => (hinvd m n).fun_mul (hlow n)

end ProjectiveTwistorEinsteinGerms.Cards
