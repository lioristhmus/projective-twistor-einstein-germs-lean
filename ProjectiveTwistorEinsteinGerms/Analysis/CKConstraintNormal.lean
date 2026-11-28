module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The normal coefficient of the A.1 constraint equations

Spatial index `0` denotes the manuscript's coordinate `y¹`.  For an inverse
spatial metric `G`, the matrix below is the algebraic normal coefficient
`G¹¹ I + (1/3) (dy¹)♯ ⊗ dy¹` of the raised vector equation.  Its explicit
inverse and the scalar nonlinearity are ordinary finite expressions.

The differential calculation identifying this matrix with the actual
`div L` operator, and the analytic Cauchy existence/uniqueness theorem,
remain separate obligations.  No solution is supplied as a structure field.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CKConstraintNormal

open scoped BigOperators Topology

abbrev SpatialIndex := Fin 3
abbrev SpatialMatrix := Matrix SpatialIndex SpatialIndex ℂ

def vectorNormal (G : SpatialMatrix) : SpatialMatrix := fun i j =>
  G 0 0 * (if i = j then 1 else 0) +
    (1 / 3 : ℂ) * G i 0 * (if j = 0 then 1 else 0)

def vectorNormalInverse (G : SpatialMatrix) : SpatialMatrix := fun i j =>
  (G 0 0)⁻¹ * (if i = j then 1 else 0) -
    (1 / 4 : ℂ) * ((G 0 0)⁻¹) ^ 2 * G i 0 * (if j = 0 then 1 else 0)

theorem vectorNormal_mul_inverse (G : SpatialMatrix) (h : G 0 0 ≠ 0) :
    vectorNormal G * vectorNormalInverse G = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, vectorNormal,
      vectorNormalInverse, Matrix.one_apply] <;> field_simp [h] <;> ring

theorem inverse_mul_vectorNormal (G : SpatialMatrix) (h : G 0 0 ≠ 0) :
    vectorNormalInverse G * vectorNormal G = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, vectorNormal,
      vectorNormalInverse, Matrix.one_apply] <;> field_simp [h] <;> ring

theorem vectorNormal_det_ne_zero (G : SpatialMatrix) (h : G 0 0 ≠ 0) :
    (vectorNormal G).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (vectorNormal_mul_inverse G h)

theorem vectorNormalInverse_eq_nonsingInv (G : SpatialMatrix) (h : G 0 0 ≠ 0) :
    vectorNormalInverse G = (vectorNormal G)⁻¹ := by
  exact (left_inv_eq_right_inv
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (vectorNormal_det_ne_zero G h)))
    (vectorNormal_mul_inverse G h)).symm

theorem flat_normal_components (i j : SpatialIndex) :
    vectorNormal (1 : SpatialMatrix) i j =
      if i = j then (if i = 0 then (4 / 3 : ℂ) else 1) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [vectorNormal, Matrix.one_apply]

theorem flat_normal_eigen_normal :
    (vectorNormal (1 : SpatialMatrix)).mulVec (Pi.single 0 1) =
      (4 / 3 : ℂ) • (Pi.single 0 1) := by
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      flat_normal_components, Pi.single_apply]

theorem flat_normal_eigen_tangent (j : SpatialIndex) (hj : j ≠ 0) :
    (vectorNormal (1 : SpatialMatrix)).mulVec (Pi.single j 1) = Pi.single j 1 := by
  funext i
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      flat_normal_components, Pi.single_apply] at *

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analyticAt_vectorNormal {G : E → SpatialMatrix} {x : E}
    (hG : ∀ i j, AnalyticAt ℂ (fun y => G y i j) x) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => vectorNormal (G y) i j) x := by
  exact ((hG 0 0).fun_mul analyticAt_const).fun_add
    ((analyticAt_const.fun_mul (hG i 0)).fun_mul analyticAt_const)

theorem analyticAt_vectorNormalInverse {G : E → SpatialMatrix} {x : E}
    (hG : ∀ i j, AnalyticAt ℂ (fun y => G y i j) x) (h0 : G x 0 0 ≠ 0)
    (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => vectorNormalInverse (G y) i j) x := by
  exact (((hG 0 0).fun_inv h0).fun_mul analyticAt_const).fun_sub
    (((analyticAt_const.fun_mul (((hG 0 0).fun_inv h0).pow 2)).fun_mul
      (hG i 0)).fun_mul analyticAt_const)

theorem eventually_normal_nondegenerate {G : E → SpatialMatrix} {x : E}
    (hG : AnalyticAt ℂ (fun y => G y 0 0) x) (h0 : G x 0 0 ≠ 0) :
    ∀ᶠ y in 𝓝 x, G y 0 0 ≠ 0 ∧ (vectorNormal (G y)).det ≠ 0 := by
  exact (hG.continuousAt.eventually_ne h0).mono
    (fun y hy => ⟨hy, vectorNormal_det_ne_zero (G y) hy⟩)

end Analytic

/-- The non-Laplacian terms of the manuscript's scalar constraint.
The inverse of the seventh power is its `phi^-7` on the unit branch. -/
def scalarPotential (R Q Lambda phi : ℂ) : ℂ :=
  -(1 / 8 : ℂ) * R * phi + (1 / 8 : ℂ) * Q * (phi ^ 7)⁻¹ +
    (1 / 4 : ℂ) * Lambda * phi ^ 5

def scalarNormalRhs (normalCoefficient R Q Lambda phi tangential : ℂ) : ℂ :=
  -normalCoefficient⁻¹ * (tangential + scalarPotential R Q Lambda phi)

theorem scalar_constraint_normal_form (a R Q Lambda phi tangential normal : ℂ)
    (ha : a ≠ 0) :
    a * normal + tangential + scalarPotential R Q Lambda phi = 0 ↔
      normal = scalarNormalRhs a R Q Lambda phi tangential := by
  unfold scalarNormalRhs
  constructor
  · intro h
    field_simp [ha]
    linear_combination h
  · intro h
    field_simp [ha] at h
    linear_combination h

theorem scalarPotential_unit (R Q Lambda : ℂ) :
    scalarPotential R Q Lambda 1 = -(1 / 8 : ℂ) * R +
      (1 / 8 : ℂ) * Q + (1 / 4 : ℂ) * Lambda := by
  simp [scalarPotential]

theorem analyticAt_scalarPotential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R Q Lambda phi : E → ℂ} {x : E}
    (hR : AnalyticAt ℂ R x) (hQ : AnalyticAt ℂ Q x)
    (hLambda : AnalyticAt ℂ Lambda x) (hphi : AnalyticAt ℂ phi x) (hunit : phi x ≠ 0) :
    AnalyticAt ℂ (fun y => scalarPotential (R y) (Q y) (Lambda y) (phi y)) x := by
  exact (((analyticAt_const.fun_mul hR).fun_mul hphi).fun_add
    ((analyticAt_const.fun_mul hQ).fun_mul ((hphi.pow 7).fun_inv (pow_ne_zero 7 hunit)))).fun_add
      ((analyticAt_const.fun_mul hLambda).fun_mul (hphi.pow 5))

theorem analyticAt_scalarNormalRhs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a R Q Lambda phi tangential : E → ℂ} {x : E}
    (ha : AnalyticAt ℂ a x) (hR : AnalyticAt ℂ R x) (hQ : AnalyticAt ℂ Q x)
    (hLambda : AnalyticAt ℂ Lambda x) (hphi : AnalyticAt ℂ phi x)
    (ht : AnalyticAt ℂ tangential x) (ha0 : a x ≠ 0) (hunit : phi x ≠ 0) :
    AnalyticAt ℂ (fun y => scalarNormalRhs (a y) (R y) (Q y) (Lambda y) (phi y)
      (tangential y)) x := by
  exact ((ha.fun_inv ha0).neg).fun_mul
    (ht.fun_add (analyticAt_scalarPotential hR hQ hLambda hphi hunit))

end ProjectiveTwistorEinsteinGerms.CKConstraintNormal
