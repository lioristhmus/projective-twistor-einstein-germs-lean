module

public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinExponential

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup
open scoped BigOperators Matrix.Norms.Operator

/-- The actual algebra exponential of the ORIGINAL 2x2 matrix. The auxiliary
operator norm is local;the public component contracts use only scalar norms. -/
def matrixExp (A : SpinMatrix) (z : ℂ) : SpinMatrix := NormedSpace.exp (z • A)

def entryCLM (i j : SpinIndex) : SpinMatrix →L[ℂ] ℂ :=
  ({ toFun := fun M : SpinMatrix => M i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : SpinMatrix →ₗ[ℂ] ℂ).toContinuousLinearMap

theorem entryCLM_apply (i j : SpinIndex) (M : SpinMatrix) : entryCLM i j M = M i j := rfl

theorem matrixExp_zero (A : SpinMatrix) : matrixExp A 0 = 1 := by
  simp only [matrixExp,zero_smul,NormedSpace.exp_zero]

theorem matrixExp_add (A : SpinMatrix) (z w : ℂ) :
    matrixExp A (z+w) = matrixExp A z * matrixExp A w := by
  simpa only [matrixExp,add_smul] using!
    NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left z).smul_right w)

/-- The true matrix differential equation,read in every native scalar entry. -/
theorem matrixExp_entry_hasDerivAt (A : SpinMatrix) (z : ℂ) (i j : SpinIndex) :
    HasDerivAt (fun w => matrixExp A w i j) ((A * matrixExp A z) i j) z := by
  change HasDerivAt (fun w => entryCLM i j (matrixExp A w))
    (entryCLM i j (A * matrixExp A z)) z
  exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const' A z)

private theorem matrixExp_analytic (A : SpinMatrix) (z : ℂ) :
    AnalyticAt ℂ (matrixExp A) z := by
  let L : ℂ →L[ℂ] SpinMatrix := (ContinuousLinearMap.id ℂ ℂ).smulRight A
  exact AnalyticAt.comp (f := fun w : ℂ => L w) (g := fun M : SpinMatrix => NormedSpace.exp M)
    (NormedSpace.exp_analytic (𝕂 := ℂ) (L z)) (L.analyticAt z)

theorem matrixExp_entry_analytic (A : SpinMatrix) (z : ℂ) (i j : SpinIndex) :
    AnalyticAt ℂ (fun w => matrixExp A w i j) z := by
  change AnalyticAt ℂ (fun w => entryCLM i j (matrixExp A w)) z
  exact AnalyticAt.comp (f := matrixExp A) (g := fun M : SpinMatrix => entryCLM i j M)
    ((entryCLM i j).analyticAt (matrixExp A z)) (matrixExp_analytic A z)

/-- Literal 2x2 Wronskian. No general det_exp theorem or determinant
preservation witness is assumed. This identity holds without TraceFree. -/
theorem matrixExp_det_hasDerivAt (A : SpinMatrix) (z : ℂ) :
    HasDerivAt (fun w => (matrixExp A w).det)
      ((A 0 0 + A 1 1) * (matrixExp A z).det) z := by
  have h00 := matrixExp_entry_hasDerivAt A z 0 0
  have h01 := matrixExp_entry_hasDerivAt A z 0 1
  have h10 := matrixExp_entry_hasDerivAt A z 1 0
  have h11 := matrixExp_entry_hasDerivAt A z 1 1
  have h := (h00.fun_mul h11).fun_sub (h01.fun_mul h10)
  have halg :
      ((A * matrixExp A z) 0 0 * matrixExp A z 1 1 +
        matrixExp A z 0 0 * (A * matrixExp A z) 1 1) -
      ((A * matrixExp A z) 0 1 * matrixExp A z 1 0 +
        matrixExp A z 0 1 * (A * matrixExp A z) 1 0) =
      (A 0 0 + A 1 1) * (matrixExp A z).det := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
    ring
  simpa only [Matrix.det_fin_two] using! h.congr_deriv halg

/-- Every tracefree ORIGINAL matrix has determinant-one exponential at ALL
complex times,proved by derivative constancy and the initialized value. -/
theorem matrixExp_det_one (A : SpinMatrix) (hA : TraceFree A) (z : ℂ) :
    (matrixExp A z).det = 1 := by
  have htrace : A 0 0 + A 1 1 = 0 := by
    simpa only [TraceFree,Fin.sum_univ_two] using hA
  have hd (w : ℂ) : HasDerivAt (fun u => (matrixExp A u).det) 0 w := by
    simpa only [htrace,zero_mul] using matrixExp_det_hasDerivAt A w
  have h := is_const_of_deriv_eq_zero (f := fun w : ℂ => (matrixExp A w).det)
    (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) z 0
  simpa only [matrixExp_zero,Matrix.det_one] using h

/-- A constructed ACTUAL determinant-one factor,not a GL/quotient surrogate. -/
def factorExp (A : SpinMatrix) (hA : TraceFree A) (z : ℂ) : Factor :=
  ⟨matrixExp A z,matrixExp_det_one A hA z⟩

theorem factorExp_zero (A : SpinMatrix) (hA : TraceFree A) : factorExp A hA 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change matrixExp A 0 i j = (1 : SpinMatrix) i j
  rw [matrixExp_zero]

theorem factorExp_add (A : SpinMatrix) (hA : TraceFree A) (z w : ℂ) :
    factorExp A hA (z+w) = factorExp A hA z * factorExp A hA w := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change matrixExp A (z+w) i j = (matrixExp A z * matrixExp A w) i j
  rw [matrixExp_add]

theorem factorExp_neg (A : SpinMatrix) (hA : TraceFree A) (z : ℂ) :
    factorExp A hA (-z) = (factorExp A hA z)⁻¹ := by
  have h : factorExp A hA z * factorExp A hA (-z) = 1 := by
    rw [← factorExp_add,add_neg_cancel,factorExp_zero]
  have h' := congrArg (fun p : Factor => (factorExp A hA z)⁻¹ * p) h
  simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_one] using h'

theorem factorExp_entry_analytic (A : SpinMatrix) (hA : TraceFree A) (z : ℂ) (i j : SpinIndex) :
    AnalyticAt ℂ (fun w => factorExp A hA w i j) z := matrixExp_entry_analytic A z i j

theorem factorExp_entry_hasDerivAt (A : SpinMatrix) (hA : TraceFree A) (z : ℂ) (i j : SpinIndex) :
    HasDerivAt (fun w => factorExp A hA w i j) ((A * matrixExp A z) i j) z :=
  matrixExp_entry_hasDerivAt A z i j

theorem factorExp_entry_tangent (A : SpinMatrix) (hA : TraceFree A) (i j : SpinIndex) :
    HasDerivAt (fun w => factorExp A hA w i j) (A i j) 0 := by
  simpa only [matrixExp_zero,Matrix.mul_one] using factorExp_entry_hasDerivAt A hA 0 i j

/-- BOTH original Spin factors and their full labels remain present. -/
def spinExp (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E) (z : ℂ) : Spin :=
  (factorExp D hD z,factorExp E hE z)

theorem spinExp_zero (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E) :
    spinExp D E hD hE 0 = 1 := by
  exact Prod.ext (factorExp_zero D hD) (factorExp_zero E hE)

theorem spinExp_add (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E) (z w : ℂ) :
    spinExp D E hD hE (z+w) = spinExp D E hD hE z * spinExp D E hD hE w := by
  exact Prod.ext (factorExp_add D hD z w) (factorExp_add E hE z w)

theorem spinExp_neg (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E) (z : ℂ) :
    spinExp D E hD hE (-z) = (spinExp D E hD hE z)⁻¹ := by
  exact Prod.ext (factorExp_neg D hD z) (factorExp_neg E hE z)

theorem spinExp_entry_analytic (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (z : ℂ) (i j : SpinIndex) :
    AnalyticAt ℂ (fun w => (spinExp D E hD hE w).1 i j) z ∧
      AnalyticAt ℂ (fun w => (spinExp D E hD hE w).2 i j) z :=
  ⟨factorExp_entry_analytic D hD z i j,factorExp_entry_analytic E hE z i j⟩

theorem spinExp_entry_tangent (D E : SpinMatrix) (hD : TraceFree D) (hE : TraceFree E)
    (i j : SpinIndex) :
    HasDerivAt (fun w => (spinExp D E hD hE w).1 i j) (D i j) 0 ∧
      HasDerivAt (fun w => (spinExp D E hD hE w).2 i j) (E i j) 0 :=
  ⟨factorExp_entry_tangent D hD i j,factorExp_entry_tangent E hE i j⟩

end ProjectiveTwistorEinsteinGerms.OriginalSpinExponential
