module

public import ProjectiveTwistorEinsteinGerms.Curvature.ChiralCurvatureAction
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpinOriginalChiralContraction

open FixedTangent SpinConnectionAlgebra FullSpinGroup ChiralCurvatureAction
open scoped BigOperators

def fourIndex : (Fin 4 → SpinIndex) ≃ SpinIndex × SpinIndex × SpinIndex × SpinIndex where
  toFun q := (q 0,q 1,q 2,q 3)
  invFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv q := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a,b,c,d⟩
    rfl

theorem sum_four (F : (Fin 4 → SpinIndex) → ℂ) :
    (∑ q : Fin 4 → SpinIndex,F q) =
      ∑ a : SpinIndex,∑ b : SpinIndex,∑ c : SpinIndex,∑ d : SpinIndex,F ![a,b,c,d] := by
  calc
    _ = ∑ p : SpinIndex × SpinIndex × SpinIndex × SpinIndex,F (fourIndex.symm p) :=
      Fintype.sum_equiv fourIndex _ _ (fun q => by simp)
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rfl

/-- Exact finite covariant matrix pullback on ALL four independent original slots. -/
def fourPullback (A : SpinMatrix) (F : (Fin 4 → SpinIndex) → ℂ) :
    (Fin 4 → SpinIndex) → ℂ :=
  fun p => ∑ q : Fin 4 → SpinIndex, (∏ s : Fin 4,A (q s) (p s)) * F q

/-- The original -1/4 and both upper epsilon pairs are retained,for EVERY array. -/
theorem contraction_matrix (A : SpinMatrix) (F : (Fin 4 → SpinIndex) → ℂ) :
    contraction (fourPullback A F) = A.det^2 * contraction F := by
  classical
  norm_num [contraction,fourPullback,sum_four,Fin.prod_univ_four,Fin.sum_univ_two,
    Matrix.det_fin_two,epsilonUpper,epsilonLower]
  ring

/-- Genuine finite Spin invariance,without a pure/free/curvature symmetry premise. -/
theorem contraction_factor (A : Factor) (F : (Fin 4 → SpinIndex) → ℂ) :
    contraction (fourPullback (A : SpinMatrix) F) = contraction F := by
  rw [contraction_matrix,A.det_coe,one_pow,one_mul]

end ProjectiveTwistorEinsteinGerms.FiniteSpinOriginalChiralContraction
