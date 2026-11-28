module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCRawRestoration
public import ProjectiveTwistorEinsteinGerms.Spinor.BiLowerStripPolynomial
public import ProjectiveTwistorEinsteinGerms.Spinor.BiOutputTransfer
public import ProjectiveTwistorEinsteinGerms.Spinor.QuadraticAlternatingAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ABCRestoredPrefix

open FixedTangent Spinor MvPolynomial ActualABCAssembly TensorUpperIsometry
open BiTensorDiagonal BiTensorDifferentiation BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open QuadraticAlternatingAction
open scoped BigOperators

/-- The literal coefficient-one ORIGINAL J-star-tau polynomial sum on
an arbitrary restored A family is exactly the local transfer formula.
All original full tensor components and both independent free indices
are retained; no homogeneity or source identity is supplied as a premise. -/
theorem A_prefix (n m : ℕ) (F : Index → MixedInput ℂ n (m + 2)) (a : Index) :
    (∑ c : SpinIndex, ∑ d : SpinIndex,
      C (X c) * X d * jointDiagonal (n + 1) (m + 1) (restoreA n m (F (c, d)) a)) =
      lowerLeft (transferRight (m + 2)
        (fun d => contractLeft (fun c => jointDiagonal n (m + 2) (F (c, d)))) a.2) a.1 := by
  rcases a with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, restoreA, TensorLowerNorm.joint_lower, joint_rightUpper,
      BiLowerStripPolynomial.rightNormalized_single, transferRight, contractRight,
      contractLeft, lowerLeft, map_add, complex_smul] <;> ring

end ProjectiveTwistorEinsteinGerms.ABCRestoredPrefix
end
