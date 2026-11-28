module

public import ProjectiveTwistorEinsteinGerms.Spinor.HighestSpinPolynomialAction
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCurvatureRecordAction
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCurvatureEpsilonBridge

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalKPolynomialSource

open FixedTangent Spinor HighestCurvature FiniteCurvature BiTensorDiagonal
open OriginalHorizontalQRecursion OriginalCurvatureRecordAction OriginalCurvatureEpsilonBridge
open HighestSpinPolynomialAction TwoSpinPolynomialAction

theorem spinPlus_epsilon (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) :
    spinPlus U Λ a b =
      CurvatureEpsilonFormula.plusWeyl (plusZeroLinearEquiv ℂ (U 0).1) a b +
        Λ • CurvatureEpsilonFormula.plusScalar a b := by
  funext i j
  exact alpha_original U Λ a b i j

theorem spinMinus_epsilon (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) :
    spinMinus U Λ a b =
      CurvatureEpsilonFormula.minusWeyl (minusZeroLinearEquiv ℂ (U 0).2) a b +
        Λ • CurvatureEpsilonFormula.minusScalar a b := by
  funext i j
  exact beta_original U Λ a b i j

/-- The ORIGINAL K source acts in every slot of the SAME U_r.
The joint polynomial retains all ordered components and their multiplicities. -/
theorem joint_Kplus (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index) :
    jointDiagonal (r + 4) r (Kplus U Λ r a b) =
      leftPolynomialAction (spinPlus U Λ a b) (jointDiagonal (r + 4) r (U r).1) +
        rightPolynomialAction (spinMinus U Λ a b) (jointDiagonal (r + 4) r (U r).1) := by
  rw [Kplus_free_record]
  exact joint_plusInputAction _ _ r (U r).1

theorem joint_Kminus (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index) :
    jointDiagonal r (r + 4) (Kminus U Λ r a b) =
      leftPolynomialAction (spinPlus U Λ a b) (jointDiagonal r (r + 4) (U r).2) +
        rightPolynomialAction (spinMinus U Λ a b) (jointDiagonal r (r + 4) (U r).2) := by
  rw [Kminus_free_record]
  exact joint_minusInputAction _ _ r (U r).2

theorem joint_Kplus_epsilon (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index) :
    jointDiagonal (r + 4) r (Kplus U Λ r a b) =
      leftPolynomialAction
        (CurvatureEpsilonFormula.plusWeyl (plusZeroLinearEquiv ℂ (U 0).1) a b +
          Λ • CurvatureEpsilonFormula.plusScalar a b) (jointDiagonal (r + 4) r (U r).1) +
      rightPolynomialAction
        (CurvatureEpsilonFormula.minusWeyl (minusZeroLinearEquiv ℂ (U 0).2) a b +
          Λ • CurvatureEpsilonFormula.minusScalar a b) (jointDiagonal (r + 4) r (U r).1) := by
  rw [joint_Kplus, spinPlus_epsilon, spinMinus_epsilon]

theorem joint_Kminus_epsilon (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index) :
    jointDiagonal r (r + 4) (Kminus U Λ r a b) =
      leftPolynomialAction
        (CurvatureEpsilonFormula.plusWeyl (plusZeroLinearEquiv ℂ (U 0).1) a b +
          Λ • CurvatureEpsilonFormula.plusScalar a b) (jointDiagonal r (r + 4) (U r).2) +
      rightPolynomialAction
        (CurvatureEpsilonFormula.minusWeyl (minusZeroLinearEquiv ℂ (U 0).2) a b +
          Λ • CurvatureEpsilonFormula.minusScalar a b) (jointDiagonal r (r + 4) (U r).2) := by
  rw [joint_Kminus, spinPlus_epsilon, spinMinus_epsilon]

end ProjectiveTwistorEinsteinGerms.OriginalKPolynomialSource
end
