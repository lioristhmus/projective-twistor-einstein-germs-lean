module

public import ProjectiveTwistorEinsteinGerms.Spinor.ScalarLambdaABCMass
public import ProjectiveTwistorEinsteinGerms.Spinor.ScalarCurvaturePrefix

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ScalarLambdaSourceCoefficient

open FixedTangent Spinor MvPolynomial BiTensorDiagonal TensorAverageAdjoint
open ActualABCAssembly BiLowerStripPolynomial TwoSpinPolynomialAction
open ScalarTwoInputAtom ScalarLambdaABCMass ScalarCurvaturePrefix
open WeylFreeIndexSource CurvatureEpsilonFormula QuadraticAlternatingAction

/-- The explicit ORIGINAL two-input diagram/ABC coefficient has exactly
the original scalar-curvature free-index source readout, on arbitrary
complete target tensors and independently chosen Lambda. -/
theorem prefix_coefficient (n m : ℕ) (Λ : ℂ) (T : MixedInput ℂ n m) (a : Index) :
    jointDiagonal (n + 1) (m + 1)
      (ABCAtomicMass.assemble (curvature_payload n m) (inputs n m Λ T) a) =
      prefixTau (fun b a =>
        leftPolynomialAction (Λ • plusScalar b a) (jointDiagonal n m T) +
        rightPolynomialAction (Λ • minusScalar b a) (jointDiagonal n m T)) a := by
  rw [curvature_payload, assemble_payload, prefix_scalar_scaled_actual]
  rw [restoreC, TensorLowerNorm.joint_lower, TensorRightLowerNorm.joint_rightLower, joint_smul]
  rcases a with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [lowerLeft, lowerRight, complex_smul] <;> ring

private theorem scale_payload (n m : ℕ) :
    ABCSpencerMass.scale (curvature_payload n m) =
      payload (((((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) /
        (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - 1)) *
        (((n + m : ℕ) : ℂ) / 6)) n m := by
  simp [ABCSpencerMass.scale, curvature_payload, payload, smul_smul]

/-- The SAME coefficient action, with the original double-lower
Spencer rational coefficient, has the corresponding scalar multiple
of the original prefix source. Operator-image identity and native-K
specialization remain separately audited, not additional premises. -/
theorem scaled_prefix_coefficient (n m : ℕ) (Λ : ℂ) (T : MixedInput ℂ n m) (a : Index) :
    jointDiagonal (n + 1) (m + 1)
      (ABCAtomicMass.assemble (ABCSpencerMass.scale (curvature_payload n m)) (inputs n m Λ T) a) =
      ((((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) /
        (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - 1)) •
      prefixTau (fun b a =>
        leftPolynomialAction (Λ • plusScalar b a) (jointDiagonal n m T) +
        rightPolynomialAction (Λ • minusScalar b a) (jointDiagonal n m T)) a := by
  rw [scale_payload, assemble_payload, prefix_scalar_scaled_actual]
  rw [restoreC, TensorLowerNorm.joint_lower, TensorRightLowerNorm.joint_rightLower, joint_smul]
  rcases a with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [lowerLeft, lowerRight, complex_smul] <;> ring

end ProjectiveTwistorEinsteinGerms.ScalarLambdaSourceCoefficient
end
