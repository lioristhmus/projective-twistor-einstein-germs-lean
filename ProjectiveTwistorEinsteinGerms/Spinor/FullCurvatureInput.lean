module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualWeylPrefix

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FullCurvatureInput

open FixedTangent Spinor MvPolynomial BiTensorDiagonal
open AveragedTensorDiagonal BiPrefixAssembly TwoSpinSlotAction TwoSpinPolynomialAction
open WeylFreeIndexSource CurvatureEpsilonFormula
open scoped BigOperators

/-- The ORIGINAL two spin-matrix actions, on the SAME full target,
with independent full positive/negative curvature inputs and Lambda. -/
def fullK (n m : ℕ) (V : FreePlus ℂ 0) (W : FreeMinus ℂ 0) (Λ : ℂ)
    (T : MixedInput ℂ n m) (a b : Index) : MixedInput ℂ n m :=
  averagedTensor n m
    (leftAction (plusWeyl (plusZeroLinearEquiv ℂ V) a b + Λ • plusScalar a b) (tensorArray n m T) +
      rightAction (minusWeyl (minusZeroLinearEquiv ℂ W) a b + Λ • minusScalar a b) (tensorArray n m T))

/-- The original all-slot curvature action followed by the original
factorial prefix average; this is an actual tensor family. -/
def fullInput (n m : ℕ) (V : FreePlus ℂ 0) (W : FreeMinus ℂ 0) (Λ : ℂ)
    (T : MixedInput ℂ n m) (a : Index) : MixedInput ℂ (n + 1) (m + 1) :=
  averagedTensor (n + 1) (m + 1)
    (prefixArray n m (fun c d => tensorArray n m (fullK n m V W Λ T (c, d) a)))

theorem joint_fullK (n m : ℕ) (V : FreePlus ℂ 0) (W : FreeMinus ℂ 0) (Λ : ℂ)
    (T : MixedInput ℂ n m) (a b : Index) :
    jointDiagonal n m (fullK n m V W Λ T a b) =
      leftPolynomialAction (plusWeyl (plusZeroLinearEquiv ℂ V) a b + Λ • plusScalar a b)
        (jointDiagonal n m T) +
      rightPolynomialAction (minusWeyl (minusZeroLinearEquiv ℂ W) a b + Λ • minusScalar a b)
        (jointDiagonal n m T) := by
  rw [fullK, joint_averagedTensor, ← arrayDiagonalLinear_apply, map_add]
  simp only [arrayDiagonalLinear_apply, arrayDiagonal_left, arrayDiagonal_right, arrayDiagonal_actual]

theorem joint_fullInput (n m : ℕ) (V : FreePlus ℂ 0) (W : FreeMinus ℂ 0) (Λ : ℂ)
    (T : MixedInput ℂ n m) (a : Index) :
    jointDiagonal (n + 1) (m + 1) (fullInput n m V W Λ T a) =
      prefixTau (fun b c =>
        leftPolynomialAction (plusWeyl (plusZeroLinearEquiv ℂ V) b c + Λ • plusScalar b c)
          (jointDiagonal n m T) +
        rightPolynomialAction (minusWeyl (minusZeroLinearEquiv ℂ W) b c + Λ • minusScalar b c)
          (jointDiagonal n m T)) a := by
  rw [fullInput, joint_averagedTensor, arrayDiagonal_prefix]
  simp_rw [arrayDiagonal_actual, joint_fullK]
  rfl

end ProjectiveTwistorEinsteinGerms.FullCurvatureInput
end
