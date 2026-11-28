module

public import ProjectiveTwistorEinsteinGerms.Spinor.WeylFreeIndexSource
public import ProjectiveTwistorEinsteinGerms.Spinor.BiPrefixAssembly

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualWeylPrefix

open FixedTangent Spinor WeylFreeIndexSource CurvatureEpsilonFormula
open BiTensorDiagonal BiPrefixAssembly AveragedTensorDiagonal
open TwoSpinSlotAction TwoSpinPolynomialAction BiLowerStripPolynomial
open scoped BigOperators

/-- The original all-slot action followed by the SAME factorial average. -/
def plusK (ψ : SymmetricFour ℂ) (n m : ℕ) (T : MixedInput ℂ n m) (a b : Index) :
    MixedInput ℂ n m :=
  averagedTensor n m (leftAction (plusWeyl ψ a b) (tensorArray n m T))

def minusK (χ : SymmetricFour ℂ) (n m : ℕ) (T : MixedInput ℂ n m) (a b : Index) :
    MixedInput ℂ n m :=
  averagedTensor n m (rightAction (minusWeyl χ a b) (tensorArray n m T))

theorem joint_plusK (ψ : SymmetricFour ℂ) (n m : ℕ) (T : MixedInput ℂ n m) (a b : Index) :
    jointDiagonal n m (plusK ψ n m T a b) =
      leftPolynomialAction (plusWeyl ψ a b) (jointDiagonal n m T) := by
  rw [plusK, joint_averagedTensor, arrayDiagonal_left, arrayDiagonal_actual]

theorem joint_minusK (χ : SymmetricFour ℂ) (n m : ℕ) (T : MixedInput ℂ n m) (a b : Index) :
    jointDiagonal n m (minusK χ n m T a b) =
      rightPolynomialAction (minusWeyl χ a b) (jointDiagonal n m T) := by
  rw [minusK, joint_averagedTensor, arrayDiagonal_right, arrayDiagonal_actual]

/-- The actual regrouped array of J-star tau, without curvature/Spencer imports. -/
def plusInput (ψ : SymmetricFour ℂ) (n m : ℕ) (T : MixedInput ℂ n m) :
    Index → MixedInput ℂ (n + 1) (m + 1) :=
  fun a => averagedTensor (n + 1) (m + 1)
    (prefixArray n m (fun c d => tensorArray n m (plusK ψ n m T (c, d) a)))

def minusInput (χ : SymmetricFour ℂ) (n m : ℕ) (T : MixedInput ℂ n m) :
    Index → MixedInput ℂ (n + 1) (m + 1) :=
  fun a => averagedTensor (n + 1) (m + 1)
    (prefixArray n m (fun c d => tensorArray n m (minusK χ n m T (c, d) a)))

theorem joint_plusInput (ψ : SymmetricFour ℂ) (n m : ℕ) (T : MixedInput ℂ n m) (a : Index) :
    jointDiagonal (n + 1) (m + 1) (plusInput ψ n m T a) =
      lowerRight (plusResidual ψ (jointDiagonal n m T) a.1) a.2 := by
  rw [plusInput, joint_averagedTensor, arrayDiagonal_prefix]
  simp_rw [arrayDiagonal_actual, joint_plusK]
  exact prefixTau_plusWeyl ψ (jointDiagonal n m T) a

theorem joint_minusInput (χ : SymmetricFour ℂ) (n m : ℕ) (T : MixedInput ℂ n m) (a : Index) :
    jointDiagonal (n + 1) (m + 1) (minusInput χ n m T a) =
      lowerLeft (minusResidual χ (jointDiagonal n m T) a.2) a.1 := by
  rw [minusInput, joint_averagedTensor, arrayDiagonal_prefix]
  simp_rw [arrayDiagonal_actual, joint_minusK]
  exact prefixTau_minusWeyl χ (jointDiagonal n m T) a

end ProjectiveTwistorEinsteinGerms.ActualWeylPrefix
end
