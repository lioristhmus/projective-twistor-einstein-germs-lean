module

public import ProjectiveTwistorEinsteinGerms.Spinor.QuadraticAlternatingAction
public import ProjectiveTwistorEinsteinGerms.Spinor.BinaryAlternatingDiagram
public import ProjectiveTwistorEinsteinGerms.Spinor.CurvatureEpsilonFormula

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.WeylAlternatingDiagram

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal BiTensorDifferentiation
open ActualBiTensorSelection QuadraticAlternatingAction TwoSpinPolynomialAction
open BinaryAlternatingDiagram ActualContractionTensor
open TwoSpinSlotAction AveragedTensorDiagonal
open scoped BigOperators

def WeylMatrix (ψ : SymmetricFour ℂ) (a b : SpinIndex) : SpinIndex → SpinIndex → ℂ :=
  fun j d => component ψ a b j d

theorem WeylMatrix_symmetric (ψ : SymmetricFour ℂ) (a b : SpinIndex) :
    ∀ i j, WeylMatrix ψ a b i j = WeylMatrix ψ a b j i := by
  intro i j
  exact component_swap23 ψ a b j i

/-- These are two literal normalized slot selections of the ORIGINAL input. -/
def selectedPlus (U : FreePlus ℂ 0) (a b : SpinIndex) : MixedInput ℂ 2 0 :=
  selectedLeft 4 0 [a, b] U

def selectedMinus (U : FreeMinus ℂ 0) (a b : SpinIndex) : MixedInput ℂ 0 2 :=
  selectedRight 0 4 [a, b] U

theorem selectedPlus_components (U : FreePlus ℂ 0) (a b : SpinIndex)
    (s : Fin 2 → SpinIndex) :
    leftComponents 2 0 (selectedPlus U a b) default s =
      component (plusZeroLinearEquiv ℂ U) a b (s 0) (s 1) := by
  calc
    _ = selectComponents 4 [a, b] (leftComponents 4 0 U default) s :=
      selectedLeft_components 4 0 [a, b] U s default
    _ = _ := ?_
  rw [component_eq_record, plusZero_record]
  change mixedComponent ℂ 4 0 (onesCount (Fin.cons a (Fin.cons b s)))
    (onesCount (default : Fin 0 → SpinIndex)) U = _
  have hc : onesCount (Fin.cons a (Fin.cons b s)) = countIndex a b (s 0) (s 1) := by
    apply Fin.ext
    simp [onesCount, countIndex, Fin.sum_univ_succ, Nat.add_assoc]
  rw [hc]
  rfl

theorem selectedMinus_components (U : FreeMinus ℂ 0) (a b : SpinIndex)
    (s : Fin 2 → SpinIndex) :
    rightComponents 0 2 (selectedMinus U a b) default s =
      component (minusZeroLinearEquiv ℂ U) a b (s 0) (s 1) := by
  calc
    _ = selectComponents 4 [a, b] (rightComponents 0 4 U default) s :=
      selectedRight_components 0 4 [a, b] U default s
    _ = _ := ?_
  rw [component_eq_record, minusZero_record]
  change mixedComponent ℂ 0 4 (onesCount (default : Fin 0 → SpinIndex))
    (onesCount (Fin.cons a (Fin.cons b s))) U = _
  have hc : onesCount (Fin.cons a (Fin.cons b s)) = countIndex a b (s 0) (s 1) := by
    apply Fin.ext
    simp [onesCount, countIndex, Fin.sum_univ_succ, Nat.add_assoc]
  rw [hc]
  rfl

theorem diagonalOver_two {R : Type*} [CommRing R] (S : SpinIndex → SpinIndex → R) :
    diagonalOver 2 (fun s => S (s 0) (s 1)) =
      ∑ i : SpinIndex, ∑ j : SpinIndex, C (S i j) * X i * X j := by
  rw [SingleSpinPolynomialAction.diagonal_succ]
  simp_rw [SingleSpinPolynomialAction.diagonal_succ]
  simp [diagonalOver, slotExponent, Fin.sum_univ_two]
  ring

theorem joint_zero_right (n : ℕ) (U : MixedInput ℂ n 0) :
    jointDiagonal n 0 U = C (diagonal n (leftComponents n 0 U default)) := by
  simp [jointDiagonal, diagonalOver, slotExponent]
  exact congrArg (fun t : Fin 0 → SpinIndex => diagonal n (leftComponents n 0 U t))
    (Subsingleton.elim _ _)

theorem joint_zero_left (m : ℕ) (U : MixedInput ℂ 0 m) :
    jointDiagonal 0 m U = diagonalOver m (fun t => C (rightComponents 0 m U default t)) := by
  unfold jointDiagonal
  apply congrArg (diagonalOver m)
  funext t
  simp [diagonal, leftComponents, rightComponents]
  exact congrArg (fun s : Fin 0 → SpinIndex =>
    mixedComponent ℂ 0 m (onesCount s) (onesCount t) U) (Subsingleton.elim _ _)

theorem joint_selectedPlus (U : FreePlus ℂ 0) (a b : SpinIndex) :
    jointDiagonal 2 0 (selectedPlus U a b) =
      C (quadratic (WeylMatrix (plusZeroLinearEquiv ℂ U) a b)) := by
  rw [joint_zero_right]
  apply congrArg C
  rw [← diagonalOver_complex]
  have hc : leftComponents 2 0 (selectedPlus U a b) default =
      fun s => WeylMatrix (plusZeroLinearEquiv ℂ U) a b (s 0) (s 1) := by
    funext s
    exact selectedPlus_components U a b s
  rw [hc, diagonalOver_two]
  rfl

def rightQuadratic (S : SpinIndex → SpinIndex → ℂ) : BiPoly :=
  ∑ i : SpinIndex, ∑ j : SpinIndex, C (C (S i j)) * X i * X j

theorem joint_selectedMinus (U : FreeMinus ℂ 0) (a b : SpinIndex) :
    jointDiagonal 0 2 (selectedMinus U a b) =
      rightQuadratic (WeylMatrix (minusZeroLinearEquiv ℂ U) a b) := by
  rw [joint_zero_left]
  have hc : (fun t => (C (rightComponents 0 2 (selectedMinus U a b) default t) : Poly)) =
      fun t => (C (WeylMatrix (minusZeroLinearEquiv ℂ U) a b (t 0) (t 1)) : Poly) := by
    funext t
    rw [selectedMinus_components]
    rfl
  rw [hc]
  exact diagonalOver_two (fun i j => (C (WeylMatrix (minusZeroLinearEquiv ℂ U) a b i j) : Poly))

theorem leftNormalized_C (n : ℕ) (w : List SpinIndex) (P : Poly) :
    leftNormalized n w (C P) = C (NormalizedLowerProduct.normalized n w P) :=
  liftCoefficients_monomial (normalizedLinear n w) 0 P

theorem selectedPlus_gradient (U : FreePlus ℂ 0) (a b c : SpinIndex) :
    leftNormalized 2 [c] (jointDiagonal 2 0 (selectedPlus U a b)) =
      C (linear (WeylMatrix (plusZeroLinearEquiv ℂ U) a b) c) := by
  rw [joint_selectedPlus, leftNormalized_C,
    normalized_quadratic _ (WeylMatrix_symmetric _ _ _)]

theorem rightNormalized_quadratic (S : SpinIndex → SpinIndex → ℂ)
    (hS : ∀ i j, S i j = S j i) (c : SpinIndex) :
    rightNormalized 2 [c] (rightQuadratic S) =
      linear (fun i j => C (S i j) : Matrix SpinIndex SpinIndex Poly) c := by
  have hs := hS 1 0
  have hd : pderiv c (rightQuadratic S) = (2 : ℂ) •
      linear (fun i j => C (S i j) : Matrix SpinIndex SpinIndex Poly) c := by
    fin_cases c <;>
      norm_num [rightQuadratic, linear, Fin.sum_univ_two, hs, complex_smul] <;>
        simp only [map_ofNat] <;> ring
  norm_num [rightNormalized, rightWordDerivative, hd, smul_smul]

theorem selectedMinus_gradient (U : FreeMinus ℂ 0) (a b c : SpinIndex) :
    rightNormalized 2 [c] (jointDiagonal 0 2 (selectedMinus U a b)) =
      linear (fun i j => C (WeylMatrix (minusZeroLinearEquiv ℂ U) a b i j) :
        Matrix SpinIndex SpinIndex Poly) c := by
  rw [joint_selectedMinus, rightNormalized_quadratic _ (WeylMatrix_symmetric _ _ _)]

def leftInputs (n m : ℕ) (S : MixedInput ℂ 2 0) (T : MixedInput ℂ n m) :
    ∀ v : Fin 2, MixedInput ℂ (![2, n] v) (![0, m] v) :=
  Fin.cases S (Fin.cases T (fun j => Fin.elim0 j))

def rightInputs (n m : ℕ) (S : MixedInput ℂ 0 2) (T : MixedInput ℂ n m) :
    ∀ v : Fin 2, MixedInput ℂ (![0, n] v) (![2, m] v) :=
  Fin.cases S (Fin.cases T (fun j => Fin.elim0 j))

/-- The exact selected ORIGINAL Weyl source is the literal normalized
first-to-second epsilon edge, with coefficient minus the target degree. -/
theorem selected_plus_edge (U : FreePlus ℂ 0) (a b : SpinIndex) (n m : ℕ)
    (hn : 1 ≤ n) (T : MixedInput ℂ n m) :
    leftPolynomialAction (raised (WeylMatrix (plusZeroLinearEquiv ℂ U) a b))
      (jointDiagonal n m T) =
      -(n : ℂ) • jointDiagonal _ _ (diagram forward empty ![2, n] ![0, m]
        (leftInputs n m (selectedPlus U a b) T)) := by
  have he : jointDiagonal _ _ (diagram forward empty ![2, n] ![0, m]
      (leftInputs n m (selectedPlus U a b) T)) =
      ∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d •
        (leftNormalized 2 [c] (jointDiagonal 2 0 (selectedPlus U a b)) *
          leftNormalized n [d] (jointDiagonal n m T)) :=
    joint_forward ![2, n] ![0, m] (by change 1 ≤ 2; decide) hn
      (leftInputs n m (selectedPlus U a b) T)
  rw [left_action_normalized _ n (by omega), he]
  simp_rw [selectedPlus_gradient]

theorem selected_minus_edge (U : FreeMinus ℂ 0) (a b : SpinIndex) (n m : ℕ)
    (hm : 1 ≤ m) (T : MixedInput ℂ n m) :
    rightPolynomialAction (raised (WeylMatrix (minusZeroLinearEquiv ℂ U) a b))
      (jointDiagonal n m T) =
      -(m : ℂ) • jointDiagonal _ _ (diagram empty forward ![0, n] ![2, m]
        (rightInputs n m (selectedMinus U a b) T)) := by
  have he : jointDiagonal _ _ (diagram empty forward ![0, n] ![2, m]
      (rightInputs n m (selectedMinus U a b) T)) =
      ∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d •
        (rightNormalized 2 [c] (jointDiagonal 0 2 (selectedMinus U a b)) *
          rightNormalized m [d] (jointDiagonal n m T)) :=
    joint_forward_right ![0, n] ![2, m] (by change 1 ≤ 2; decide) hm
      (rightInputs n m (selectedMinus U a b) T)
  rw [right_action_normalized _ m (by omega), he]
  simp_rw [selectedMinus_gradient]

theorem plusWeyl_raised (U : FreePlus ℂ 0) (a b : Index) :
    CurvatureEpsilonFormula.plusWeyl (plusZeroLinearEquiv ℂ U) a b =
      epsilonLower a.2 b.2 • raised (WeylMatrix (plusZeroLinearEquiv ℂ U) a.1 b.1) := by
  funext i j
  simp [CurvatureEpsilonFormula.plusWeyl, raised, WeylMatrix]

theorem minusWeyl_raised (U : FreeMinus ℂ 0) (a b : Index) :
    CurvatureEpsilonFormula.minusWeyl (minusZeroLinearEquiv ℂ U) a b =
      epsilonLower a.1 b.1 • raised (WeylMatrix (minusZeroLinearEquiv ℂ U) a.2 b.2) := by
  funext i j
  simp [CurvatureEpsilonFormula.minusWeyl, raised, WeylMatrix]

theorem left_action_smul (z : ℂ) (A : SpinConnectionAlgebra.SpinMatrix) (P : BiPoly) :
    leftPolynomialAction (z • A) P = z • leftPolynomialAction A P := by
  apply MvPolynomial.ext
  intro e
  change SingleSpinPolynomialAction.polynomialAction (z • A) (P.coeff e) =
    z • SingleSpinPolynomialAction.polynomialAction A (P.coeff e)
  simp [SingleSpinPolynomialAction.polynomialAction, Fin.sum_univ_two,
    Derivation.smul_apply, ← C_mul']
  ring

theorem right_action_smul (z : ℂ) (A : SpinConnectionAlgebra.SpinMatrix) (P : BiPoly) :
    rightPolynomialAction (z • A) P = z • rightPolynomialAction A P := by
  simp [rightPolynomialAction, SingleSpinPolynomialAction.polynomialAction,
    Fin.sum_univ_two, complex_smul]
  ring

/-- Exact original Weyl coefficient, including the other-spin epsilon. -/
theorem plusWeyl_edge (U : FreePlus ℂ 0) (a b : Index) (n m : ℕ)
    (hn : 1 ≤ n) (T : MixedInput ℂ n m) :
    leftPolynomialAction (CurvatureEpsilonFormula.plusWeyl (plusZeroLinearEquiv ℂ U) a b)
      (jointDiagonal n m T) =
      (-(n : ℂ) * epsilonLower a.2 b.2) •
        jointDiagonal _ _ (diagram forward empty ![2, n] ![0, m]
          (leftInputs n m (selectedPlus U a.1 b.1) T)) := by
  rw [plusWeyl_raised, left_action_smul, selected_plus_edge U a.1 b.1 n m hn T,
    smul_smul, mul_comm]

theorem minusWeyl_edge (U : FreeMinus ℂ 0) (a b : Index) (n m : ℕ)
    (hm : 1 ≤ m) (T : MixedInput ℂ n m) :
    rightPolynomialAction (CurvatureEpsilonFormula.minusWeyl (minusZeroLinearEquiv ℂ U) a b)
      (jointDiagonal n m T) =
      (-(m : ℂ) * epsilonLower a.1 b.1) •
        jointDiagonal _ _ (diagram empty forward ![0, n] ![2, m]
          (rightInputs n m (selectedMinus U a.2 b.2) T)) := by
  rw [minusWeyl_raised, right_action_smul, selected_minus_edge U a.2 b.2 n m hm T,
    smul_smul, mul_comm]

theorem left_action_rank_zero (A : SpinConnectionAlgebra.SpinMatrix) (m : ℕ)
    (T : MixedInput ℂ 0 m) : leftPolynomialAction A (jointDiagonal 0 m T) = 0 := by
  rw [← arrayDiagonal_actual, ← arrayDiagonal_left]
  have hz : leftAction A (tensorArray 0 m T) = 0 := by
    funext s t
    simp [leftAction]
  rw [hz, ← arrayDiagonalLinear_apply, map_zero]

theorem right_action_rank_zero (A : SpinConnectionAlgebra.SpinMatrix) (n : ℕ)
    (T : MixedInput ℂ n 0) : rightPolynomialAction A (jointDiagonal n 0 T) = 0 := by
  rw [← arrayDiagonal_actual, ← arrayDiagonal_right]
  have hz : rightAction A (tensorArray n 0 T) = 0 := by
    funext s t
    simp [rightAction]
  rw [hz, ← arrayDiagonalLinear_apply, map_zero]

end ProjectiveTwistorEinsteinGerms.WeylAlternatingDiagram
end
