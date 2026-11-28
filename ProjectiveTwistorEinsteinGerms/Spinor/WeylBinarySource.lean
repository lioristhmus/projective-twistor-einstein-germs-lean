module

public import ProjectiveTwistorEinsteinGerms.Spinor.WeylBinaryAtoms

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.WeylBinarySource

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal BiTensorDifferentiation
open ActualBiTensorSelection QuadraticAlternatingAction WeylAlternatingDiagram
open WeylFreeIndexSource WeylBinaryAtoms BiLowerStripPolynomial
open scoped BigOperators

private theorem diagonalOver_three {R : Type*} [CommRing R]
    (S : SpinIndex → SpinIndex → SpinIndex → R) :
    diagonalOver 3 (fun s => S (s 0) (s 1) (s 2)) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, C (S a b c) * X a * X b * X c := by
  change diagonalOver 3 (fun s => S (s 0) (s 1) (s (Fin.succ (1 : Fin 2)))) = _
  rw [SingleSpinPolynomialAction.diagonal_succ]
  simp only [Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  simp_rw [SingleSpinPolynomialAction.diagonal_succ]
  simp only [Fin.cons_zero, Fin.cons_one]
  simp [diagonalOver, slotExponent, Fin.sum_univ_two]
  ring

theorem curvature_left_one (V : FreePlus ℂ 0) (a : SpinIndex) :
    leftNormalized 4 [a] (jointDiagonal 4 0 V) = C (weylCubic (plusZeroLinearEquiv ℂ V) a) := by
  rw [joint_left_normalized 4 0 [a] V (by change 1 ≤ 4; decide), joint_zero_right]
  apply congrArg C
  rw [← diagonalOver_complex]
  change diagonalOver 3 (leftComponents 3 0 (selectedLeft 4 0 [a] V) default) = _
  have h : leftComponents 3 0 (selectedLeft 4 0 [a] V) default =
      fun s => component (plusZeroLinearEquiv ℂ V) a (s 0) (s 1) (s 2) := by
    funext s
    calc
      _ = selectComponents 4 [a] (leftComponents 4 0 V default) s :=
        selectedLeft_components 4 0 [a] V s default
      _ = _ := ?_
    rw [component_eq_record, plusZero_record]
    change mixedComponent ℂ 4 0 (onesCount (Fin.cons a s))
      (onesCount (default : Fin 0 → SpinIndex)) V = _
    have hc : onesCount (Fin.cons a s) = countIndex a (s 0) (s 1) (s 2) := by
      apply Fin.ext
      simp [onesCount, countIndex, Fin.sum_univ_succ, Nat.add_assoc]
    rw [hc]
    rfl
  rw [h, diagonalOver_three]
  rfl

theorem curvature_left_two (V : FreePlus ℂ 0) (a c : SpinIndex) :
    leftNormalized 4 [a, c] (jointDiagonal 4 0 V) =
      C (weylSection (plusZeroLinearEquiv ℂ V) a c) := by
  rw [joint_left_normalized 4 0 [a, c] V (by change 2 ≤ 4; decide)]
  exact joint_selectedPlus V a c

theorem curvature_right_one (V : FreeMinus ℂ 0) (a : SpinIndex) :
    rightNormalized 4 [a] (jointDiagonal 0 4 V) =
      weylCubicRight (minusZeroLinearEquiv ℂ V) a := by
  rw [joint_right_normalized 0 4 [a] V (by change 1 ≤ 4; decide), joint_zero_left]
  change (diagonalOver 3 (fun s : Fin 3 → SpinIndex =>
    (C (rightComponents 0 3 (selectedRight 0 4 [a] V) default s) : Poly))) = _
  have h : (fun s : Fin 3 → SpinIndex =>
      (C (rightComponents 0 3 (selectedRight 0 4 [a] V) default s) : Poly)) =
      fun s => (C (component (minusZeroLinearEquiv ℂ V) a (s 0) (s 1) (s 2)) : Poly) := by
    funext s
    apply congrArg C
    calc
      _ = selectComponents 4 [a] (rightComponents 0 4 V default) s :=
        selectedRight_components 0 4 [a] V default s
      _ = _ := ?_
    rw [component_eq_record, minusZero_record]
    change mixedComponent ℂ 0 4 (onesCount (default : Fin 0 → SpinIndex))
      (onesCount (Fin.cons a s)) V = _
    have hc : onesCount (Fin.cons a s) = countIndex a (s 0) (s 1) (s 2) := by
      apply Fin.ext
      simp [onesCount, countIndex, Fin.sum_univ_succ, Nat.add_assoc]
    rw [hc]
    rfl
  rw [h]
  exact diagonalOver_three (fun b c d => (C (component (minusZeroLinearEquiv ℂ V) a b c d) : Poly))

theorem curvature_right_two (V : FreeMinus ℂ 0) (a c : SpinIndex) :
    rightNormalized 4 [a, c] (jointDiagonal 0 4 V) =
      weylSectionRight (minusZeroLinearEquiv ℂ V) a c := by
  rw [joint_right_normalized 0 4 [a, c] V (by change 2 ≤ 4; decide)]
  exact joint_selectedMinus V a c

/-- The ORIGINAL second derivative, with its exact falling factorial;
the two epsilon edges therefore introduce no hidden normalization. -/
theorem second_left_normalized (n : ℕ) (b d : SpinIndex) (P : BiPoly) :
    leftPartial b (leftPartial d P) =
      (((n + 2).descFactorial 2 : ℕ) : ℂ) • leftNormalized (n + 2) [b, d] P := by
  have hc : (((n + 2).descFactorial 2 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega : 2 ≤ n + 2)))
  apply MvPolynomial.ext
  intro e
  simp only [leftPartial_coeff, leftNormalized_coeff, coeff_smul,
    NormalizedLowerProduct.normalized, NormalizedLowerProduct.wordDerivative,
    List.length_cons, List.length_nil, Nat.zero_add, smul_smul]
  rw [mul_inv_cancel₀ hc, one_smul]
  exact MvPolynomial.pderiv_comm b d (P.coeff e)

theorem second_right_normalized (m : ℕ) (b d : SpinIndex) (P : BiPoly) :
    pderiv b (pderiv d P) =
      (((m + 2).descFactorial 2 : ℕ) : ℂ) • rightNormalized (m + 2) [b, d] P := by
  have hc : (((m + 2).descFactorial 2 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega : 2 ≤ m + 2)))
  simp only [rightNormalized, rightWordDerivative, List.length_cons, List.length_nil,
    Nat.zero_add, smul_smul]
  rw [mul_inv_cancel₀ hc, one_smul]
  exact MvPolynomial.pderiv_comm b d P


open FixedValenceDiagram FixedValenceAtomicMass TensorAverageAdjoint

/-- Original finite diagram coefficients for the upper and lower
projection of the positive Weyl source. The raw restoration is unchanged. -/
def leftUpper (n m : ℕ) : diagramSpan ![4, n + 1] ![0, m] (n + 3) m :=
  (-(((n + 1 : ℕ) : ℂ))) • leftOne n m

def leftLower (n m : ℕ) : diagramSpan ![4, n + 2] ![0, m] (n + 2) m :=
  (-((((n + 2).descFactorial 2 : ℕ) : ℂ) / (((n + 4 : ℕ) : ℂ)))) • leftTwo n m

def rightUpper (n m : ℕ) : diagramSpan ![0, n] ![4, m + 1] n (m + 3) :=
  (-(((m + 1 : ℕ) : ℂ))) • rightOne n m

def rightLower (n m : ℕ) : diagramSpan ![0, n] ![4, m + 2] n (m + 2) :=
  (-((((m + 2).descFactorial 2 : ℕ) : ℂ) / (((m + 4 : ℕ) : ℂ)))) • rightTwo n m


private theorem left_upper_formula (N : ℕ) (hN : N ≠ 0) (V : FreePlus ℂ 0) (P : BiPoly) :
    (-(N : ℂ)) • (∑ a : SpinIndex, ∑ b : SpinIndex, epsilonUpper a b •
      (leftNormalized 4 [a] (jointDiagonal 4 0 V) * leftNormalized N [b] P)) =
    -(∑ a : SpinIndex, ∑ b : SpinIndex, epsilonUpper a b •
      (C (weylCubic (plusZeroLinearEquiv ℂ V) a) * leftPartial b P)) := by
  simp_rw [curvature_left_one, leftPartial_normalized N hN]
  simp [Fin.sum_univ_two, complex_smul]
  ring

private theorem left_lower_formula (n : ℕ) (V : FreePlus ℂ 0) (P : BiPoly) :
    (-((((n + 2).descFactorial 2 : ℕ) : ℂ) / (((n + 4 : ℕ) : ℂ)))) •
      (∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex,
        (epsilonUpper a b * epsilonUpper c d) •
          (leftNormalized 4 [a, c] (jointDiagonal 4 0 V) * leftNormalized (n + 2) [b, d] P)) =
    -(((n + 4 : ℕ) : ℂ))⁻¹ •
      (∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex,
        (epsilonUpper a b * epsilonUpper c d) •
          (C (weylSection (plusZeroLinearEquiv ℂ V) a c) * leftPartial b (leftPartial d P))) := by
  simp_rw [curvature_left_two, second_left_normalized n]
  simp [Fin.sum_univ_two, complex_smul, div_eq_mul_inv]
  ring

private theorem right_upper_formula (M : ℕ) (hM : M ≠ 0) (V : FreeMinus ℂ 0) (P : BiPoly) :
    (-(M : ℂ)) • (∑ a : SpinIndex, ∑ b : SpinIndex, epsilonUpper a b •
      (rightNormalized 4 [a] (jointDiagonal 0 4 V) * rightNormalized M [b] P)) =
    -(∑ a : SpinIndex, ∑ b : SpinIndex, epsilonUpper a b •
      (weylCubicRight (minusZeroLinearEquiv ℂ V) a * pderiv b P)) := by
  simp_rw [curvature_right_one, rightPartial_normalized M hM]
  simp [Fin.sum_univ_two, complex_smul]
  ring

private theorem right_lower_formula (m : ℕ) (V : FreeMinus ℂ 0) (P : BiPoly) :
    (-((((m + 2).descFactorial 2 : ℕ) : ℂ) / (((m + 4 : ℕ) : ℂ)))) •
      (∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex,
        (epsilonUpper a b * epsilonUpper c d) •
          (rightNormalized 4 [a, c] (jointDiagonal 0 4 V) * rightNormalized (m + 2) [b, d] P)) =
    -(((m + 4 : ℕ) : ℂ))⁻¹ •
      (∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex,
        (epsilonUpper a b * epsilonUpper c d) •
          (weylSectionRight (minusZeroLinearEquiv ℂ V) a c * pderiv b (pderiv d P))) := by
  simp_rw [curvature_right_two, second_right_normalized m]
  simp [Fin.sum_univ_two, complex_smul, div_eq_mul_inv]
  ring

/-- The SAME coefficient's joint value is the original free-index
contraction, including its original minus sign and target-degree factor. -/
theorem leftUpper_source (n m : ℕ)
    (U : ∀ i : Fin 2, MixedInput ℂ (![4, n + 1] i) (![0, m] i)) :
    jointDiagonal (n + 3) m ((leftUpper n m).val U) =
      ∑ a : SpinIndex, C (X a) * plusResidual (plusZeroLinearEquiv ℂ (U 0))
        (jointDiagonal (n + 1) m (U 1)) a := by
  rw [contract_plusResidual]
  change jointDiagonal (n + 3) m (-(((n + 1 : ℕ) : ℂ)) • (leftOne n m).val U) = _
  rw [joint_smul, leftOne_joint]
  exact left_upper_formula (n + 1) (by omega) (U 0) (jointDiagonal (n + 1) m (U 1))

/-- Exact lower projection of the same original Weyl residual. Both
epsilon edges act on independent full inputs with the exact falling factorial. -/
theorem leftLower_source (n m : ℕ)
    (U : ∀ i : Fin 2, MixedInput ℂ (![4, n + 2] i) (![0, m] i)) :
    jointDiagonal (n + 2) m ((leftLower n m).val U) =
      stripLeft (n + 3) (plusResidual (plusZeroLinearEquiv ℂ (U 0))
        (jointDiagonal (n + 2) m (U 1))) := by
  rw [stripLeft_plusResidual]
  change jointDiagonal (n + 2) m
    ((-((((n + 2).descFactorial 2 : ℕ) : ℂ) / (((n + 4 : ℕ) : ℂ)))) •
      (leftTwo n m).val U) = _
  rw [joint_smul, leftTwo_joint]
  exact left_lower_formula n (U 0) (jointDiagonal (n + 2) m (U 1))

theorem rightUpper_source (n m : ℕ)
    (U : ∀ i : Fin 2, MixedInput ℂ (![0, n] i) (![4, m + 1] i)) :
    jointDiagonal n (m + 3) ((rightUpper n m).val U) =
      ∑ a : SpinIndex, X a * minusResidual (minusZeroLinearEquiv ℂ (U 0))
        (jointDiagonal n (m + 1) (U 1)) a := by
  rw [contract_minusResidual]
  change jointDiagonal n (m + 3) (-(((m + 1 : ℕ) : ℂ)) • (rightOne n m).val U) = _
  rw [joint_smul, rightOne_joint]
  exact right_upper_formula (m + 1) (by omega) (U 0) (jointDiagonal n (m + 1) (U 1))

theorem rightLower_source (n m : ℕ)
    (U : ∀ i : Fin 2, MixedInput ℂ (![0, n] i) (![4, m + 2] i)) :
    jointDiagonal n (m + 2) ((rightLower n m).val U) =
      stripRight (m + 3) (minusResidual (minusZeroLinearEquiv ℂ (U 0))
        (jointDiagonal n (m + 2) (U 1))) := by
  rw [stripRight_minusResidual]
  change jointDiagonal n (m + 2)
    ((-((((m + 2).descFactorial 2 : ℕ) : ℂ) / (((m + 4 : ℕ) : ℂ)))) •
      (rightTwo n m).val U) = _
  rw [joint_smul, rightTwo_joint]
  exact right_lower_formula m (U 0) (jointDiagonal n (m + 2) (U 1))

private theorem desc_two (n : ℕ) :
    (n + 2).descFactorial 2 = (n + 2) * (n + 1) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_one]
  have h : n + 2 - 1 = n + 1 := by omega
  rw [h, Nat.mul_comm]

theorem leftUpper_mass (n m : ℕ) : atomicMass (leftUpper n m) ≤ ((n + 1 : ℕ) : ℝ) := by
  unfold leftUpper
  rw [atomicMass_smul, norm_neg, Complex.norm_natCast]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (leftOne_mass n m)
    (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))

theorem rightUpper_mass (n m : ℕ) : atomicMass (rightUpper n m) ≤ ((m + 1 : ℕ) : ℝ) := by
  unfold rightUpper
  rw [atomicMass_smul, norm_neg, Complex.norm_natCast]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (rightOne_mass n m)
    (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))

private theorem lower_weight_le (n : ℕ) :
    (((n + 2).descFactorial 2 : ℕ) : ℝ) / ((n + 4 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 4 : ℕ) : ℝ))).mpr
  rw [desc_two, Nat.cast_mul]
  push_cast
  nlinarith

theorem leftLower_mass (n m : ℕ) : atomicMass (leftLower n m) ≤ ((n + 2 : ℕ) : ℝ) := by
  unfold leftLower
  rw [atomicMass_smul, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ ≤ (((n + 2).descFactorial 2 : ℕ) : ℝ) / ((n + 4 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (leftTwo_mass n m) (by positivity)
    _ ≤ ((n + 2 : ℕ) : ℝ) := by simpa only [mul_one] using lower_weight_le n

theorem rightLower_mass (n m : ℕ) : atomicMass (rightLower n m) ≤ ((m + 2 : ℕ) : ℝ) := by
  unfold rightLower
  rw [atomicMass_smul, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ ≤ (((m + 2).descFactorial 2 : ℕ) : ℝ) / ((m + 4 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (rightTwo_mass n m) (by positivity)
    _ ≤ ((m + 2 : ℕ) : ℝ) := by simpa only [mul_one] using lower_weight_le m

end ProjectiveTwistorEinsteinGerms.WeylBinarySource
end
