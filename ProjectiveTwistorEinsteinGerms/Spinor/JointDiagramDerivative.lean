module

public import ProjectiveTwistorEinsteinGerms.Spinor.DiagramDerivativeWeights
public import ProjectiveTwistorEinsteinGerms.Spinor.BiSpinSwap

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.JointDiagramDerivative

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal BiTensorDifferentiation
open NormalizedContractionDiagram ContractionOutputDegree BiContractionSeparation
open BiTensorSeparation BiSpinSwap DiagramDerivativeWeights ActualContractionTensor
open scoped BigOperators

/-- Prescribed additional words precede the SAME original incident words. -/
def oneValue {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (F : Fin n → Poly)
    (w : Fin n → List SpinIndex) : Poly :=
  ∑ s : Assignment e, alternatingWeight s •
    ∏ i : Fin n, normalized (p i) (w i ++ incidentWord D i s) (F i)

def headAt {n : ℕ} (j : Fin n) (a : SpinIndex) (i : Fin n) : List SpinIndex :=
  if i = j then [a] else []

theorem oneValue_nil {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (F : Fin n → Poly) :
    oneValue D p F (fun _ => []) = value D p F := by
  simp only [oneValue, List.nil_append, value_as_smul]

theorem oneValue_head {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (j : Fin n) (a : SpinIndex) :
    oneValue D p F (headAt j a) =
      focusedValue D j p F (fun w => normalized (p j) (a :: w) (F j)) := by
  unfold oneValue focusedValue
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hrest : (∏ i ∈ Finset.univ.erase j,
      normalized (p i) (headAt j a i ++ incidentWord D i s) (F i)) =
      remainingProduct D j p F s := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [headAt, ite_eq_right (Finset.ne_of_mem_erase hi), List.nil_append]
  rw [hrest]
  simp only [headAt, ite_true, List.singleton_append]
  change alternatingWeight s • (remainingProduct D j p F s *
      normalized (p j) (a :: incidentWord D j s) (F j)) =
    (C (alternatingWeight s) * remainingProduct D j p F s) *
      normalized (p j) (a :: incidentWord D j s) (F j)
  rw [← C_mul', mul_assoc]

/-- Literal joint polynomial with additional normalized input-slot words,
retaining both original graphs, epsilon coefficients and occurrence order. -/
def jointSelected {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (F : Fin n → BiPoly)
    (w z : Fin n → List SpinIndex) : BiPoly :=
  ∑ s : Assignment e, ∑ t : Assignment f,
    (alternatingWeight s * alternatingWeight t) •
      ∏ i : Fin n, selectedLinear (p i) (q i)
        (w i ++ incidentWord D i s) (z i ++ incidentWord E i t) (F i)

theorem jointSelected_nil {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (F : Fin n → BiPoly) :
    jointSelected D E p q F (fun _ => []) (fun _ => []) = jointValue D E p q F := by
  simp only [jointSelected, List.nil_append, selectedLinear_apply, jointValue]

theorem jointSelected_separate {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (A B : Fin n → Poly) (w z : Fin n → List SpinIndex) :
    jointSelected D E p q (fun i => separate (A i) (B i)) w z =
      separate (oneValue D p A w) (oneValue E q B z) := by
  simp only [jointSelected, selectedLinear_apply, bothNormalized_separate, oneValue,
    separate_sum_left, separate_sum_right, separate_smul, separate_prod]
  rw [Finset.sum_comm]

theorem jointSelected_sum_inputs {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
    (F : ∀ i, κ i → BiPoly) (w z : Fin n → List SpinIndex) :
    jointSelected D E p q (fun i => ∑ k, F i k) w z =
      ∑ r : ∀ i, κ i, jointSelected D E p q (fun i => F i (r i)) w z := by
  unfold jointSelected
  simp only [map_sum]
  simp_rw [Fintype.prod_sum, Finset.smul_sum]
  calc
    _ = ∑ s : Assignment e, ∑ r : ∀ i, κ i, ∑ t : Assignment f,
        (alternatingWeight s * alternatingWeight t) •
          ∏ i : Fin n, selectedLinear (p i) (q i)
            (w i ++ incidentWord D i s) (z i ++ incidentWord E i t) (F i (r i)) := by
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem jointSelected_expansion {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
    (A B : ∀ i, κ i → Poly) (w z : Fin n → List SpinIndex) :
    jointSelected D E p q (fun i => ∑ k, separate (A i k) (B i k)) w z =
      ∑ r : ∀ i, κ i, separate (oneValue D p (fun i => A i (r i)) w)
        (oneValue E q (fun i => B i (r i)) z) := by
  rw [jointSelected_sum_inputs]
  apply Finset.sum_congr rfl
  intro r _
  exact jointSelected_separate D E p q _ _ w z

theorem separate_smul_first (c : ℂ) (F G : Poly) :
    separate (c • F) G = c • separate F G := by
  simpa only [one_smul, mul_one] using separate_smul c 1 F G

theorem normalized_left_expanded {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
    (A B : ∀ i, κ i → Poly) (hD : Admissible D p)
    (hA : ∀ i k, (A i k).IsHomogeneous (p i)) (a : SpinIndex) :
    leftNormalized (outputDegree D p) [a]
        (jointValue D E p q (fun i => ∑ k, separate (A i k) (B i k))) =
      ∑ j : Fin n, (weight D p j : ℂ) • jointSelected D E p q
        (fun i => ∑ k, separate (A i k) (B i k)) (headAt j a) (fun _ => []) := by
  have hEach (r : ∀ i, κ i) :
      leftNormalized (outputDegree D p) [a]
        (separate (value D p (fun i => A i (r i))) (value E q (fun i => B i (r i)))) =
      ∑ j : Fin n, (weight D p j : ℂ) •
        separate (oneValue D p (fun i => A i (r i)) (headAt j a))
          (value E q (fun i => B i (r i))) := by
    rw [leftNormalized_separate,
      normalized_value D p (fun i => A i (r i)) hD (fun i => hA i (r i)) a,
      separate_sum_left]
    apply Finset.sum_congr rfl
    intro j _
    rw [oneValue_head, separate_smul_first]
  rw [jointValue_expansion, map_sum]
  simp_rw [hEach]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [jointSelected_expansion, Finset.smul_sum]
  simp only [oneValue_nil]

/-- Exact normalized output-slot operation on ALL original mixed inputs.
The component expansion is proved, not imposed as a purity hypothesis. -/
theorem normalized_left_actual {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (hD : Admissible D p) (a : SpinIndex) :
    leftNormalized (outputDegree D p) [a]
        (jointValue D E p q (fun i => jointDiagonal (p i) (q i) (U i))) =
      ∑ j : Fin n, (weight D p j : ℂ) • jointSelected D E p q
        (fun i => jointDiagonal (p i) (q i) (U i)) (headAt j a) (fun _ => []) := by
  let A := fun (i : Fin n) (t : Fin (q i) → SpinIndex) =>
    diagonal (p i) (leftComponents (p i) (q i) (U i) t)
  let B := fun (i : Fin n) (t : Fin (q i) → SpinIndex) =>
    (monomial (slotExponent (q i) t) 1 : Poly)
  have hF : (fun i => jointDiagonal (p i) (q i) (U i)) =
      (fun i => ∑ t : Fin (q i) → SpinIndex, separate (A i t) (B i t)) := by
    funext i
    exact joint_separate_expansion (p i) (q i) (U i)
  rw [hF]
  exact normalized_left_expanded D E p q A B hD
    (fun i t => diagonal_homogeneous (p i) (leftComponents (p i) (q i) (U i) t)) a

theorem flip_jointSelected {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (F : Fin n → BiPoly) (w z : Fin n → List SpinIndex) :
    flip (jointSelected D E p q F w z) =
      jointSelected E D q p (fun i => flip (F i)) z w := by
  simp only [jointSelected, selectedLinear_apply, map_sum, map_smul, map_prod,
    flip_leftNormalized, flip_rightNormalized]
  simp_rw [← normalized_commute]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm (alternatingWeight s) (alternatingWeight t)]

theorem normalized_right_actual {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (hE : Admissible E q) (a : SpinIndex) :
    rightNormalized (outputDegree E q) [a]
        (jointValue D E p q (fun i => jointDiagonal (p i) (q i) (U i))) =
      ∑ j : Fin n, (weight E q j : ℂ) • jointSelected D E p q
        (fun i => jointDiagonal (p i) (q i) (U i)) (fun _ => []) (headAt j a) := by
  have h := normalized_left_actual E D q p
    (fun i => TensorRightLowerNorm.swap (p i) (q i) (U i)) hE a
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_leftNormalized, flip_jointValue, flip_jointSelected,
    flip_involutive, map_sum, map_smul] using hf

theorem normalized_left_available_actual {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (hD : Admissible D p) (a : SpinIndex) :
    leftNormalized (outputDegree D p) [a]
        (jointValue D E p q (fun i => jointDiagonal (p i) (q i) (U i))) =
      ∑ j ∈ available D p, (weight D p j : ℂ) • jointSelected D E p q
        (fun i => jointDiagonal (p i) (q i) (U i)) (headAt j a) (fun _ => []) := by
  rw [normalized_left_actual D E p q U hD a]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [weight_eq_zero_of_unavailable D p j hj, Complex.ofReal_zero, zero_smul]

theorem normalized_right_available_actual {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (hE : Admissible E q) (a : SpinIndex) :
    rightNormalized (outputDegree E q) [a]
        (jointValue D E p q (fun i => jointDiagonal (p i) (q i) (U i))) =
      ∑ j ∈ available E q, (weight E q j : ℂ) • jointSelected D E p q
        (fun i => jointDiagonal (p i) (q i) (U i)) (fun _ => []) (headAt j a) := by
  rw [normalized_right_actual D E p q U hE a]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [weight_eq_zero_of_unavailable E q j hj, Complex.ofReal_zero, zero_smul]

end ProjectiveTwistorEinsteinGerms.JointDiagramDerivative
end
