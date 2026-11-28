module

public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicMassTransfer
public import ProjectiveTwistorEinsteinGerms.Spinor.WeylAlternatingDiagram
public import ProjectiveTwistorEinsteinGerms.Spinor.WeylFreeIndexSource

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.WeylBinaryAtoms

open FixedTangent Spinor MvPolynomial NormalizedContractionDiagram
open FixedValenceDiagram FixedValenceAtomicMass ActualContractionTensor
open ActualDiagramMultilinear FiniteTensorProduct BinaryAlternatingDiagram
open BiTensorDiagonal BiTensorDifferentiation
open scoped BigOperators

/-- Two ordered epsilon edges, both from the independent first input
to the independent second input. Each original edge orientation is kept. -/
def doubleForward : Diagram 2 2 where
  owner t := t.2
  portOrder := [(0, 0), (0, 1), (1, 0), (1, 1)]
  portOrder_nodup := by decide
  portOrder_complete t := by
    rcases t with ⟨e, k⟩
    fin_cases e <;> fin_cases k <;> simp

theorem double_ports_zero : incidentPorts doubleForward 0 = [(0, 0), (1, 0)] := by decide
theorem double_ports_one : incidentPorts doubleForward 1 = [(0, 1), (1, 1)] := by decide

theorem double_admissible (p : Fin 2 → ℕ) (hp : 2 ≤ p 0) (hq : 2 ≤ p 1) :
    Admissible doubleForward p := by
  intro v
  fin_cases v
  · change 2 ≤ p 0
    exact hp
  · change 2 ≤ p 1
    exact hq

theorem double_loopFree : LoopFree doubleForward := by
  intro e
  change (0 : Fin 2) ≠ 1
  decide

theorem empty_loopFree : LoopFree BinaryAlternatingDiagram.empty := by
  intro e
  exact Fin.elim0 e

private def assign2 (a b c d : SpinIndex) : Assignment 2 := fun t =>
  ![![a, b], ![c, d]] t.1 t.2

private def assignmentEquiv2 : Assignment 2 ≃ (SpinIndex × SpinIndex) × (SpinIndex × SpinIndex) where
  toFun s := ((s (0, 0), s (0, 1)), (s (1, 0), s (1, 1)))
  invFun s := assign2 s.1.1 s.1.2 s.2.1 s.2.2
  left_inv s := by
    funext t
    rcases t with ⟨e, k⟩
    fin_cases e <;> fin_cases k <;> rfl
  right_inv s := by rcases s with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

private theorem sumAssignment2 {A : Type*} [AddCommMonoid A] (F : Assignment 2 → A) :
    (∑ s : Assignment 2, F s) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex, F (assign2 a b c d) := by
  calc
    _ = ∑ t : (SpinIndex × SpinIndex) × (SpinIndex × SpinIndex),
        F (assignmentEquiv2.symm t) := (assignmentEquiv2.symm.sum_comp F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rfl

private theorem double_word_zero (a b c d : SpinIndex) :
    incidentWord doubleForward 0 (assign2 a b c d) = [a, c] := rfl

private theorem double_word_one (a b c d : SpinIndex) :
    incidentWord doubleForward 1 (assign2 a b c d) = [b, d] := rfl

private theorem double_weight (a b c d : SpinIndex) :
    alternatingWeight (assign2 a b c d) = epsilonUpper a b * epsilonUpper c d := by
  simp [alternatingWeight, assign2, Fin.prod_univ_two]

private theorem joint_double_left (p q : Fin 2 → ℕ) (hp : 2 ≤ p 0) (hq : 2 ≤ p 1)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal _ _ (diagram doubleForward empty p q U) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex,
        (epsilonUpper a b * epsilonUpper c d) •
          (leftNormalized (p 0) [a, c] (jointDiagonal (p 0) (q 0) (U 0)) *
            leftNormalized (p 1) [b, d] (jointDiagonal (p 1) (q 1) (U 1))) := by
  rw [joint_diagram doubleForward empty p q U (double_admissible p hp hq) (empty_admissible q)]
  unfold polynomialDiagram
  rw [sumAssignment2]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [sum_noAssignment]
  simp only [double_weight, alternating_noAssignment, mul_one, empty_word, right_empty]
  change (epsilonUpper a b * epsilonUpper c d) •
    (leftNormalized (p 0) [a, c] (jointDiagonal (p 0) (q 0) (U 0)) *
      (leftNormalized (p 1) [b, d] (jointDiagonal (p 1) (q 1) (U 1)) * 1)) = _
  rw [mul_one]

private theorem joint_double_right (p q : Fin 2 → ℕ) (hp : 2 ≤ q 0) (hq : 2 ≤ q 1)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal _ _ (diagram empty doubleForward p q U) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex,
        (epsilonUpper a b * epsilonUpper c d) •
          (rightNormalized (q 0) [a, c] (jointDiagonal (p 0) (q 0) (U 0)) *
            rightNormalized (q 1) [b, d] (jointDiagonal (p 1) (q 1) (U 1))) := by
  rw [joint_diagram empty doubleForward p q U (empty_admissible p) (double_admissible q hp hq)]
  unfold polynomialDiagram
  rw [sum_noAssignment, sumAssignment2]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  simp only [alternating_noAssignment, double_weight, one_mul, empty_word, left_empty]
  change (epsilonUpper a b * epsilonUpper c d) •
    (rightNormalized (q 0) [a, c] (jointDiagonal (p 0) (q 0) (U 0)) *
      (rightNormalized (q 1) [b, d] (jointDiagonal (p 1) (q 1) (U 1)) * 1)) = _
  rw [mul_one]

/-- Full Weyl input (4,0), full target (n+1,m), and ONE original edge. -/
def leftOneAtom (n m : ℕ) : Atom ![4, n + 1] ![0, m] (n + 3) m where
  leftEdges := 1
  rightEdges := 0
  left := forward
  right := empty
  left_valid := forward_admissible _ (by change 1 ≤ 4; decide) (by change 1 ≤ n + 1; omega)
  right_valid := empty_admissible _
  left_loopFree := forward_loopFree
  right_loopFree := empty_loopFree
  left_output := by
    simp [rankSum, ActualContractionTensor.residual, forward_ports_zero, forward_ports_one, List.finRange_succ, Nat.add_comm]
  right_output := by
    simp [rankSum, ActualContractionTensor.residual, empty_ports, List.finRange_succ]

def leftTwoAtom (n m : ℕ) : Atom ![4, n + 2] ![0, m] (n + 2) m where
  leftEdges := 2
  rightEdges := 0
  left := doubleForward
  right := empty
  left_valid := double_admissible _ (by change 2 ≤ 4; decide) (by change 2 ≤ n + 2; omega)
  right_valid := empty_admissible _
  left_loopFree := double_loopFree
  right_loopFree := empty_loopFree
  left_output := by
    simp [rankSum, ActualContractionTensor.residual, double_ports_zero, double_ports_one, List.finRange_succ, Nat.add_comm]
  right_output := by
    simp [rankSum, ActualContractionTensor.residual, empty_ports, List.finRange_succ]

def rightOneAtom (n m : ℕ) : Atom ![0, n] ![4, m + 1] n (m + 3) where
  leftEdges := 0
  rightEdges := 1
  left := empty
  right := forward
  left_valid := empty_admissible _
  right_valid := forward_admissible _ (by change 1 ≤ 4; decide) (by change 1 ≤ m + 1; omega)
  left_loopFree := empty_loopFree
  right_loopFree := forward_loopFree
  left_output := by
    simp [rankSum, ActualContractionTensor.residual, empty_ports, List.finRange_succ]
  right_output := by
    simp [rankSum, ActualContractionTensor.residual, forward_ports_zero, forward_ports_one, List.finRange_succ, Nat.add_comm]

def rightTwoAtom (n m : ℕ) : Atom ![0, n] ![4, m + 2] n (m + 2) where
  leftEdges := 0
  rightEdges := 2
  left := empty
  right := doubleForward
  left_valid := empty_admissible _
  right_valid := double_admissible _ (by change 2 ≤ 4; decide) (by change 2 ≤ m + 2; omega)
  left_loopFree := empty_loopFree
  right_loopFree := double_loopFree
  left_output := by
    simp [rankSum, ActualContractionTensor.residual, empty_ports, List.finRange_succ]
  right_output := by
    simp [rankSum, ActualContractionTensor.residual, double_ports_zero, double_ports_one, List.finRange_succ, Nat.add_comm]

def leftOne (n m : ℕ) : diagramSpan ![4, n + 1] ![0, m] (n + 3) m :=
  AtomicMassTransfer.atomElement atomMap (leftOneAtom n m)

def leftTwo (n m : ℕ) : diagramSpan ![4, n + 2] ![0, m] (n + 2) m :=
  AtomicMassTransfer.atomElement atomMap (leftTwoAtom n m)

def rightOne (n m : ℕ) : diagramSpan ![0, n] ![4, m + 1] n (m + 3) :=
  AtomicMassTransfer.atomElement atomMap (rightOneAtom n m)

def rightTwo (n m : ℕ) : diagramSpan ![0, n] ![4, m + 2] n (m + 2) :=
  AtomicMassTransfer.atomElement atomMap (rightTwoAtom n m)

private theorem atom_mass_le_one {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) :
    atomicMass (AtomicMassTransfer.atomElement atomMap A) ≤ 1 := by
  have h := atomicMass_le_representation (AtomicMassTransfer.atomElement atomMap A)
    (Finsupp.single A 1) (by
      change synthesis p q n m (Finsupp.single A 1) = atomMap A
      rw [synthesis_single, one_smul])
  simpa only [AtomicMassTransfer.coefficientMass_single, norm_one] using h

theorem leftOne_mass (n m : ℕ) : atomicMass (leftOne n m) ≤ 1 := atom_mass_le_one _
theorem leftTwo_mass (n m : ℕ) : atomicMass (leftTwo n m) ≤ 1 := atom_mass_le_one _
theorem rightOne_mass (n m : ℕ) : atomicMass (rightOne n m) ≤ 1 := atom_mass_le_one _
theorem rightTwo_mass (n m : ℕ) : atomicMass (rightTwo n m) ≤ 1 := atom_mass_le_one _

theorem leftOne_joint (n m : ℕ) (U : ∀ i : Fin 2, MixedInput ℂ (![4, n + 1] i) (![0, m] i)) :
    jointDiagonal (n + 3) m ((leftOne n m).val U) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, epsilonUpper a b •
        (leftNormalized 4 [a] (jointDiagonal 4 0 (U 0)) *
          leftNormalized (n + 1) [b] (jointDiagonal (n + 1) m (U 1))) := by
  change jointDiagonal (n + 3) m (atomMap (leftOneAtom n m) U) = _
  rw [atomMap_apply, joint_castTensor]
  exact joint_forward _ _ (by change 1 ≤ 4; decide) (by change 1 ≤ n + 1; omega) U

theorem leftTwo_joint (n m : ℕ) (U : ∀ i : Fin 2, MixedInput ℂ (![4, n + 2] i) (![0, m] i)) :
    jointDiagonal (n + 2) m ((leftTwo n m).val U) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex,
        (epsilonUpper a b * epsilonUpper c d) •
          (leftNormalized 4 [a, c] (jointDiagonal 4 0 (U 0)) *
            leftNormalized (n + 2) [b, d] (jointDiagonal (n + 2) m (U 1))) := by
  change jointDiagonal (n + 2) m (atomMap (leftTwoAtom n m) U) = _
  rw [atomMap_apply, joint_castTensor]
  exact joint_double_left _ _ (by change 2 ≤ 4; decide) (by change 2 ≤ n + 2; omega) U

theorem rightOne_joint (n m : ℕ) (U : ∀ i : Fin 2, MixedInput ℂ (![0, n] i) (![4, m + 1] i)) :
    jointDiagonal n (m + 3) ((rightOne n m).val U) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, epsilonUpper a b •
        (rightNormalized 4 [a] (jointDiagonal 0 4 (U 0)) *
          rightNormalized (m + 1) [b] (jointDiagonal n (m + 1) (U 1))) := by
  change jointDiagonal n (m + 3) (atomMap (rightOneAtom n m) U) = _
  rw [atomMap_apply, joint_castTensor]
  exact joint_forward_right _ _ (by change 1 ≤ 4; decide) (by change 1 ≤ m + 1; omega) U

theorem rightTwo_joint (n m : ℕ) (U : ∀ i : Fin 2, MixedInput ℂ (![0, n] i) (![4, m + 2] i)) :
    jointDiagonal n (m + 2) ((rightTwo n m).val U) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, ∑ c : SpinIndex, ∑ d : SpinIndex,
        (epsilonUpper a b * epsilonUpper c d) •
          (rightNormalized 4 [a, c] (jointDiagonal 0 4 (U 0)) *
            rightNormalized (m + 2) [b, d] (jointDiagonal n (m + 2) (U 1))) := by
  change jointDiagonal n (m + 2) (atomMap (rightTwoAtom n m) U) = _
  rw [atomMap_apply, joint_castTensor]
  exact joint_double_right _ _ (by change 2 ≤ 4; decide) (by change 2 ≤ m + 2; omega) U

end ProjectiveTwistorEinsteinGerms.WeylBinaryAtoms
end
