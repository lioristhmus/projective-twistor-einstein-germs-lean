module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualDiagramMultilinear

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BinaryAlternatingDiagram

open FixedTangent Spinor NormalizedContractionDiagram ActualContractionTensor
open BiTensorDiagonal BiTensorDifferentiation ActualDiagramMultilinear FullTensorHermitianNorm
open scoped BigOperators

def empty : Diagram 2 0 where
  owner t := Fin.elim0 t.1
  portOrder := []
  portOrder_nodup := List.nodup_nil
  portOrder_complete t := Fin.elim0 t.1

/-- One oriented edge joins the first ordered input to the second. -/
def forward : Diagram 2 1 where
  owner t := t.2
  portOrder := [(0, 0), (0, 1)]
  portOrder_nodup := by decide
  portOrder_complete t := by
    rcases t with ⟨e, k⟩
    fin_cases e
    fin_cases k <;> simp

theorem empty_ports (v : Fin 2) : incidentPorts empty v = [] := rfl
theorem forward_ports_zero : incidentPorts forward 0 = [(0, 0)] := by decide
theorem forward_ports_one : incidentPorts forward 1 = [(0, 1)] := by decide

theorem empty_admissible (q : Fin 2 → ℕ) : Admissible empty q := by
  intro v
  simp only [empty_ports, List.length_nil]
  exact Nat.zero_le _

theorem forward_admissible (p : Fin 2 → ℕ) (hp : 1 ≤ p 0) (hq : 1 ≤ p 1) :
    Admissible forward p := by
  intro v
  fin_cases v
  · change 1 ≤ p 0
    exact hp
  · change 1 ≤ p 1
    exact hq

theorem forward_loopFree : LoopFree forward := by
  intro e
  change (0 : Fin 2) ≠ 1
  decide

def assign (c d : SpinIndex) : Assignment 1 := fun t => ![c, d] t.2

def assignmentEquiv : Assignment 1 ≃ SpinIndex × SpinIndex where
  toFun s := (s (0, 0), s (0, 1))
  invFun s := assign s.1 s.2
  left_inv s := by
    funext t
    rcases t with ⟨e, k⟩
    fin_cases e
    fin_cases k <;> rfl
  right_inv s := by rcases s with ⟨c, d⟩; rfl

theorem sum_assignment {A : Type*} [AddCommMonoid A] (F : Assignment 1 → A) :
    (∑ s : Assignment 1, F s) = ∑ c : SpinIndex, ∑ d : SpinIndex, F (assign c d) := by
  calc
    _ = ∑ p : SpinIndex × SpinIndex, F (assignmentEquiv.symm p) :=
      (assignmentEquiv.symm.sum_comp F).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

def noAssignment : Assignment 0 := fun t => Fin.elim0 t.1

def noAssignmentEquiv : Assignment 0 ≃ Unit where
  toFun _ := ()
  invFun _ := noAssignment
  left_inv s := by funext t; exact Fin.elim0 t.1
  right_inv u := by cases u; rfl

theorem sum_noAssignment {A : Type*} [AddCommMonoid A] (F : Assignment 0 → A) :
    (∑ s : Assignment 0, F s) = F noAssignment := by
  calc
    _ = ∑ u : Unit, F (noAssignmentEquiv.symm u) := (noAssignmentEquiv.symm.sum_comp F).symm
    _ = _ := by simp [noAssignmentEquiv]

theorem empty_word (v : Fin 2) (s : Assignment 0) : incidentWord empty v s = [] := rfl
theorem forward_word_zero (c d : SpinIndex) : incidentWord forward 0 (assign c d) = [c] := rfl
theorem forward_word_one (c d : SpinIndex) : incidentWord forward 1 (assign c d) = [d] := rfl

theorem alternating_assign (c d : SpinIndex) :
    alternatingWeight (assign c d) = epsilonUpper c d := by
  simp [alternatingWeight, assign]

theorem alternating_noAssignment : alternatingWeight noAssignment = 1 := by
  simp [alternatingWeight]

theorem right_empty (m : ℕ) (P : BiPoly) : rightNormalized m [] P = P := by
  simp [rightNormalized, rightWordDerivative]

theorem left_empty (n : ℕ) (P : BiPoly) : leftNormalized n [] P = P := by
  apply MvPolynomial.ext
  intro e
  rw [leftNormalized_coeff]
  simp [NormalizedLowerProduct.normalized, NormalizedLowerProduct.wordDerivative]

/-- Reversing the oriented epsilon is a coefficient -1, not a new norm loss. -/
theorem alternating_sum_reverse {A : Type*} [AddCommGroup A] [Module ℂ A]
    (F : SpinIndex → SpinIndex → A) :
    (∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper d c • F c d) =
      -(∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d • F c d) := by
  simp [Fin.sum_univ_two, epsilonUpper, epsilonLower]

/-- The exact normalized epsilon contraction of two arbitrary ORIGINAL mixed
inputs is the actual finite diagram, with the first-to-second orientation. -/
theorem joint_forward (p q : Fin 2 → ℕ) (hp : 1 ≤ p 0) (hq : 1 ≤ p 1)
    (U : ∀ v, MixedInput ℂ (p v) (q v)) :
    jointDiagonal _ _ (diagram forward empty p q U) =
      ∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d •
        (leftNormalized (p 0) [c] (jointDiagonal (p 0) (q 0) (U 0)) *
          leftNormalized (p 1) [d] (jointDiagonal (p 1) (q 1) (U 1))) := by
  rw [joint_diagram forward empty p q U (forward_admissible p hp hq) (empty_admissible q)]
  unfold polynomialDiagram
  rw [sum_assignment]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [sum_noAssignment]
  simp only [alternating_assign, alternating_noAssignment, mul_one,
    empty_word, right_empty]
  change epsilonUpper c d •
    (leftNormalized (p 0) [c] (jointDiagonal (p 0) (q 0) (U 0)) *
      (leftNormalized (p 1) [d] (jointDiagonal (p 1) (q 1) (U 1)) * 1)) = _
  rw [mul_one]

theorem joint_forward_right (p q : Fin 2 → ℕ) (hp : 1 ≤ q 0) (hq : 1 ≤ q 1)
    (U : ∀ v, MixedInput ℂ (p v) (q v)) :
    jointDiagonal _ _ (diagram empty forward p q U) =
      ∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d •
        (rightNormalized (q 0) [c] (jointDiagonal (p 0) (q 0) (U 0)) *
          rightNormalized (q 1) [d] (jointDiagonal (p 1) (q 1) (U 1))) := by
  rw [joint_diagram empty forward p q U (empty_admissible p) (forward_admissible q hp hq)]
  unfold polynomialDiagram
  rw [sum_noAssignment, sum_assignment]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  simp only [alternating_noAssignment, alternating_assign, one_mul, empty_word, left_empty]
  change epsilonUpper c d •
    (rightNormalized (q 0) [c] (jointDiagonal (p 0) (q 0) (U 0)) *
      (rightNormalized (q 1) [d] (jointDiagonal (p 1) (q 1) (U 1)) * 1)) = _
  rw [mul_one]

/-- The same full ordered-component norm and its one-edge bound are retained. -/
theorem forward_norm (p q : Fin 2 → ℕ) (hp : 1 ≤ p 0) (hq : 1 ≤ p 1)
    (U : ∀ v, MixedInput ℂ (p v) (q v)) :
    fullNorm _ _ (diagram forward empty p q U) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2) * ∏ v : Fin 2, fullNorm (p v) (q v) (U v) := by
  simpa only [Nat.add_zero, Nat.cast_one] using
    DiagramContractionNorm.diagram_norm_le forward empty p q U
      (forward_admissible p hp hq) (empty_admissible q)

theorem forward_right_norm (p q : Fin 2 → ℕ) (hp : 1 ≤ q 0) (hq : 1 ≤ q 1)
    (U : ∀ v, MixedInput ℂ (p v) (q v)) :
    fullNorm _ _ (diagram empty forward p q U) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2) * ∏ v : Fin 2, fullNorm (p v) (q v) (U v) := by
  simpa only [Nat.zero_add, Nat.cast_one] using
    DiagramContractionNorm.diagram_norm_le empty forward p q U
      (empty_admissible p) (forward_admissible q hp hq)

end ProjectiveTwistorEinsteinGerms.BinaryAlternatingDiagram
end
