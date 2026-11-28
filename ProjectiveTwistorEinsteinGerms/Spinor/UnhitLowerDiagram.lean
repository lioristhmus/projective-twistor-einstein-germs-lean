module

public import ProjectiveTwistorEinsteinGerms.Spinor.FixedValenceShiftAtoms
public import ProjectiveTwistorEinsteinGerms.Spinor.BiOutputTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UnhitLowerDiagram

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionOutputDegree ActualContractionTensor
open BiTensorDiagonal BiTensorDifferentiation BiContractionSeparation BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceShiftAtoms ActualFirstOpening ActualPrimedReplacement
open ActualDiagramMultilinear
open scoped BigOperators

theorem lower_valid {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ) (v : Fin a)
    (k : ℕ) (hD : Admissible D p) (hv : incidentPorts D v = []) :
    Admissible D (Function.update p v k) := by
  intro i
  by_cases hi : i = v
  · subst i
    simp only [Function.update_self, hv, List.length_nil]
    exact Nat.zero_le _
  · rw [Function.update_of_ne hi]
    exact hD i

theorem lower_output {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ) (v : Fin a)
    (k : ℕ) (hp : p v = k + 1) (hD : Admissible D p) (hv : incidentPorts D v = []) :
    outputDegree D (Function.update p v k) + 1 = outputDegree D p := by
  have h₀ := outputDegree_balance D p hD
  have h₁ := outputDegree_balance D (Function.update p v k) (lower_valid D p v k hD hv)
  have h₂ := sum_updated_degree p v k hp
  omega

/-- Only the uncontracted chosen input/output rank decreases. Every
edge, owner, ordered port, normalization and opposite-spin graph is retained. -/
def lowerLeftAtom {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q (n + 1) m)
    (v : Fin a) (k : ℕ) (hp : p v = k + 1) (hv : incidentPorts A.left v = []) :
    Atom (Function.update p v k) q n m where
  leftEdges := A.leftEdges
  rightEdges := A.rightEdges
  left := A.left
  right := A.right
  left_valid := lower_valid A.left p v k A.left_valid hv
  right_valid := A.right_valid
  left_loopFree := A.left_loopFree
  right_loopFree := A.right_loopFree
  left_output := by
    rw [actual_output_rank]
    have h := A.left_output
    rw [actual_output_rank] at h
    have h' := lower_output A.left p v k hp A.left_valid hv
    omega
  right_output := A.right_output

def lowerRightAtom {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n (m + 1))
    (v : Fin a) (k : ℕ) (hq : q v = k + 1) (hv : incidentPorts A.right v = []) :
    Atom p (Function.update q v k) n m where
  leftEdges := A.leftEdges
  rightEdges := A.rightEdges
  left := A.left
  right := A.right
  left_valid := A.left_valid
  right_valid := lower_valid A.right q v k A.right_valid hv
  left_loopFree := A.left_loopFree
  right_loopFree := A.right_loopFree
  left_output := A.left_output
  right_output := by
    rw [actual_output_rank]
    have h := A.right_output
    rw [actual_output_rank] at h
    have h' := lower_output A.right q v k hq A.right_valid hv
    omega

private theorem left_nil (n : ℕ) (P : BiPoly) : leftNormalized n [] P = P := by
  apply MvPolynomial.ext
  intro d
  simp [leftNormalized_coeff, normalized, wordDerivative]

private theorem right_C_mul (m : ℕ) (z : List SpinIndex) (L : Poly) (P : BiPoly) :
    rightNormalized m z (C L * P) = C L * rightNormalized m z P := by
  have hw (w : List SpinIndex) (Q : BiPoly) :
      rightWordDerivative w (C L * Q) = C L * rightWordDerivative w Q := by
    induction w generalizing Q with
    | nil => rfl
    | cons a w ih =>
        simp only [rightWordDerivative, pderiv_mul, pderiv_C, zero_mul, zero_add]
        exact ih _
  unfold rightNormalized
  rw [hw, mul_smul_comm]

/-- Pull an arbitrary unprimed factor through a specified input which
has NO unprimed incident port. The opposite graph and arbitrary mixed
polynomials stay intact, without a separated-input assumption. -/
theorem value_C_mul_unhit {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (v : Fin a) (k : ℕ)
    (L : Poly) (G : BiPoly) (hv : incidentPorts D v = []) :
    jointValue D E p q (Function.update F v (C L * G)) =
      C L * jointValue D E (Function.update p v k) q (Function.update F v G) := by
  unfold jointValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_smul_comm]
  apply congrArg (fun H : BiPoly => (alternatingWeight s * alternatingWeight t) • H)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
  have hr : (∏ i ∈ Finset.univ.erase v,
      leftNormalized (p i) (incidentWord D i s)
        (rightNormalized (q i) (incidentWord E i t) (Function.update F v (C L * G) i))) =
      ∏ i ∈ Finset.univ.erase v,
        leftNormalized (Function.update p v k i) (incidentWord D i s)
          (rightNormalized (q i) (incidentWord E i t) (Function.update F v G i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hw : incidentWord D v s = [] := by simp [incidentWord, hv]
  rw [hr]
  simp only [Function.update_self, hw, left_nil, right_C_mul]
  ring

theorem lower_left_unhit {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (v : Fin a) (k : ℕ)
    (G : BiPoly) (c : SpinIndex) (hv : incidentPorts D v = []) :
    jointValue D E p q (Function.update F v (lowerLeft G c)) =
      lowerLeft (jointValue D E (Function.update p v k) q (Function.update F v G)) c := by
  have hl (H : BiPoly) : lowerLeft H c = C (if c = 0 then -(X 1) else X 0) * H := by
    by_cases hc : c = 0
    · simp only [lowerLeft, ite_eq_left hc, map_neg]
      ring
    · simp only [lowerLeft, ite_eq_right hc]
  simp_rw [hl]
  exact value_C_mul_unhit D E p q F v k _ G hv

theorem lower_right_unhit {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (v : Fin a) (k : ℕ)
    (G : BiPoly) (c : SpinIndex) (hv : incidentPorts E v = []) :
    jointValue D E p q (Function.update F v (lowerRight G c)) =
      lowerRight (jointValue D E p (Function.update q v k) (Function.update F v G)) c := by
  have h := lower_left_unhit E D q p (fun i => BiSpinSwap.flip (F i)) v k (BiSpinSwap.flip G) c hv
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_jointValue, flip_update, flip_lowerLeft, flip_involutive] using hf

theorem left_actual {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q (n + 1) m)
    (v : Fin a) (k : ℕ) (hp : p v = k + 1) (hv : incidentPorts A.left v = [])
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k (q v)) (c : SpinIndex) :
    jointDiagonal (n + 1) m (atomMap A (lowerReplacement p q U v k hp W c)) =
      lowerLeft (jointDiagonal n m (atomMap (lowerLeftAtom A v k hp hv)
        (replaceInputFamily p q U v k W))) c := by
  simp only [joint_atomMap]
  dsimp only [lowerLeftAtom]
  rw [joint_diagram_value A.left A.right p q A.left_valid A.right_valid,
    joint_diagram_value A.left A.right (Function.update p v k) q
      (lower_valid A.left p v k A.left_valid hv) A.right_valid]
  change jointValue A.left A.right p q
      (fun i => jointDiagonal (p i) (q i) (lowerReplacement p q U v k hp W c i)) =
    lowerLeft (jointValue A.left A.right (Function.update p v k) q
      (fun i => jointDiagonal (Function.update p v k i) (q i) (replaceInputFamily p q U v k W i))) c
  rw [joint_lowerReplacement, joint_replaceInputFamily]
  exact lower_left_unhit A.left A.right p q _ v k _ c hv

theorem right_actual {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n (m + 1))
    (v : Fin a) (k : ℕ) (hq : q v = k + 1) (hv : incidentPorts A.right v = [])
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v) k) (c : SpinIndex) :
    jointDiagonal n (m + 1) (atomMap A (lowerReplacementRight p q U v k hq W c)) =
      lowerRight (jointDiagonal n m (atomMap (lowerRightAtom A v k hq hv)
        (replaceInputFamilyRight p q U v k W))) c := by
  simp only [joint_atomMap]
  dsimp only [lowerRightAtom]
  rw [joint_diagram_value A.left A.right p q A.left_valid A.right_valid,
    joint_diagram_value A.left A.right p (Function.update q v k)
      A.left_valid (lower_valid A.right q v k A.right_valid hv)]
  change jointValue A.left A.right p q
      (fun i => jointDiagonal (p i) (q i) (lowerReplacementRight p q U v k hq W c i)) =
    lowerRight (jointValue A.left A.right p (Function.update q v k)
      (fun i => jointDiagonal (p i) (Function.update q v k i) (replaceInputFamilyRight p q U v k W i))) c
  rw [joint_lowerReplacementRight, joint_replaceInputFamilyRight]
  exact lower_right_unhit A.left A.right p q _ v k _ c hv

end ProjectiveTwistorEinsteinGerms.UnhitLowerDiagram
end
