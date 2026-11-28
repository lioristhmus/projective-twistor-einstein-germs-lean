module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualCoefficientSubstitution

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DiagramOrderCanonical

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionOpeningFactors ActualContractionTensor
open BiTensorDiagonal BiTensorDifferentiation BiTensorSeparation BiContractionSeparation
open SpecifiedCrossEdgeInsertion ContractionEdgeAddition FixedValenceDiagram OrderedProductSelection
open scoped BigOperators

theorem leftNormalized_perm (n : ℕ) {w z : List SpinIndex} (h : w.Perm z) (P : BiPoly) :
    leftNormalized n w P = leftNormalized n z P := by
  apply MvPolynomial.ext
  intro d
  simp only [leftNormalized_coeff]
  exact normalized_perm n h (P.coeff d)

theorem rightNormalized_perm (n : ℕ) {w z : List SpinIndex} (h : w.Perm z) (P : BiPoly) :
    rightNormalized n w P = rightNormalized n z P := by
  apply coefficientSlice_ext
  intro d
  rw [coefficientSlice_rightNormalized, coefficientSlice_rightNormalized]
  exact normalized_perm n h (coefficientSlice d P)

theorem portOrder_perm {n e : ℕ} (D E : Diagram n e) : D.portOrder.Perm E.portOrder := by
  apply (List.perm_ext_iff_of_nodup D.portOrder_nodup E.portOrder_nodup).mpr
  intro t
  exact ⟨fun _ => E.portOrder_complete t, fun _ => D.portOrder_complete t⟩

theorem incidentPorts_perm {n e : ℕ} (D E : Diagram n e) (h : D.owner = E.owner) (v : Fin n) :
    (incidentPorts D v).Perm (incidentPorts E v) := by
  unfold incidentPorts
  rw [h]
  exact (portOrder_perm D E).filter _

theorem incidentWord_perm {n e : ℕ} (D E : Diagram n e) (h : D.owner = E.owner)
    (v : Fin n) (s : Assignment e) : (incidentWord D v s).Perm (incidentWord E v s) :=
  (incidentPorts_perm D E h v).map s

/-- Original owners and epsilon orientation are retained; only the
proved-irrelevant order of slots WITHIN each symmetric input is changed. -/
theorem jointValue_owner_eq {n e f : ℕ} (D D' : Diagram n e) (E E' : Diagram n f)
    (hD : D.owner = D'.owner) (hE : E.owner = E'.owner)
    (p q : Fin n → ℕ) (F : Fin n → BiPoly) :
    jointValue D E p q F = jointValue D' E' p q F := by
  unfold jointValue
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (fun P : BiPoly => (alternatingWeight s * alternatingWeight t) • P)
  apply Finset.prod_congr rfl
  intro v _
  rw [rightNormalized_perm (q v) (incidentWord_perm E E' hE v t),
    leftNormalized_perm (p v) (incidentWord_perm D D' hD v s)]

theorem zero_owner {n : ℕ} (D : Diagram n 0) : D.owner = (empty n).owner := by
  funext u
  exact Fin.elim0 u.1

theorem single_owner {n : ℕ} (D : Diagram n 1) :
    D.owner = (addDiagram (empty n) (D.owner (0, 0)) (D.owner (0, 1))).owner := by
  funext u
  rcases u with ⟨e, c⟩
  have he : e = 0 := Subsingleton.elim _ _
  subst e
  fin_cases c <;> rfl

theorem jointValue_zero {n : ℕ} (D E : Diagram n 0) (p q : Fin n → ℕ) (F : Fin n → BiPoly) :
    jointValue D E p q F = ∏ i : Fin n, F i := by
  rw [jointValue_owner_eq D (empty n) E (empty n) (zero_owner D) (zero_owner E)]
  rw [← JointDiagramDerivative.jointSelected_nil, jointSelected_empty]
  simp only [selectedLinear_apply, right_nil, left_nil]

theorem jointValue_single_left {n : ℕ} (D : Diagram n 1) (E : Diagram n 0)
    (p q : Fin n → ℕ) (F : Fin n → BiPoly) :
    jointValue D E p q F =
      jointValue (addDiagram (empty n) (D.owner (0, 0)) (D.owner (0, 1))) (empty n) p q F :=
  jointValue_owner_eq _ _ _ _ (single_owner D) (zero_owner E) p q F

theorem jointValue_single_right {n : ℕ} (D : Diagram n 0) (E : Diagram n 1)
    (p q : Fin n → ℕ) (F : Fin n → BiPoly) :
    jointValue D E p q F =
      jointValue (empty n) (addDiagram (empty n) (E.owner (0, 0)) (E.owner (0, 1))) p q F :=
  jointValue_owner_eq _ _ _ _ (zero_owner D) (single_owner E) p q F

theorem owner_degree_pos {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (hD : Admissible D p) (u : Port e) : 0 < p (D.owner u) := by
  have hm : u ∈ incidentPorts D (D.owner u) := (incidentPorts_mem _ _ _).mpr rfl
  have hl : (incidentPorts D (D.owner u)).length ≠ 0 := by
    intro h
    have hz : incidentPorts D (D.owner u) = [] := by simpa only [List.length_eq_zero_iff] using h
    rw [hz] at hm
    exact List.not_mem_nil hm
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hl) (hD _)

/-- The ORIGINAL fixed valences determine every atom's total edge
count. The zero/one split does not introduce a restricted atom type. -/
theorem atom_zero_or_one {n : ℕ} {p q : Fin n → ℕ} {N M : ℕ} (A : Atom p q N M)
    (h : ((∑ i : Fin n, p i) + (∑ i : Fin n, q i) - (N + M)) / 2 ≤ 1) :
    (A.leftEdges = 0 ∧ A.rightEdges = 0) ∨
      (A.leftEdges = 1 ∧ A.rightEdges = 0) ∨ (A.leftEdges = 0 ∧ A.rightEdges = 1) := by
  have ht : A.leftEdges + A.rightEdges ≤ 1 := by rw [total_edges_eq A]; exact h
  omega

end ProjectiveTwistorEinsteinGerms.DiagramOrderCanonical
end
