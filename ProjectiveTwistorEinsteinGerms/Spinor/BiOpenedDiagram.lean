module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiOpeningAlgebra
public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionOpeningFormula

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiOpenedDiagram

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorSeparation BiContractionSeparation
open NormalizedContractionDiagram ActualContractionTensor ContractionEdgeDeletion
open ContractionOpeningFormula BiOpeningAlgebra
open scoped BigOperators

/-- The SAME source deleted edge and updated input rank; the other spin
diagram and its input degrees are retained literally. -/
def openedJointValue {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (n : ℕ) (G : BiPoly) (t : Port e) : BiPoly := by
  cases e with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    exact jointValue (deleteDiagram D t.1) E (Function.update p (D.owner t) n) q
      (Function.update F (D.owner t) G)

theorem openedJoint_separate {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (A B : Fin a → Poly) (n : ℕ) (g : Poly) (t : Port e) :
    openedJointValue D E p q (fun i => separate (A i) (B i)) n (separate g (B (D.owner t))) t =
      separate (openedValue D p A n g t) (value E q B) := by
  cases e with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    change jointValue (deleteDiagram D t.1) E (Function.update p (D.owner t) n) q
      (Function.update (fun i => separate (A i) (B i)) (D.owner t) (separate g (B (D.owner t)))) = _
    exact jointValue_update_separate (deleteDiagram D t.1) E _ q A B (D.owner t) g

theorem openedJoint_expansion {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) {κ : Fin a → Type*} [∀ i, Fintype (κ i)]
    (A B : ∀ i, κ i → Poly) (v : Fin a) (G : κ v → Poly) (n : ℕ) (t : Port e)
    (ht : D.owner t = v) :
    openedJointValue D E p q (fun i => ∑ k, separate (A i k) (B i k)) n
      (∑ k, separate (G k) (B v k)) t =
      ∑ r : ∀ i, κ i, separate (openedValue D p (fun i => A i (r i)) n (G (r v)) t)
        (value E q (fun i => B i (r i))) := by
  cases e with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    change jointValue (deleteDiagram D t.1) E (Function.update p (D.owner t) n) q
      (Function.update (fun i => ∑ j, separate (A i j) (B i j)) (D.owner t)
        (∑ j, separate (G j) (B v j))) =
      ∑ r : ∀ i, κ i, separate
        (value (deleteDiagram D t.1) (Function.update p (D.owner t) n)
          (Function.update (fun i => A i (r i)) (D.owner t) (G (r v))))
        (value E q (fun i => B i (r i)))
    rw [ht, jointValue_update_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact jointValue_update_separate (deleteDiagram D t.1) E _ q _ _ v _

theorem opened_sum_expansion {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) {κ : Fin a → Type*} [∀ i, Fintype (κ i)]
    (A B : ∀ i, κ i → Poly) (v : Fin a) (G : κ v → Poly) (n : ℕ) :
    ((incidentPorts D v).map (fun t => portSign t •
      openedJointValue D E p q (fun i => ∑ k, separate (A i k) (B i k)) n
        (∑ k, separate (G k) (B v k)) t)).sum =
      ∑ r : ∀ i, κ i, ((incidentPorts D v).map (fun t => portSign t •
        separate (openedValue D p (fun i => A i (r i)) n (G (r v)) t)
          (value E q (fun i => B i (r i))))).sum := by
  rw [BiOpeningAlgebra.finite_list_sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [openedJoint_expansion D E p q A B v G n t ((incidentPorts_mem D v t).mp ht), Finset.smul_sum]

theorem separate_opened_sum {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ)
    (A : Fin a → Poly) (v : Fin a) (n : ℕ) (g H : Poly) :
    separate ((incidentPorts D v).map (fun t => portSign t • openedValue D p A n g t)).sum H =
      ((incidentPorts D v).map (fun t => portSign t • separate (openedValue D p A n g t) H)).sum := by
  rw [separate_list_sum_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact separate_smul_left _ _ _

end ProjectiveTwistorEinsteinGerms.BiOpenedDiagram
end
