module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionOpeningFactors

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionOpeningFormula

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionEdgeDeletion ContractionOpeningFactors
open scoped BigOperators

theorem mul_mapped_sum {α : Type*} (A : Poly) (L : List α) (T : α → Poly) :
    A * (L.map T).sum = (L.map (fun t => A * T t)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

theorem finite_list_sum_swap {ι α : Type*} [Fintype ι] (L : List α) (T : ι → α → Poly) :
    (∑ s : ι, (L.map (T s)).sum) = (L.map (fun t => ∑ s : ι, T s t)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem contract_mapped_sum {α : Type*} (L : List α) (T : α → FreePoly) :
    contract (fun c => (L.map (fun t => T t c)).sum) = (L.map (fun t => contract (T t))).sum := by
  induction L with
  | nil => simp [contract]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [contract_add, ih]

def portTerm {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly)
    (t : Port edges) (c : SpinIndex) : Poly :=
  ∑ s : Assignment edges, (edgeWeight s * remainingProduct D v p F s) *
    (epsilonLower (s t) c • normalized n (((incidentPorts D v).erase t).map s) f)

/-- E_j is the value of the ACTUAL deleted-edge diagram, with only the
original distinguished input and its degree changed to f and p-1. -/
def openedValue {arity edges : ℕ} (D : Diagram arity edges) (p : Fin arity → ℕ)
    (F : Fin arity → Poly) (n : ℕ) (f : Poly) (t : Port edges) : Poly := by
  cases edges with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    exact value (deleteDiagram D t.1) (Function.update p (D.owner t) n)
      (Function.update F (D.owner t) f)

def portSign {edges : ℕ} (t : Port edges) : ℂ := orientationSign (t.2 == 0)

def openedIntegrand {arity k : ℕ} (D : Diagram arity (k + 1)) (e : Fin (k + 1))
    (q : SpinIndex) (p : Fin arity → ℕ) (F : Fin arity → Poly)
    (n : ℕ) (f : Poly) (s : Assignment k) : Poly :=
  (spectator D e q p F s * normalized n (incidentWord (deleteDiagram D e) (D.owner (e, q)) s) f) *
    normalized (p (D.owner (e, otherSide q)))
      (incidentWord (deleteDiagram D e) (D.owner (e, otherSide q)) s)
      (F (D.owner (e, otherSide q)))

theorem openedValue_eq_sum {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (F : Fin arity → Poly)
    (n : ℕ) (f : Poly) (he : D.owner (e, 0) ≠ D.owner (e, 1)) :
    openedValue D p F n f (e, q) = ∑ s : Assignment k, openedIntegrand D e q p F n f s :=
  deleted_value_factor D e q p F n f he

theorem rawOpenedValue_as_portTerms {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly) (c : SpinIndex) :
    rawOpenedValue D v p F n f c =
      ((incidentPorts D v).map (fun t => portTerm D v p F n f t c)).sum := by
  rw [rawOpenedValue_actual_ports]
  calc
    _ = ∑ s : Assignment edges, ((incidentPorts D v).map (fun t =>
        (edgeWeight s * remainingProduct D v p F s) *
          (epsilonLower (s t) c • normalized n (((incidentPorts D v).erase t).map s) f))).sum := by
      apply Finset.sum_congr rfl
      intro s _
      exact mul_mapped_sum _ _ _
    _ = _ := finite_list_sum_swap _ _

/-- The original finite assignment sum around a chosen port factors into
the already proved marked-edge operation, with its actual spectator product. -/
theorem portTerm_factor {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (F : Fin arity → Poly)
    (n : ℕ) (f : Poly) (c : SpinIndex) (he : D.owner (e, 0) ≠ D.owner (e, 1)) :
    (((n + 1 : ℕ) : ℂ))⁻¹ • portTerm D (D.owner (e, q)) p F n f (e, q) c =
      ∑ s : Assignment k, markedEdgeTerm (q == 0) n (p (D.owner (e, otherSide q)))
        (incidentWord (deleteDiagram D e) (D.owner (e, q)) s)
        (incidentWord (deleteDiagram D e) (D.owner (e, otherSide q)) s)
        f (F (D.owner (e, otherSide q))) (spectator D e q p F s) c := by
  unfold portTerm
  rw [sum_assignments_by_port e q, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold markedEdgeTerm
  apply congrArg (fun P : Poly => (((n + 1 : ℕ) : ℂ))⁻¹ • P)
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [edgeWeight_split e (headFor q a b) s,
    remainingProduct_factor D e q p F (headFor q a b) s he,
    ← deleted_endpoint_word D e q (headFor q a b) s he,
    lift_at_edge, headFor_selected, headFor_partner, headFor_weight]
  simp only [← C_mul', map_mul]
  unfold spectator
  ring

theorem port_contraction {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (F : Fin arity → Poly)
    (n : ℕ) (f : Poly) (he : D.owner (e, 0) ≠ D.owner (e, 1))
    (hD : Admissible D p) (hF : ∀ i, (F i).IsHomogeneous (p i)) :
    contract (portTerm D (D.owner (e, q)) p F n f (e, q)) =
      portSign (e, q) • openedValue D p F n f (e, q) := by
  have ht : (fun c => (((n + 1 : ℕ) : ℂ))⁻¹ • portTerm D (D.owner (e, q)) p F n f (e, q) c) =
      fun c => ∑ s : Assignment k,
        markedEdgeTerm (q == 0) n (p (D.owner (e, otherSide q)))
          (incidentWord (deleteDiagram D e) (D.owner (e, q)) s)
          (incidentWord (deleteDiagram D e) (D.owner (e, otherSide q)) s)
          f (F (D.owner (e, otherSide q))) (spectator D e q p F s) c := by
    funext c
    exact portTerm_factor D e q p F n f c he
  apply (smul_right_inj (inv_ne_zero (degree_cast_ne_zero n))).mp
  calc
    _ = contract (fun c => (((n + 1 : ℕ) : ℂ))⁻¹ •
        portTerm D (D.owner (e, q)) p F n f (e, q) c) := (contract_smul _ _).symm
    _ = contract (fun c => ∑ s : Assignment k,
        markedEdgeTerm (q == 0) n (p (D.owner (e, otherSide q)))
          (incidentWord (deleteDiagram D e) (D.owner (e, q)) s)
          (incidentWord (deleteDiagram D e) (D.owner (e, otherSide q)) s)
          f (F (D.owner (e, otherSide q))) (spectator D e q p F s) c) := congrArg contract ht
    _ = ∑ s : Assignment k, contract (markedEdgeTerm (q == 0) n (p (D.owner (e, otherSide q)))
          (incidentWord (deleteDiagram D e) (D.owner (e, q)) s)
          (incidentWord (deleteDiagram D e) (D.owner (e, otherSide q)) s)
          f (F (D.owner (e, otherSide q))) (spectator D e q p F s)) := contract_finite_sum _
    _ = ∑ s : Assignment k, portSign (e, q) •
        ((((n + 1 : ℕ) : ℂ))⁻¹ • openedIntegrand D e q p F n f s) := by
      apply Finset.sum_congr rfl
      intro s _
      exact marked_edge_opening (q == 0) n (p (D.owner (e, otherSide q))) _ _ _ _ _
        (hF _) (deleted_partner_shorter D e q p s he hD)
    _ = (((n + 1 : ℕ) : ℂ))⁻¹ •
        (portSign (e, q) • ∑ s : Assignment k, openedIntegrand D e q p F n f s) := by
      simp only [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro s _
      exact smul_comm _ _ _
    _ = _ := by rw [openedValue_eq_sum D e q p F n f he]

theorem every_port_contraction {arity edges : ℕ} (D : Diagram arity edges)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly) (t : Port edges)
    (he : D.owner (t.1, 0) ≠ D.owner (t.1, 1))
    (hD : Admissible D p) (hF : ∀ i, (F i).IsHomogeneous (p i)) :
    contract (portTerm D (D.owner t) p F n f t) = portSign t • openedValue D p F n f t := by
  cases edges with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    rcases t with ⟨e, q⟩
    exact port_contraction D e q p F n f he hD hF

/-- The source's first opening formula, including the empty-edge/empty-word
cases, for actual loop-free finite diagrams of every arity and degree. -/
theorem focused_loopfree_opening {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly)
    (hLoop : LoopFree D) (hD : Admissible D p) (hF : ∀ i, (F i).IsHomogeneous (p i)) :
    contract (lowerValue D v p F n f) = (((n + 1 : ℕ) : ℂ))⁻¹ •
      ((incidentPorts D v).map (fun t => portSign t • openedValue D p F n f t)).sum := by
  have hr : rawOpenedValue D v p F n f =
      fun c => ((incidentPorts D v).map (fun t => portTerm D v p F n f t c)).sum := by
    funext c
    exact rawOpenedValue_as_portTerms D v p F n f c
  rw [diagram_lower_contraction, hr, contract_mapped_sum]
  apply congrArg (fun P : Poly => (((n + 1 : ℕ) : ℂ))⁻¹ • P)
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hv := (incidentPorts_mem D v t).mp ht
  subst v
  exact every_port_contraction D p F n f t (hLoop t.1) hD hF

theorem original_loopfree_opening {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (hp : p v = n + 1)
    (f : Poly) (hLoop : LoopFree D) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) :
    contract (fun c => value D p (Function.update F v (lower f c))) =
      (((n + 1 : ℕ) : ℂ))⁻¹ •
        ((incidentPorts D v).map (fun t => portSign t • openedValue D p F n f t)).sum := by
  have he : lowerValue D v p F n f = fun c => value D p (Function.update F v (lower f c)) := by
    funext c
    exact lowerValue_is_original_replacement D v p F n hp f c
  rw [← he]
  exact focused_loopfree_opening D v p F n f hLoop hD hF

end ProjectiveTwistorEinsteinGerms.ContractionOpeningFormula
end
