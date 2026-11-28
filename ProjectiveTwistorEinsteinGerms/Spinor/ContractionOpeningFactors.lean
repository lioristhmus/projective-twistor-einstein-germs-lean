module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionEdgeDeletion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionOpeningFactors

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionEdgeDeletion
open scoped BigOperators

theorem wordDerivative_perm {w z : List SpinIndex} (h : w.Perm z) (f : Poly) :
    wordDerivative w f = wordDerivative z f := by
  induction h generalizing f with
  | nil => rfl
  | cons a h ih => exact ih (pderiv a f)
  | swap a b w =>
    simp only [wordDerivative]
    exact congrArg (wordDerivative w) (pderiv_comm _ _ f)
  | trans h1 h2 ih1 ih2 => exact (ih1 f).trans (ih2 f)

theorem normalized_perm (p : ℕ) {w z : List SpinIndex} (h : w.Perm z) (f : Poly) :
    normalized p w f = normalized p z f := by
  unfold normalized
  rw [h.length_eq, wordDerivative_perm h f]

theorem normalized_key_peel {α : Type*} [DecidableEq α] (p : ℕ) (L : List α)
    (a : α) (ha : a ∈ L) (s : α → SpinIndex) (f : Poly) :
    normalized p (L.map s) f = normalized p (s a :: (L.erase a).map s) f :=
  normalized_perm p ((List.perm_cons_erase ha).map s) f

def otherSide (q : SpinIndex) : SpinIndex := if q = 0 then 1 else 0
def headFor (q a b : SpinIndex) : SpinIndex × SpinIndex := if q = 0 then (a, b) else (b, a)

theorem headFor_selected (q a b : SpinIndex) : headAt (headFor q a b) q = a := by
  fin_cases q <;> simp [headAt, headFor]

theorem headFor_partner (q a b : SpinIndex) : headAt (headFor q a b) (otherSide q) = b := by
  fin_cases q <;> simp [headAt, headFor, otherSide]

theorem headFor_weight (q a b : SpinIndex) :
    epsilonUpper (headFor q a b).1 (headFor q a b).2 = edgeKernel (q == 0) a b := by
  fin_cases q <;> simp [headFor, edgeKernel]

theorem endpoint_ne_other {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (he : D.owner (e, 0) ≠ D.owner (e, 1)) :
    D.owner (e, q) ≠ D.owner (e, otherSide q) := by
  fin_cases q
  · simpa [otherSide] using he
  · simpa [otherSide] using he.symm

theorem not_either_endpoint {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (i : Fin arity)
    (hv : i ≠ D.owner (e, q)) (hu : i ≠ D.owner (e, otherSide q)) :
    i ≠ D.owner (e, 0) ∧ i ≠ D.owner (e, 1) := by
  fin_cases q
  · simpa [otherSide] using And.intro hv hu
  · simpa [otherSide] using And.intro hu hv

theorem sum_assignments_by_port {k : ℕ} (e : Fin (k + 1)) (q : SpinIndex)
    (P : Assignment (k + 1) → Poly) :
    (∑ s : Assignment (k + 1), P s) =
      ∑ s : Assignment k, ∑ b : SpinIndex, ∑ a : SpinIndex,
        P (liftAssignment e (headFor q a b) s) := by
  rw [sum_assignments_split e]
  fin_cases q
  · apply Finset.sum_congr rfl
    intro s _
    change (∑ a : SpinIndex, ∑ b : SpinIndex, P (liftAssignment e (a, b) s)) =
      ∑ b : SpinIndex, ∑ a : SpinIndex, P (liftAssignment e (a, b) s)
    exact Finset.sum_comm
  · rfl

/-- Moving the selected partner port to the head uses only the proved
permutation invariance of the actual mixed partial derivatives. -/
theorem normalized_endpoint_word {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (h : SpinIndex × SpinIndex) (s : Assignment k)
    (he : D.owner (e, 0) ≠ D.owner (e, 1)) (p : ℕ) (f : Poly) :
    normalized p (incidentWord D (D.owner (e, q)) (liftAssignment e h s)) f =
      normalized p (headAt h q :: incidentWord (deleteDiagram D e) (D.owner (e, q)) s) f := by
  have hm : (e, q) ∈ incidentPorts D (D.owner (e, q)) :=
    (incidentPorts_mem D _ _).mpr rfl
  have hp := normalized_key_peel p (incidentPorts D (D.owner (e, q))) (e, q) hm
    (liftAssignment e h s) f
  rw [← deleted_endpoint_word D e q h s he, lift_at_edge] at hp
  exact hp

theorem deleted_partner_shorter {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (s : Assignment k)
    (he : D.owner (e, 0) ≠ D.owner (e, 1)) (hD : Admissible D p) :
    (incidentWord (deleteDiagram D e) (D.owner (e, otherSide q)) s).length <
      p (D.owner (e, otherSide q)) := by
  let u := D.owner (e, otherSide q)
  have hm : (e, otherSide q) ∈ incidentPorts D u := (incidentPorts_mem D _ _).mpr rfl
  have hp := (List.perm_cons_erase hm).length_eq
  have hd := congrArg List.length (deleted_endpoint_ports D e (otherSide q) he)
  simp only [List.length_cons] at hp
  simp only [List.length_map] at hd
  rw [incidentWord_length]
  have ha := hD u
  change (incidentPorts D u).length ≤ p u at ha
  change (incidentPorts D u).length = ((incidentPorts D u).erase (e, otherSide q)).length + 1 at hp
  change (incidentPorts (deleteDiagram D e) u).length =
    ((incidentPorts D u).erase (e, otherSide q)).length at hd
  change (incidentPorts (deleteDiagram D e) u).length < p u
  omega

def otherProduct {arity edges : ℕ} (D : Diagram arity edges) (v u : Fin arity)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (s : Assignment edges) : Poly :=
  ∏ i ∈ (Finset.univ.erase v).erase u, normalized (p i) (incidentWord D i s) (F i)

theorem otherProduct_lift {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (F : Fin arity → Poly)
    (h : SpinIndex × SpinIndex) (s : Assignment k) :
    otherProduct D (D.owner (e, q)) (D.owner (e, otherSide q)) p F (liftAssignment e h s) =
      otherProduct (deleteDiagram D e) (D.owner (e, q)) (D.owner (e, otherSide q)) p F s := by
  apply Finset.prod_congr rfl
  intro i hi
  have hu := (Finset.mem_erase.mp hi).1
  have hv := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  have hh := not_either_endpoint D e q i hv hu
  rw [← deleted_other_word D e i h s hh.1 hh.2]

theorem remainingProduct_factor {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (F : Fin arity → Poly)
    (h : SpinIndex × SpinIndex) (s : Assignment k)
    (he : D.owner (e, 0) ≠ D.owner (e, 1)) :
    remainingProduct D (D.owner (e, q)) p F (liftAssignment e h s) =
      normalized (p (D.owner (e, otherSide q)))
          (headAt h (otherSide q) :: incidentWord (deleteDiagram D e) (D.owner (e, otherSide q)) s)
          (F (D.owner (e, otherSide q))) *
        otherProduct (deleteDiagram D e) (D.owner (e, q)) (D.owner (e, otherSide q)) p F s := by
  let v := D.owner (e, q)
  let u := D.owner (e, otherSide q)
  have hu : u ∈ Finset.univ.erase v := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact (endpoint_ne_other D e q he).symm
  calc
    _ = normalized (p u) (incidentWord D u (liftAssignment e h s)) (F u) *
        otherProduct D v u p F (liftAssignment e h s) :=
      (Finset.mul_prod_erase (Finset.univ.erase v) _ hu).symm
    _ = _ := by rw [normalized_endpoint_word D e (otherSide q) h s he, otherProduct_lift D e q]

theorem two_vertex_product_update {arity : ℕ} (v u : Fin arity) (p : Fin arity → ℕ)
    (F : Fin arity → Poly) (w : Fin arity → List SpinIndex) (n : ℕ) (f : Poly) (huv : v ≠ u) :
    (∏ i : Fin arity, normalized ((Function.update p v n) i) (w i) ((Function.update F v f) i)) =
      normalized n (w v) f * normalized (p u) (w u) (F u) *
        ∏ i ∈ (Finset.univ.erase v).erase u, normalized (p i) (w i) (F i) := by
  let T := fun i => normalized ((Function.update p v n) i) (w i) ((Function.update F v f) i)
  have hu : u ∈ Finset.univ.erase v := by simp [huv.symm]
  have he : (∏ i : Fin arity, T i) = T v *
      (T u * ∏ i ∈ (Finset.univ.erase v).erase u, T i) := by
    rw [← Finset.mul_prod_erase Finset.univ T (Finset.mem_univ v),
      ← Finset.mul_prod_erase (Finset.univ.erase v) T hu]
  change (∏ i : Fin arity, T i) = _
  rw [he]
  have hvT : T v = normalized n (w v) f := by simp [T, Function.update]
  have huT : T u = normalized (p u) (w u) (F u) := by simp [T, Function.update, huv.symm]
  have hrest : (∏ i ∈ (Finset.univ.erase v).erase u, T i) =
      ∏ i ∈ (Finset.univ.erase v).erase u, normalized (p i) (w i) (F i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hv := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [T, Function.update, hv]
  rw [hvT, huT, hrest]
  ring

def spectator {arity k : ℕ} (D : Diagram arity (k + 1)) (e : Fin (k + 1))
    (q : SpinIndex) (p : Fin arity → ℕ) (F : Fin arity → Poly) (s : Assignment k) : Poly :=
  edgeWeight s * otherProduct (deleteDiagram D e) (D.owner (e, q))
    (D.owner (e, otherSide q)) p F s

/-- The value on the deleted graph is exactly the remaining-input product
used by the marked-edge theorem, with the original distinguished input updated. -/
theorem deleted_value_factor {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (F : Fin arity → Poly)
    (n : ℕ) (f : Poly) (he : D.owner (e, 0) ≠ D.owner (e, 1)) :
    value (deleteDiagram D e) (Function.update p (D.owner (e, q)) n)
        (Function.update F (D.owner (e, q)) f) =
      ∑ s : Assignment k,
        (spectator D e q p F s * normalized n (incidentWord (deleteDiagram D e) (D.owner (e, q)) s) f) *
          normalized (p (D.owner (e, otherSide q)))
            (incidentWord (deleteDiagram D e) (D.owner (e, otherSide q)) s)
            (F (D.owner (e, otherSide q))) := by
  unfold value
  apply Finset.sum_congr rfl
  intro s _
  rw [two_vertex_product_update _ _ p F _ n f (endpoint_ne_other D e q he)]
  unfold spectator otherProduct
  ring

end ProjectiveTwistorEinsteinGerms.ContractionOpeningFactors
end
