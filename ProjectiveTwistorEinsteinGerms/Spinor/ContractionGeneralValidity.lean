module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionGeneralOpening

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionGeneralValidity

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionEdgeDeletion ContractionOpeningFormula
open ContractionOpeningValidity ContractionOutputDegree
open scoped BigOperators

theorem filter_length_lt_of_removed {α : Type*} [DecidableEq α] (L : List α)
    (a : α) (P : α → Bool) (ha : a ∈ L) (hPa : P a = false) :
    (L.filter P).length < L.length := by
  have hp := ((List.perm_cons_erase ha).filter P).length_eq
  have hl : (L.filter P).length = ((L.erase a).filter P).length := by
    simpa [hPa] using hp
  have hle := List.length_filter_le P (L.erase a)
  have ho := (List.perm_cons_erase ha).length_eq
  simp only [List.length_cons] at ho
  omega

/-- Removing an incident edge removes at least one slot of the input.
This includes self-loops, where TWO slots are removed. -/
theorem deleted_admissible {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (n : ℕ)
    (hp : p (D.owner (e, q)) = n + 1) (hD : Admissible D p) :
    Admissible (deleteDiagram D e) (Function.update p (D.owner (e, q)) n) := by
  classical
  intro i
  have hl := congrArg List.length (deleted_incident_ports D e i)
  simp only [List.length_map] at hl
  by_cases hi : i = D.owner (e, q)
  · subst i
    have ht : (e, q) ∈ incidentPorts D (D.owner (e, q)) :=
      (incidentPorts_mem D _ _).mpr rfl
    have hr := filter_length_lt_of_removed (incidentPorts D (D.owner (e, q))) (e, q)
      (fun t => decide (t.1 ≠ e)) ht (by simp)
    have hb := hD (D.owner (e, q))
    rw [hp] at hb
    have hn : (incidentPorts (deleteDiagram D e) (D.owner (e, q))).length ≤ n := by omega
    simpa [Function.update] using hn
  · have hb : (incidentPorts (deleteDiagram D e) i).length ≤ p i := by
      calc
        _ = ((incidentPorts D i).filter (fun t => decide (t.1 ≠ e))).length := hl
        _ ≤ (incidentPorts D i).length := List.length_filter_le _ _
        _ ≤ p i := hD i
    simpa [Function.update, hi] using hb

theorem opened_normalizations_nonzero {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (n : ℕ)
    (hp : p (D.owner (e, q)) = n + 1) (hD : Admissible D p)
    (i : Fin arity) (s : Assignment k) :
    ((((Function.update p (D.owner (e, q)) n) i).descFactorial
      (incidentWord (deleteDiagram D e) i s).length : ℕ) : ℂ) ≠ 0 :=
  selected_normalizations_nonzero (deleteDiagram D e) _ (deleted_admissible D e q p n hp hD) i s

theorem deleted_output_degree {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (n : ℕ)
    (hp : p (D.owner (e, q)) = n + 1) (hD : Admissible D p) :
    outputDegree (deleteDiagram D e) (Function.update p (D.owner (e, q)) n) =
      outputDegree D p + 1 := by
  have hb := outputDegree_balance D p hD
  have hn := outputDegree_balance (deleteDiagram D e) _ (deleted_admissible D e q p n hp hD)
  have hs := sum_updated_degree p (D.owner (e, q)) n hp
  omega

theorem opened_value_homogeneous {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ)
    (hp : p (D.owner (e, q)) = n + 1) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) (f : Poly) (hf : f.IsHomogeneous n) :
    (openedValue D p F n f (e, q)).IsHomogeneous (outputDegree D p + 1) := by
  have h := value_homogeneous (deleteDiagram D e) _ _ (deleted_admissible D e q p n hp hD)
    (homogeneous_update p F (D.owner (e, q)) n f hF hf)
  rw [deleted_output_degree D e q p n hp hD] at h
  exact h

end ProjectiveTwistorEinsteinGerms.ContractionGeneralValidity
end
