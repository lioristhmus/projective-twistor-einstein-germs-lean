module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionOutputDegree

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionEdgeAddition

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedContractionDiagram
open ContractionEdgeDeletion ContractionOutputDegree
open scoped BigOperators

theorem new_port_not_old {e : ℕ} (L : List (Port e)) (b : SpinIndex) :
    ((0 : Fin (e + 1)), b) ∉ L.map (includePort (0 : Fin (e + 1))) := by
  intro h
  obtain ⟨t, _, ht⟩ := List.mem_map.mp h
  exact (include_edge_ne (0 : Fin (e + 1)) t) (congrArg Prod.fst ht)

def addedOwner {a e : ℕ} (D : Diagram a e) (v j : Fin a) (t : Port (e + 1)) : Fin a :=
  Fin.cases (if t.2 = 0 then v else j) (fun k => D.owner (k, t.2)) t.1

theorem addedOwner_new {a e : ℕ} (D : Diagram a e) (v j : Fin a) (c : SpinIndex) :
    addedOwner D v j (0, c) = if c = 0 then v else j := rfl

theorem addedOwner_old {a e : ℕ} (D : Diagram a e) (v j : Fin a) (t : Port e) :
    addedOwner D v j (includePort (0 : Fin (e + 1)) t) = D.owner t := by
  rcases t with ⟨k, c⟩
  simp [addedOwner, includePort]

/-- Add one oriented edge v -> j at the FRONT. Every old port and its
relative order are retained, rather than silently reordered. -/
def addDiagram {a e : ℕ} (D : Diagram a e) (v j : Fin a) : Diagram a (e + 1) where
  owner := addedOwner D v j
  portOrder := (0, 0) :: (0, 1) :: D.portOrder.map (includePort (0 : Fin (e + 1)))
  portOrder_nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · have hc := congrArg Prod.snd h
        exact (by decide : (0 : SpinIndex) ≠ 1) hc
      · exact new_port_not_old D.portOrder 0 h
    · exact List.nodup_cons.mpr ⟨new_port_not_old D.portOrder 1,
        List.Nodup.map (include_injective (0 : Fin (e + 1))) D.portOrder_nodup⟩
  portOrder_complete := by
    rintro ⟨edge, c⟩
    refine Fin.cases ?_ (fun k => ?_) edge
    · fin_cases c <;> simp
    · apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨(k, c), D.portOrder_complete _, by simp [includePort]⟩

theorem added_old_filter {a e : ℕ} (D : Diagram a e) (v j i : Fin a) :
    (D.portOrder.map (includePort (0 : Fin (e + 1)))).filter
        (fun t => decide (addedOwner D v j t = i)) =
      (incidentPorts D i).map (includePort (0 : Fin (e + 1))) := by
  rw [← map_filter_pull (includePort (0 : Fin (e + 1)))
    (fun t => decide (addedOwner D v j t = i))]
  simp only [addedOwner_old, incidentPorts]

theorem added_incident_ports {a e : ℕ} (D : Diagram a e) (v j i : Fin a) :
    incidentPorts (addDiagram D v j) i =
      (if v = i then [(0, 0)] else []) ++ (if j = i then [(0, 1)] else []) ++
        (incidentPorts D i).map (includePort (0 : Fin (e + 1))) := by
  change ((0, 0) :: (0, 1) :: D.portOrder.map (includePort (0 : Fin (e + 1)))).filter
    (fun t => decide (addedOwner D v j t = i)) = _
  rw [List.filter_cons, List.filter_cons, added_old_filter]
  by_cases hv : v = i <;> by_cases hj : j = i <;> simp [addedOwner, hv, hj]

theorem added_incident_count {a e : ℕ} (D : Diagram a e) (v j i : Fin a) :
    (incidentPorts (addDiagram D v j) i).length =
      (if v = i then 1 else 0) + (if j = i then 1 else 0) + (incidentPorts D i).length := by
  simp only [added_incident_ports, List.length_append, List.length_map, apply_ite,
    List.length_cons, List.length_nil]

theorem added_admissible {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ)
    (v j : Fin a) (hjn : j ≠ v) (hj : (incidentPorts D j).length < p j) (hD : Admissible D p) :
    Admissible (addDiagram D v j) (Function.update p v (p v + 1)) := by
  intro i
  rw [added_incident_count]
  by_cases hi : i = v
  · subst i
    simp only [ite_true, ite_eq_right hjn, Function.update_self, add_zero]
    have h := hD v
    omega
  · by_cases hij : i = j
    · subst i
      simp only [ite_eq_right (Ne.symm hjn), ite_true, Function.update_of_ne hjn, zero_add]
      omega
    · simpa only [ite_eq_right (Ne.symm hi), ite_eq_right (Ne.symm hij),
        Function.update_of_ne hi, zero_add] using hD i

theorem added_incident_word {a e : ℕ} (D : Diagram a e) (v j i : Fin a)
    (h : SpinIndex × SpinIndex) (s : Assignment e) :
    incidentWord (addDiagram D v j) i (liftAssignment (0 : Fin (e + 1)) h s) =
      (if v = i then [h.1] else []) ++ (if j = i then [h.2] else []) ++ incidentWord D i s := by
  have h0 : liftAssignment (0 : Fin (e + 1)) h s (0, 0) = h.1 := by
    rw [lift_at_edge]
    rfl
  have h1 : liftAssignment (0 : Fin (e + 1)) h s (0, 1) = h.2 := by
    rw [lift_at_edge]
    rfl
  have hA : (if v = i then [(0, 0)] else []).map (liftAssignment (0 : Fin (e + 1)) h s) =
      (if v = i then [h.1] else []) := by
    by_cases hv : v = i
    · simp only [ite_eq_left hv, List.map_cons, List.map_nil, h0]
    · simp only [ite_eq_right hv, List.map_nil]
  have hB : (if j = i then [(0, 1)] else []).map (liftAssignment (0 : Fin (e + 1)) h s) =
      (if j = i then [h.2] else []) := by
    by_cases hj : j = i
    · simp only [ite_eq_left hj, List.map_cons, List.map_nil, h1]
    · simp only [ite_eq_right hj, List.map_nil]
  have hOld : ((incidentPorts D i).map (includePort (0 : Fin (e + 1)))).map
      (liftAssignment (0 : Fin (e + 1)) h s) = incidentWord D i s := by
    rw [List.map_map]
    apply List.map_congr_left
    intro t _
    exact lift_include (0 : Fin (e + 1)) h s t
  rw [incidentWord, added_incident_ports, List.map_append, List.map_append]
  rw [hA, hB, hOld]

/-- Raising v by one and adding the edge removes precisely ONE free output slot. -/
theorem added_output_degree {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ)
    (v j : Fin a) (hjn : j ≠ v) (hj : (incidentPorts D j).length < p j) (hD : Admissible D p) :
    outputDegree (addDiagram D v j) (Function.update p v (p v + 1)) + 1 = outputDegree D p := by
  have hb := outputDegree_balance D p hD
  have hn := outputDegree_balance (addDiagram D v j) _ (added_admissible D p v j hjn hj hD)
  have hh : ∀ i : Fin a, Function.update p v (p v + 1) i = p i + (if i = v then 1 else 0) := by
    intro i
    by_cases hi : i = v <;> simp [Function.update, hi]
  have hs := congrArg (fun F : Fin a → ℕ => ∑ i : Fin a, F i) (funext hh)
  have hs' : (∑ i : Fin a, Function.update p v (p v + 1) i) = (∑ i : Fin a, p i) + 1 := by
    simpa [Finset.sum_add_distrib] using hs
  omega

end ProjectiveTwistorEinsteinGerms.ContractionEdgeAddition
end
