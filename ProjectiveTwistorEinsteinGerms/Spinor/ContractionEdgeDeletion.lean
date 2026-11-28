module

public import ProjectiveTwistorEinsteinGerms.Spinor.NormalizedContractionDiagram
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionEdgeDeletion

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram Equiv
open scoped BigOperators

def includePort {n : ℕ} (e : Fin (n + 1)) (t : Port n) : Port (n + 1) :=
  (e.succAbove t.1, t.2)

def deletePort {n : ℕ} (e : Fin (n + 1)) (t : Port (n + 1)) : Option (Port n) :=
  (finSuccEquiv' e t.1).map (fun k => (k, t.2))

theorem delete_include {n : ℕ} (e : Fin (n + 1)) (t : Port n) :
    deletePort e (includePort e t) = some t := by
  rcases t with ⟨k, a⟩
  simp [deletePort, includePort]

theorem include_edge_ne {n : ℕ} (e : Fin (n + 1)) (t : Port n) :
    (includePort e t).1 ≠ e := Fin.succAbove_ne e t.1

theorem include_injective {n : ℕ} (e : Fin (n + 1)) : Function.Injective (includePort e) := by
  intro s t h
  have he := congrArg (deletePort e) h
  simpa only [delete_include, Option.some.injEq] using he

theorem delete_none {n : ℕ} (e : Fin (n + 1)) (t : Port (n + 1)) :
    deletePort e t = none ↔ t.1 = e := by
  rcases t with ⟨k, a⟩
  have he : deletePort e (k, a) = none ↔ e = k := by
    simp only [deletePort, Option.map_eq_none_iff, finSuccEquiv'_eq_none]
  exact he.trans eq_comm

theorem include_of_delete {n : ℕ} (e : Fin (n + 1)) (t : Port (n + 1)) (s : Port n)
    (h : deletePort e t = some s) : includePort e s = t := by
  rcases t with ⟨k, a⟩
  cases hk : finSuccEquiv' e k with
  | none => simp [deletePort, hk] at h
  | some j =>
    have hs : (j, a) = s := by simpa only [deletePort, hk, Option.map_some, Option.some.injEq] using h
    subst s
    have he : k = e.succAbove j := finSuccEquiv'_eq_some.mp hk
    exact Prod.ext he.symm rfl

/-- Re-embedding the surviving ordered ports is exactly filtering the two
ports of e out of the original list, without changing any other position. -/
theorem retained_port_order {n : ℕ} (e : Fin (n + 1)) (L : List (Port (n + 1))) :
    (L.filterMap (deletePort e)).map (includePort e) =
      L.filter (fun t => decide (t.1 ≠ e)) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    cases ht : deletePort e t with
    | none =>
      have he : t.1 = e := (delete_none e t).mp ht
      simp [ht, he, ih]
    | some s =>
      have he := include_of_delete e t s ht
      subst t
      simp [delete_include, include_edge_ne, ih]

def deleteDiagram {arity n : ℕ} (D : Diagram arity (n + 1)) (e : Fin (n + 1)) :
    Diagram arity n where
  owner t := D.owner (includePort e t)
  portOrder := D.portOrder.filterMap (deletePort e)
  portOrder_nodup := by
    apply List.Nodup.of_map (includePort e)
    rw [retained_port_order]
    exact D.portOrder_nodup.filter _
  portOrder_complete := by
    intro t
    exact List.mem_filterMap.mpr ⟨includePort e t, D.portOrder_complete _, delete_include e t⟩

theorem map_filter_pull {α β : Type*} (f : α → β) (P : β → Bool) (L : List α) :
    (L.filter (fun a => P (f a))).map f = (L.map f).filter P := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : P (f a) <;> simp [h, ih]

theorem deleted_incident_ports {arity n : ℕ} (D : Diagram arity (n + 1))
    (e : Fin (n + 1)) (v : Fin arity) :
    (incidentPorts (deleteDiagram D e) v).map (includePort e) =
      (incidentPorts D v).filter (fun t => decide (t.1 ≠ e)) := by
  change ((D.portOrder.filterMap (deletePort e)).filter
    (fun t => decide (D.owner (includePort e t) = v))).map (includePort e) = _
  rw [map_filter_pull (includePort e) (fun t : Port (n + 1) => decide (D.owner t = v)),
    retained_port_order]
  unfold incidentPorts
  rw [List.filter_filter, List.filter_filter]
  congr 1
  funext t
  exact Bool.and_comm _ _

theorem endpoint_owner_injective {arity n : ℕ} (D : Diagram arity (n + 1))
    (e : Fin (n + 1)) (he : D.owner (e, 0) ≠ D.owner (e, 1)) :
    Function.Injective (fun a : SpinIndex => D.owner (e, a)) := by
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · exact False.elim (he h)
  · exact False.elim (he h.symm)
  · rfl

/-- At either endpoint of a non-loop edge, precisely its one actual port
is erased. Spin labels are not used as keys, so repeated spin values survive. -/
theorem deleted_endpoint_ports {arity n : ℕ} (D : Diagram arity (n + 1))
    (e : Fin (n + 1)) (a : SpinIndex) (he : D.owner (e, 0) ≠ D.owner (e, 1)) :
    (incidentPorts (deleteDiagram D e) (D.owner (e, a))).map (includePort e) =
      (incidentPorts D (D.owner (e, a))).erase (e, a) := by
  rw [deleted_incident_ports, (incidentPorts_nodup D (D.owner (e, a))).erase_eq_filter]
  apply List.filter_congr
  rintro ⟨k, b⟩ ht
  have ho := (incidentPorts_mem D (D.owner (e, a)) (k, b)).mp ht
  by_cases hk : k = e
  · subst k
    have hb : b = a := endpoint_owner_injective D e he ho
    simp [hb]
  · have hp : (k, b) ≠ (e, a) := by
      intro h
      exact hk (congrArg Prod.fst h)
    simp [hk, hp]

theorem deleted_other_ports {arity n : ℕ} (D : Diagram arity (n + 1))
    (e : Fin (n + 1)) (v : Fin arity)
    (hv0 : v ≠ D.owner (e, 0)) (hv1 : v ≠ D.owner (e, 1)) :
    (incidentPorts (deleteDiagram D e) v).map (includePort e) = incidentPorts D v := by
  rw [deleted_incident_ports]
  apply List.filter_eq_self.mpr
  rintro ⟨k, a⟩ ht
  apply decide_eq_true_eq.mpr
  intro hk
  change k = e at hk
  subst k
  have ho := (incidentPorts_mem D v (e, a)).mp ht
  fin_cases a
  · exact hv0 ho.symm
  · exact hv1 ho.symm

def headAt (h : SpinIndex × SpinIndex) (a : SpinIndex) : SpinIndex :=
  if a = 0 then h.1 else h.2

def liftAssignment {n : ℕ} (e : Fin (n + 1)) (h : SpinIndex × SpinIndex)
    (s : Assignment n) (t : Port (n + 1)) : SpinIndex :=
  (finSuccEquiv' e t.1).elim (headAt h t.2) (fun k => s (k, t.2))

theorem lift_include {n : ℕ} (e : Fin (n + 1)) (h : SpinIndex × SpinIndex)
    (s : Assignment n) (t : Port n) : liftAssignment e h s (includePort e t) = s t := by
  rcases t with ⟨k, a⟩
  simp [liftAssignment, includePort]

theorem lift_at_edge {n : ℕ} (e : Fin (n + 1)) (h : SpinIndex × SpinIndex)
    (s : Assignment n) (a : SpinIndex) : liftAssignment e h s (e, a) = headAt h a := by
  simp [liftAssignment]

theorem lift_restrict {n : ℕ} (e : Fin (n + 1)) (s : Assignment (n + 1)) :
    liftAssignment e (s (e, 0), s (e, 1)) (fun t => s (includePort e t)) = s := by
  funext t
  rcases t with ⟨k, a⟩
  cases hk : finSuccEquiv' e k with
  | none =>
    have he : e = k := finSuccEquiv'_eq_none.mp hk
    subst k
    fin_cases a <;> simp [liftAssignment, headAt]
  | some j =>
    have he : k = e.succAbove j := finSuccEquiv'_eq_some.mp hk
    subst k
    simp [liftAssignment, includePort]

/-- All original spin assignments are bijectively the remaining assignments
and the two actual labels of the deleted edge. -/
def assignmentSplit {n : ℕ} (e : Fin (n + 1)) :
    Assignment (n + 1) ≃ Assignment n × (SpinIndex × SpinIndex) where
  toFun s := ((fun t => s (includePort e t)), (s (e, 0), s (e, 1)))
  invFun z := liftAssignment e z.2 z.1
  left_inv := lift_restrict e
  right_inv := by
    rintro ⟨s, h⟩
    apply Prod.ext
    · funext t
      exact lift_include e h s t
    · apply Prod.ext <;> simp [lift_at_edge, headAt]

theorem sum_assignments_split {n : ℕ} (e : Fin (n + 1))
    (P : Assignment (n + 1) → Poly) :
    (∑ s : Assignment (n + 1), P s) =
      ∑ s : Assignment n, ∑ a : SpinIndex, ∑ b : SpinIndex, P (liftAssignment e (a, b) s) := by
  calc
    _ = ∑ z : Assignment n × (SpinIndex × SpinIndex), P ((assignmentSplit e).symm z) :=
      (Fintype.sum_bijective (assignmentSplit e).symm (assignmentSplit e).symm.bijective
        _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      exact Fintype.sum_prod_type _

theorem edgeWeight_split {n : ℕ} (e : Fin (n + 1)) (h : SpinIndex × SpinIndex)
    (s : Assignment n) :
    edgeWeight (liftAssignment e h s) = C (epsilonUpper h.1 h.2) * edgeWeight s := by
  unfold edgeWeight
  rw [Fin.prod_univ_succAbove _ e, map_mul]
  congr 1
  · simp [lift_at_edge, headAt]
  · congr 1
    apply Finset.prod_congr rfl
    intro k _
    rw [show (e.succAbove k, (0 : SpinIndex)) = includePort e (k, 0) from rfl,
      show (e.succAbove k, (1 : SpinIndex)) = includePort e (k, 1) from rfl,
      lift_include, lift_include]

theorem deleted_endpoint_word {arity n : ℕ} (D : Diagram arity (n + 1))
    (e : Fin (n + 1)) (a : SpinIndex) (h : SpinIndex × SpinIndex) (s : Assignment n)
    (he : D.owner (e, 0) ≠ D.owner (e, 1)) :
    incidentWord (deleteDiagram D e) (D.owner (e, a)) s =
      ((incidentPorts D (D.owner (e, a))).erase (e, a)).map (liftAssignment e h s) := by
  have hp := congrArg (List.map (liftAssignment e h s)) (deleted_endpoint_ports D e a he)
  simpa only [List.map_map, Function.comp_def, lift_include, incidentWord] using hp

theorem deleted_other_word {arity n : ℕ} (D : Diagram arity (n + 1))
    (e : Fin (n + 1)) (v : Fin arity) (h : SpinIndex × SpinIndex) (s : Assignment n)
    (hv0 : v ≠ D.owner (e, 0)) (hv1 : v ≠ D.owner (e, 1)) :
    incidentWord (deleteDiagram D e) v s = incidentWord D v (liftAssignment e h s) := by
  have hp := congrArg (List.map (liftAssignment e h s)) (deleted_other_ports D e v hv0 hv1)
  simpa only [List.map_map, Function.comp_def, lift_include, incidentWord] using hp

/-- Keywise one-position erasure commutes with reading spin values even
when several distinct ports carry the same spin label. -/
theorem erasurePairs_keywise {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (s : α → SpinIndex) :
    erasurePairs (L.map s) = L.map (fun t => (s t, (L.erase t).map s)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rcases List.nodup_cons.mp hL with ⟨ha, hL⟩
    simp only [List.map_cons, erasurePairs, ih hL, List.erase_cons_head, List.map_map,
      Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro t ht
    have hne : a ≠ t := by intro h; subst t; exact ha ht
    simp [hne]

theorem incident_erasurePairs_keywise {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (s : Assignment edges) :
    erasurePairs (incidentWord D v s) =
      (incidentPorts D v).map (fun t => (s t, ((incidentPorts D v).erase t).map s)) :=
  erasurePairs_keywise _ (incidentPorts_nodup D v) s

theorem normalizedOpening_actual_ports {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (s : Assignment edges) (n : ℕ) (f : Poly) (c : SpinIndex) :
    normalizedOpening n (incidentWord D v s) f c =
      ((incidentPorts D v).map (fun t => epsilonLower (s t) c •
        normalized n (((incidentPorts D v).erase t).map s) f)).sum := by
  unfold normalizedOpening
  rw [incident_erasurePairs_keywise]
  simp only [List.map_map, Function.comp_def]

/-- The raw opening in the original finite diagram sum is indexed by the
actual incident ports, with their original order and normalization. -/
theorem rawOpenedValue_actual_ports {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly)
    (n : ℕ) (f : Poly) (c : SpinIndex) :
    rawOpenedValue D v p F n f c =
      ∑ s : Assignment edges, (edgeWeight s * remainingProduct D v p F s) *
        ((incidentPorts D v).map (fun t => epsilonLower (s t) c •
          normalized n (((incidentPorts D v).erase t).map s) f)).sum := by
  unfold rawOpenedValue focusedValue
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [normalizedOpening_actual_ports]

end ProjectiveTwistorEinsteinGerms.ContractionEdgeDeletion
end
