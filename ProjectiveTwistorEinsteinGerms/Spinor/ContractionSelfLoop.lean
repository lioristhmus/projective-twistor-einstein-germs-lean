module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionOpeningFactors

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionSelfLoop

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionEdgeDeletion ContractionOpeningFactors
open scoped BigOperators

theorem two_port_erasures {k : ℕ} (e : Fin (k + 1)) (L : List (Port (k + 1)))
    (hL : L.Nodup) :
    (L.erase (e, 0)).erase (e, 1) = L.filter (fun t => decide (t.1 ≠ e)) := by
  rw [(hL.erase (e, 0)).erase_eq_filter, hL.erase_eq_filter, List.filter_filter]
  apply List.filter_congr
  rintro ⟨j, a⟩ _
  by_cases hj : j = e
  · subst j
    fin_cases a <;> simp
  · simp [hj]

/-- Both endpoints of a self-edge belong to the SAME original input.
Its two selected derivatives can be moved to the front without changing
the normalized tensor-slot operation or any surviving port label. -/
theorem normalized_loop_word {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (he : D.owner (e, 0) = D.owner (e, 1))
    (h : SpinIndex × SpinIndex) (s : Assignment k) (p : ℕ) (f : Poly) :
    normalized p (incidentWord D (D.owner (e, 0)) (liftAssignment e h s)) f =
      normalized p (h.1 :: h.2 :: incidentWord (deleteDiagram D e) (D.owner (e, 0)) s) f := by
  classical
  have ht0 : (e, 0) ∈ incidentPorts D (D.owner (e, 0)) :=
    (incidentPorts_mem D _ _).mpr rfl
  have ht1 : (e, 1) ∈ incidentPorts D (D.owner (e, 0)) :=
    (incidentPorts_mem D _ _).mpr he.symm
  have ht1' : (e, 1) ∈ (incidentPorts D (D.owner (e, 0))).erase (e, 0) := by
    rw [(incidentPorts_nodup D (D.owner (e, 0))).erase_eq_filter]
    simp [ht1]
  have hp := (List.perm_cons_erase ht0).trans
    (List.Perm.cons (e, 0) (List.perm_cons_erase ht1'))
  have hr := congrArg (List.map (liftAssignment e h s))
    (deleted_incident_ports D e (D.owner (e, 0)))
  rw [← two_port_erasures e _ (incidentPorts_nodup D (D.owner (e, 0)))] at hr
  have hr' : incidentWord (deleteDiagram D e) (D.owner (e, 0)) s =
      (((incidentPorts D (D.owner (e, 0))).erase (e, 0)).erase (e, 1)).map
        (liftAssignment e h s) := by
    simpa only [List.map_map, Function.comp_def, lift_include, incidentWord] using hr
  change normalized p ((incidentPorts D (D.owner (e, 0))).map (liftAssignment e h s)) f = _
  simpa [lift_at_edge, headAt, ← hr'] using normalized_perm p (hp.map (liftAssignment e h s)) f

theorem loop_input_product_swap {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (he : D.owner (e, 0) = D.owner (e, 1))
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (s : Assignment k) (a b : SpinIndex) :
    (∏ i : Fin arity, normalized (p i) (incidentWord D i (liftAssignment e (a, b) s)) (F i)) =
      ∏ i : Fin arity, normalized (p i) (incidentWord D i (liftAssignment e (b, a) s)) (F i) := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = D.owner (e, 0)
  · subst i
    rw [normalized_loop_word D e he (a, b) s, normalized_loop_word D e he (b, a) s]
    exact normalized_perm _ (List.Perm.swap _ _ _) _
  · have hi' : i ≠ D.owner (e, 1) := by rw [← he]; exact hi
    rw [← deleted_other_word D e i (a, b) s hi hi',
      ← deleted_other_word D e i (b, a) s hi hi']

/-- A literal alternating contraction of two slots of the same symmetric
input vanishes, even before homogeneous degree/admissibility hypotheses. -/
theorem loop_value_zero {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (he : D.owner (e, 0) = D.owner (e, 1))
    (p : Fin arity → ℕ) (F : Fin arity → Poly) : value D p F = 0 := by
  unfold value
  rw [sum_assignments_split e]
  apply Finset.sum_eq_zero
  intro s _
  simp only [Fin.sum_univ_two, edgeWeight_split]
  rw [loop_input_product_swap D e he p F s 1 0]
  norm_num [epsilonUpper, epsilonLower]

theorem self_contraction_zero {arity edges : ℕ} (D : Diagram arity edges)
    (e : Fin edges) (he : D.owner (e, 0) = D.owner (e, 1))
    (p : Fin arity → ℕ) (F : Fin arity → Poly) : value D p F = 0 := by
  cases edges with
  | zero => exact Fin.elim0 e
  | succ k => exact loop_value_zero D e he p F

theorem nonzero_loopFree {arity edges : ℕ} (D : Diagram arity edges)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (h : value D p F ≠ 0) : LoopFree D := by
  intro e he
  exact h (self_contraction_zero D e he p F)

end ProjectiveTwistorEinsteinGerms.ContractionSelfLoop
end
