module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionOutputDegree
public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionSelfLoop

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionGeneralOpening

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionEdgeDeletion ContractionOpeningFormula
open ContractionOpeningFactors ContractionSelfLoop ContractionOutputDegree
open scoped BigOperators

theorem mapped_sum_zero {α : Type*} (L : List α) (S : α → Poly)
    (h : ∀ t ∈ L, S t = 0) : (L.map S).sum = 0 := by
  apply List.sum_eq_zero
  intro z hz
  rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
  exact h t ht

/-- Opening another edge leaves this SAME self-loop in the actual
deleted graph, so the actual opened value vanishes. -/
theorem opened_other_loop_zero {arity edges : ℕ} (D : Diagram arity edges)
    (e : Fin edges) (he : D.owner (e, 0) = D.owner (e, 1))
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly)
    (t : Port edges) (ht : t.1 ≠ e) : openedValue D p F n f t = 0 := by
  cases edges with
  | zero => exact Fin.elim0 e
  | succ k =>
    change value (deleteDiagram D t.1) (Function.update p (D.owner t) n)
      (Function.update F (D.owner t) f) = 0
    cases hj : finSuccEquiv' t.1 e with
    | none => exact False.elim (ht (finSuccEquiv'_eq_none.mp hj))
    | some j =>
      have hje : e = t.1.succAbove j := finSuccEquiv'_eq_some.mp hj
      apply self_contraction_zero (deleteDiagram D t.1) j
      change D.owner (t.1.succAbove j, 0) = D.owner (t.1.succAbove j, 1)
      rw [← hje]
      exact he

theorem opened_loop_sides_eq {arity edges : ℕ} (D : Diagram arity edges)
    (e : Fin edges) (he : D.owner (e, 0) = D.owner (e, 1))
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly) :
    openedValue D p F n f (e, 0) = openedValue D p F n f (e, 1) := by
  cases edges with
  | zero => exact Fin.elim0 e
  | succ k =>
    change value (deleteDiagram D e) (Function.update p (D.owner (e, 0)) n)
        (Function.update F (D.owner (e, 0)) f) =
      value (deleteDiagram D e) (Function.update p (D.owner (e, 1)) n)
        (Function.update F (D.owner (e, 1)) f)
    rw [he]

theorem opened_loop_pair_cancel {arity edges : ℕ} (D : Diagram arity edges)
    (e : Fin edges) (he : D.owner (e, 0) = D.owner (e, 1))
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly) :
    portSign (e, 0) • openedValue D p F n f (e, 0) +
      portSign (e, 1) • openedValue D p F n f (e, 1) = 0 := by
  rw [opened_loop_sides_eq D e he p F n f]
  simp [portSign, orientationSign]

/-- The two self-edge ports cancel as actual deleted values. Every other
port contribution is zero, with no restriction on the number of loops. -/
theorem loop_opening_sum_zero {arity edges : ℕ} (D : Diagram arity edges)
    (e : Fin edges) (he : D.owner (e, 0) = D.owner (e, 1)) (v : Fin arity)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly) :
    ((incidentPorts D v).map (fun t => portSign t • openedValue D p F n f t)).sum = 0 := by
  classical
  let S := fun t : Port edges => portSign t • openedValue D p F n f t
  change ((incidentPorts D v).map S).sum = 0
  by_cases hv : v = D.owner (e, 0)
  · subst v
    have ht0 : (e, 0) ∈ incidentPorts D (D.owner (e, 0)) :=
      (incidentPorts_mem D _ _).mpr rfl
    have ht1 : (e, 1) ∈ incidentPorts D (D.owner (e, 0)) :=
      (incidentPorts_mem D _ _).mpr he.symm
    have ht1' : (e, 1) ∈ (incidentPorts D (D.owner (e, 0))).erase (e, 0) := by
      rw [(incidentPorts_nodup D (D.owner (e, 0))).erase_eq_filter]
      simp [ht1]
    have hp := (List.perm_cons_erase ht0).trans
      (List.Perm.cons (e, 0) (List.perm_cons_erase ht1'))
    have hz : ((((incidentPorts D (D.owner (e, 0))).erase (e, 0)).erase (e, 1)).map S).sum = 0 := by
      cases edges with
      | zero => exact Fin.elim0 e
      | succ k =>
        rw [two_port_erasures e _ (incidentPorts_nodup D (D.owner (e, 0)))]
        apply mapped_sum_zero
        intro t ht
        have hne : t.1 ≠ e := of_decide_eq_true (List.mem_filter.mp ht).2
        exact (congrArg (fun z : Poly => portSign t • z)
          (opened_other_loop_zero D e he p F n f t hne)).trans (smul_zero _)
    rw [(hp.map S).sum_eq]
    simpa only [List.map_cons, List.sum_cons, hz, add_zero] using opened_loop_pair_cancel D e he p F n f
  · apply mapped_sum_zero
    rintro ⟨j, q⟩ ht
    have hne : j ≠ e := by
      intro hj
      subst j
      have ho := (incidentPorts_mem D v (e, q)).mp ht
      fin_cases q
      · exact hv ho.symm
      · exact hv (he.trans ho).symm
    exact (congrArg (fun z : Poly => portSign (j, q) • z)
      (opened_other_loop_zero D e he p F n f (j, q) hne)).trans (smul_zero _)

/-- The source's FIRST opening formula for ALL finite one-spin diagrams,
including self-contractions, empty edges, and all admissible degrees. -/
theorem original_opening {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ)
    (hp : p v = n + 1) (f : Poly) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) :
    contract (fun c => value D p (Function.update F v (lower f c))) =
      (((n + 1 : ℕ) : ℂ))⁻¹ •
        ((incidentPorts D v).map (fun t => portSign t • openedValue D p F n f t)).sum := by
  classical
  by_cases hl : LoopFree D
  · exact original_loopfree_opening D v p F n hp f hl hD hF
  · obtain ⟨e, he⟩ := not_forall.mp hl
    have he' : D.owner (e, 0) = D.owner (e, 1) := not_ne_iff.mp he
    have hz : ∀ c, value D p (Function.update F v (lower f c)) = 0 :=
      fun c => self_contraction_zero D e he' p _
    simp_rw [hz]
    rw [loop_opening_sum_zero D e he' v p F n f]
    simp [contract]

theorem original_second_opening {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ)
    (hp : p v = n + 1) (f : Poly) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) (m : ℕ) (a : SpinIndex) :
    (((m + 1 : ℕ) : ℂ))⁻¹ •
        contract (fun c => pderiv a (value D p (Function.update F v (lower f c)))) =
      ((((m + 2 : ℕ) : ℂ)) / (((m + 1 : ℕ) : ℂ))) •
          upper (m + 1) ((((n + 1 : ℕ) : ℂ))⁻¹ •
            ((incidentPorts D v).map (fun t => portSign t • openedValue D p F n f t)).sum) a -
        (((m + 1 : ℕ) : ℂ))⁻¹ • value D p (Function.update F v (lower f a)) := by
  rw [normalized_opened_derivative, original_opening D v p F n hp f hD hF]

theorem source_degree_second_opening {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ)
    (hp : p v = n + 1) (f : Poly) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) (hN : 0 < outputDegree D p) (a : SpinIndex) :
    ((outputDegree D p : ℂ))⁻¹ •
        contract (fun c => pderiv a (value D p (Function.update F v (lower f c)))) =
      ((((outputDegree D p + 1 : ℕ) : ℂ)) / ((outputDegree D p : ℂ))) •
          upper (outputDegree D p) ((((n + 1 : ℕ) : ℂ))⁻¹ •
            ((incidentPorts D v).map (fun t => portSign t • openedValue D p F n f t)).sum) a -
        ((outputDegree D p : ℂ))⁻¹ • value D p (Function.update F v (lower f a)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  simpa only [hm, Nat.succ_eq_add_one, Nat.add_assoc] using
    original_second_opening D v p F n hp f hD hF m a

end ProjectiveTwistorEinsteinGerms.ContractionGeneralOpening
end
