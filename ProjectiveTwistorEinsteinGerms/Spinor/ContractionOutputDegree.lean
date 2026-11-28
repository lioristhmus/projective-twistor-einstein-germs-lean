module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionOpeningValidity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionOutputDegree

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionEdgeDeletion ContractionOpeningFormula ContractionOpeningValidity
open scoped BigOperators

/-- The actual number of free polynomial slots, input by input. -/
def outputDegree {arity edges : ℕ} (D : Diagram arity edges) (p : Fin arity → ℕ) : ℕ :=
  ∑ i : Fin arity, (p i - (incidentPorts D i).length)

theorem normalized_homogeneous (p : ℕ) (w : List SpinIndex) (f : Poly)
    (hf : f.IsHomogeneous p) (hw : w.length ≤ p) :
    (normalized p w f).IsHomogeneous (p - w.length) := by
  exact (homogeneousSubmodule SpinIndex ℂ (p - w.length)).smul_mem _
    (wordDerivative_homogeneous p w f hf hw)

theorem value_homogeneous {arity edges : ℕ} (D : Diagram arity edges)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) :
    (value D p F).IsHomogeneous (outputDegree D p) := by
  unfold value
  apply IsHomogeneous.sum
  intro s _
  have hp : (∏ i : Fin arity, normalized (p i) (incidentWord D i s) (F i)).IsHomogeneous
      (outputDegree D p) := by
    unfold outputDegree
    apply IsHomogeneous.prod
    intro i _
    simpa only [incidentWord_length] using
      normalized_homogeneous (p i) (incidentWord D i s) (F i) (hF i) (by
        rw [incidentWord_length]
        exact hD i)
  have he : (edgeWeight s).IsHomogeneous 0 := isHomogeneous_C _ _
  simpa only [zero_add] using he.mul hp

theorem lower_value_homogeneous {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ)
    (hp : p v = n + 1) (f : Poly) (hf : f.IsHomogeneous n) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) (c : SpinIndex) :
    (value D p (Function.update F v (lower f c))).IsHomogeneous (outputDegree D p) :=
  value_homogeneous D p _ hD (original_replacement_homogeneous p F v n hp f hF hf c)

theorem sum_owner_filter_lengths {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (owner : α → ι) (L : List α) :
    (∑ i : ι, (L.filter (fun t => decide (owner t = i))).length) = L.length := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have hh : ∀ i : ι, ((t :: L).filter (fun u => decide (owner u = i))).length =
        (if owner t = i then 1 else 0) + (L.filter (fun u => decide (owner u = i))).length := by
      intro i
      by_cases hi : owner t = i <;> simp [hi, Nat.add_comm]
    simp_rw [hh]
    rw [Finset.sum_add_distrib, ih]
    simp [Nat.add_comm]

theorem incident_port_count {arity edges : ℕ} (D : Diagram arity edges) :
    (∑ i : Fin arity, (incidentPorts D i).length) = 2 * edges := by
  unfold incidentPorts
  rw [sum_owner_filter_lengths]
  have ht : D.portOrder.toFinset = Finset.univ := by
    ext t
    simp [D.portOrder_complete t]
  calc
    _ = D.portOrder.toFinset.card := (List.toFinset_card_of_nodup D.portOrder_nodup).symm
    _ = Fintype.card (Port edges) := by rw [ht]; rfl
    _ = 2 * edges := by simp [Port, Nat.mul_comm]

theorem outputDegree_balance {arity edges : ℕ} (D : Diagram arity edges)
    (p : Fin arity → ℕ) (hD : Admissible D p) :
    outputDegree D p + 2 * edges = ∑ i : Fin arity, p i := by
  rw [← incident_port_count D, outputDegree, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.sub_add_cancel (hD i)

theorem outputDegree_eq_total_sub {arity edges : ℕ} (D : Diagram arity edges)
    (p : Fin arity → ℕ) (hD : Admissible D p) :
    outputDegree D p = (∑ i : Fin arity, p i) - 2 * edges := by
  have h := outputDegree_balance D p hD
  omega

theorem sum_updated_degree {arity : ℕ} (p : Fin arity → ℕ) (v : Fin arity) (n : ℕ)
    (hp : p v = n + 1) :
    (∑ i : Fin arity, (Function.update p v n) i) + 1 = ∑ i : Fin arity, p i := by
  have hh : ∀ i : Fin arity, (Function.update p v n) i + (if i = v then 1 else 0) = p i := by
    intro i
    by_cases hi : i = v <;> simp [Function.update, hi, hp]
  have hs := congrArg (fun F : Fin arity → ℕ => ∑ i : Fin arity, F i) (funext hh)
  simpa [Finset.sum_add_distrib] using hs

theorem deleted_output_degree {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (n : ℕ)
    (hp : p (D.owner (e, q)) = n + 1) (hD : Admissible D p)
    (he : D.owner (e, 0) ≠ D.owner (e, 1)) :
    outputDegree (deleteDiagram D e) (Function.update p (D.owner (e, q)) n) =
      outputDegree D p + 1 := by
  have hb := outputDegree_balance D p hD
  have hn := outputDegree_balance (deleteDiagram D e) _ (deleted_admissible D e q p n hp hD he)
  have hs := sum_updated_degree p (D.owner (e, q)) n hp
  omega

theorem opened_value_homogeneous {arity k : ℕ} (D : Diagram arity (k + 1))
    (e : Fin (k + 1)) (q : SpinIndex) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ)
    (hp : p (D.owner (e, q)) = n + 1) (hD : Admissible D p)
    (he : D.owner (e, 0) ≠ D.owner (e, 1)) (hF : ∀ i, (F i).IsHomogeneous (p i))
    (f : Poly) (hf : f.IsHomogeneous n) :
    (openedValue D p F n f (e, q)).IsHomogeneous (outputDegree D p + 1) := by
  have h := value_homogeneous (deleteDiagram D e) _ _ (deleted_admissible D e q p n hp hD he)
    (homogeneous_update p F (D.owner (e, q)) n f hF hf)
  rw [deleted_output_degree D e q p n hp hD he] at h
  exact h

theorem contract_homogeneous (N : ℕ) (T : FreePoly)
    (hT : ∀ c, (T c).IsHomogeneous N) : (contract T).IsHomogeneous (N + 1) := by
  unfold contract
  simpa only [Nat.one_add] using
    ((isHomogeneous_X ℂ (0 : SpinIndex)).mul (hT 0)).add
      ((isHomogeneous_X ℂ (1 : SpinIndex)).mul (hT 1))

/-- N is the proved degree of the actual original replacement diagram,
not an independent normalization parameter. -/
theorem source_degree_second_opening {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ)
    (hp : p v = n + 1) (f : Poly) (hLoop : LoopFree D) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) (hN : 0 < outputDegree D p) (a : SpinIndex) :
    ((outputDegree D p : ℂ))⁻¹ •
        contract (fun c => pderiv a (value D p (Function.update F v (lower f c)))) =
      ((((outputDegree D p + 1 : ℕ) : ℂ)) / ((outputDegree D p : ℂ))) •
          upper (outputDegree D p) ((((n + 1 : ℕ) : ℂ))⁻¹ •
            ((incidentPorts D v).map (fun t => portSign t • openedValue D p F n f t)).sum) a -
        ((outputDegree D p : ℂ))⁻¹ • value D p (Function.update F v (lower f a)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  simpa only [hm, Nat.succ_eq_add_one, Nat.add_assoc] using
    original_loopfree_second_opening D v p F n hp f hLoop hD hF m a

end ProjectiveTwistorEinsteinGerms.ContractionOutputDegree
end
