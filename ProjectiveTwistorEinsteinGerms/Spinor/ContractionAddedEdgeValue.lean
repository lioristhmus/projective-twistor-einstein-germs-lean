module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionEdgeAddition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionAddedEdgeValue

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionEdgeDeletion ContractionEdgeAddition
open scoped BigOperators

def pairRemainingProduct {n e : ℕ} (D : Diagram n e) (v j : Fin n)
    (p : Fin n → ℕ) (F : Fin n → Poly) (s : Assignment e) : Poly :=
  ∏ i ∈ (Finset.univ.erase v).erase j, normalized (p i) (incidentWord D i s) (F i)

theorem pair_product {n : ℕ} (v j : Fin n) (hjn : j ≠ v) (H : Fin n → Poly) :
    (∏ i : Fin n, H i) = H v * H j * ∏ i ∈ (Finset.univ.erase v).erase j, H i := by
  rw [← Finset.prod_erase_mul Finset.univ H (Finset.mem_univ v)]
  rw [← Finset.prod_erase_mul (Finset.univ.erase v) H (Finset.mem_erase.mpr ⟨hjn, Finset.mem_univ j⟩)]
  ring

theorem remainingProduct_pair {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (v j : Fin n) (G : Poly) (hjn : j ≠ v) (s : Assignment e) :
    remainingProduct D j p (Function.update F v G) s =
      normalized (p v) (incidentWord D v s) G * pairRemainingProduct D v j p F s := by
  have hrest : (∏ i ∈ (Finset.univ.erase j).erase v,
      normalized (p i) (incidentWord D i s) (Function.update F v G i)) =
      pairRemainingProduct D v j p F s := by
    rw [Finset.erase_right_comm]
    apply Finset.prod_congr rfl
    intro i hi
    have hiv : i ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
    rw [Function.update_of_ne hiv]
  unfold remainingProduct
  rw [← Finset.prod_erase_mul (Finset.univ.erase j)
    (fun i => normalized (p i) (incidentWord D i s) (Function.update F v G i))
    (Finset.mem_erase.mpr ⟨Ne.symm hjn, Finset.mem_univ v⟩)]
  rw [hrest, Function.update_self]
  ring

theorem selected_product_added {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (v j : Fin n) (g : Poly) (hjn : j ≠ v)
    (h : SpinIndex × SpinIndex) (s : Assignment e) :
    (∏ i : Fin n, normalized (Function.update p v (p v + 1) i)
      (incidentWord (addDiagram D v j) i (liftAssignment (0 : Fin (e + 1)) h s))
      (Function.update F v g i)) =
      normalized (p v + 1) (h.1 :: incidentWord D v s) g *
        normalized (p j) (h.2 :: incidentWord D j s) (F j) * pairRemainingProduct D v j p F s := by
  let H := fun i : Fin n => normalized (Function.update p v (p v + 1) i)
    (incidentWord (addDiagram D v j) i (liftAssignment (0 : Fin (e + 1)) h s))
    (Function.update F v g i)
  have hvw : incidentWord (addDiagram D v j) v (liftAssignment (0 : Fin (e + 1)) h s) =
      h.1 :: incidentWord D v s := by simpa [hjn] using added_incident_word D v j v h s
  have hjw : incidentWord (addDiagram D v j) j (liftAssignment (0 : Fin (e + 1)) h s) =
      h.2 :: incidentWord D j s := by simpa [Ne.symm hjn] using added_incident_word D v j j h s
  have hV : H v = normalized (p v + 1) (h.1 :: incidentWord D v s) g := by
    simp only [H, Function.update_self, hvw]
  have hJ : H j = normalized (p j) (h.2 :: incidentWord D j s) (F j) := by
    simp only [H, Function.update_of_ne hjn, hjw]
  have hrest : (∏ i ∈ (Finset.univ.erase v).erase j, H i) = pairRemainingProduct D v j p F s := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hiv : i ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
    have hwi : incidentWord (addDiagram D v j) i (liftAssignment (0 : Fin (e + 1)) h s) =
        incidentWord D i s := by
      simpa only [ite_eq_right (Ne.symm hiv), ite_eq_right (Ne.symm hij), List.nil_append] using
        added_incident_word D v j i h s
    simp only [H, Function.update_of_ne hiv, hwi]
  change (∏ i : Fin n, H i) = _
  rw [pair_product v j hjn H, hV, hJ, hrest]

/-- The value of the SAME added-edge diagram, with its ORIGINAL epsilon,
assignment weights, old port words and the two new normalized slots. -/
theorem added_value {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (v j : Fin n) (g : Poly) (hjn : j ≠ v) :
    value (addDiagram D v j) (Function.update p v (p v + 1)) (Function.update F v g) =
      ∑ s : Assignment e, ∑ a : SpinIndex, ∑ b : SpinIndex,
        C (epsilonUpper a b) * edgeWeight s *
          (normalized (p v + 1) (a :: incidentWord D v s) g *
            normalized (p j) (b :: incidentWord D j s) (F j) * pairRemainingProduct D v j p F s) := by
  rw [value, sum_assignments_split (0 : Fin (e + 1))]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [edgeWeight_split, selected_product_added D p F v j g hjn (a, b) s]

theorem added_value_curl {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (v j : Fin n) (g : Poly) (hjn : j ≠ v) :
    value (addDiagram D v j) (Function.update p v (p v + 1)) (Function.update F v g) =
      ∑ s : Assignment e, edgeWeight s * pairRemainingProduct D v j p F s *
        (normalized (p v + 1) (1 :: incidentWord D v s) g *
          normalized (p j) (0 :: incidentWord D j s) (F j) -
        normalized (p v + 1) (0 :: incidentWord D v s) g *
          normalized (p j) (1 :: incidentWord D j s) (F j)) := by
  rw [added_value D p F v j g hjn]
  apply Finset.sum_congr rfl
  intro s _
  simp [Fin.sum_univ_two, epsilonUpper, epsilonLower]
  ring

end ProjectiveTwistorEinsteinGerms.ContractionAddedEdgeValue
end
