module

public import ProjectiveTwistorEinsteinGerms.Spinor.DiagramBlockEmbedding
public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionAddedEdgeValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FixedCrossEdge

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionEdgeAddition ContractionEdgeDeletion
open ContractionAddedEdgeValue ContractionOutputDegree FixedValenceDiagram
open FixedValenceShiftAtoms ActualFirstOpening DiagramBlockEmbedding
open scoped BigOperators

/-- Add the actual edge at FIXED original input valences. Both incident
slots must be free; neither input degree is changed to evade the constraint. -/
theorem fixed_valid {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (v j : Fin n)
    (hjn : j ≠ v) (hv : (incidentPorts D v).length < p v)
    (hj : (incidentPorts D j).length < p j) (hD : Admissible D p) :
    Admissible (addDiagram D v j) p := by
  intro i
  rw [added_incident_count]
  by_cases hi : i = v
  · subst i
    simp only [ite_true, ite_eq_right hjn, add_zero]
    omega
  · by_cases hij : i = j
    · subst i
      simp only [ite_eq_right (Ne.symm hjn), ite_true, zero_add]
      omega
    · simpa only [ite_eq_right (Ne.symm hi), ite_eq_right (Ne.symm hij), zero_add] using hD i

theorem fixed_output {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (v j : Fin n)
    (hjn : j ≠ v) (hv : (incidentPorts D v).length < p v)
    (hj : (incidentPorts D j).length < p j) (hD : Admissible D p) :
    outputDegree (addDiagram D v j) p + 2 = outputDegree D p := by
  have ho := outputDegree_balance D p hD
  have hn := outputDegree_balance (addDiagram D v j) p (fixed_valid D p v j hjn hv hj hD)
  omega

def crossLeft {n : ℕ} {p q : Fin n → ℕ} {N M : ℕ} (A : Atom p q N M)
    (v j : Fin n) (hjn : j ≠ v) (hv : (incidentPorts A.left v).length < p v)
    (hj : (incidentPorts A.left j).length < p j) : Atom p q (N - 2) M where
  leftEdges := A.leftEdges + 1
  rightEdges := A.rightEdges
  left := addDiagram A.left v j
  right := A.right
  left_valid := fixed_valid A.left p v j hjn hv hj A.left_valid
  right_valid := A.right_valid
  left_loopFree := loopFree_add A.left v j A.left_loopFree hjn
  right_loopFree := A.right_loopFree
  left_output := by
    rw [actual_output_rank]
    have hn : outputDegree A.left p = N := by rw [← actual_output_rank, A.left_output]
    have ho := fixed_output A.left p v j hjn hv hj A.left_valid
    rw [hn] at ho
    omega
  right_output := A.right_output

def crossRight {n : ℕ} {p q : Fin n → ℕ} {N M : ℕ} (A : Atom p q N M)
    (v j : Fin n) (hjn : j ≠ v) (hv : (incidentPorts A.right v).length < q v)
    (hj : (incidentPorts A.right j).length < q j) : Atom p q N (M - 2) where
  leftEdges := A.leftEdges
  rightEdges := A.rightEdges + 1
  left := A.left
  right := addDiagram A.right v j
  left_valid := A.left_valid
  right_valid := fixed_valid A.right q v j hjn hv hj A.right_valid
  left_loopFree := A.left_loopFree
  right_loopFree := loopFree_add A.right v j A.right_loopFree hjn
  left_output := A.left_output
  right_output := by
    rw [actual_output_rank]
    have hm : outputDegree A.right q = M := by rw [← actual_output_rank, A.right_output]
    have ho := fixed_output A.right q v j hjn hv hj A.right_valid
    rw [hm] at ho
    omega

theorem external_ne_inner {a b : ℕ} (i : Fin a) (j : Fin b) :
    Fin.natAdd a j ≠ Fin.castAdd b i := by
  intro h
  have hv := congrArg Fin.val h
  change a + j.val = i.val at hv
  omega

/-- Real full two-spin atom: one external slot is joined to one available
inner slot, retaining all old inner edges and ordered port words. -/
def embeddedCrossLeft {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i : Fin a) (j : Fin b) (hi : 0 < s i)
    (hj : (incidentPorts A.left j).length < p j) :
    Atom (degrees s p) (degrees t q) (((∑ i : Fin a, s i) + N) - 2) ((∑ i : Fin a, t i) + M) :=
  crossLeft (embedAtom A s t) (Fin.castAdd b i) (Fin.natAdd a j) (external_ne_inner i j)
    (by simpa only [embedAtom, incident_external, degrees_external, List.length_nil] using hi)
    (by simpa only [embedAtom, incident_inner, degrees_inner] using hj)

def embeddedCrossRight {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i : Fin a) (j : Fin b) (hi : 0 < t i)
    (hj : (incidentPorts A.right j).length < q j) :
    Atom (degrees s p) (degrees t q) ((∑ i : Fin a, s i) + N) (((∑ i : Fin a, t i) + M) - 2) :=
  crossRight (embedAtom A s t) (Fin.castAdd b i) (Fin.natAdd a j) (external_ne_inner i j)
    (by simpa only [embedAtom, incident_external, degrees_external, List.length_nil] using hi)
    (by simpa only [embedAtom, incident_inner, degrees_inner] using hj)

/-- The original one-edge epsilon contraction at fixed degrees. The
auxiliary predecessor p(v)-1 is eliminated by a proved exact update identity. -/
theorem fixed_added_value {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (v j : Fin n) (hjn : j ≠ v) (hv : 0 < p v) :
    value (addDiagram D v j) p F =
      ∑ s : Assignment e, ∑ a : SpinIndex, ∑ b : SpinIndex,
        C (epsilonUpper a b) * edgeWeight s *
          (normalized (p v) (a :: incidentWord D v s) (F v) *
            normalized (p j) (b :: incidentWord D j s) (F j) * pairRemainingProduct D v j p F s) := by
  let q := Function.update p v (p v - 1)
  have hq : q v + 1 = p v := by simp only [q, Function.update_self]; omega
  have he : Function.update q v (q v + 1) = p := by
    funext i
    by_cases hi : i = v
    · subst i; rw [Function.update_self, hq]
    · simp only [q, Function.update_of_ne hi]
  have hF : Function.update F v (F v) = F := by funext i; by_cases hi : i = v <;> simp [hi]
  have h := added_value D q F v j (F v) hjn
  rw [he, hF, hq] at h
  have hjq : q j = p j := Function.update_of_ne hjn _ _
  have hr (s : Assignment e) : pairRemainingProduct D v j q F s = pairRemainingProduct D v j p F s := by
    apply Finset.prod_congr rfl
    intro i hi
    have hiv : i ≠ v := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
    rw [show q i = p i from Function.update_of_ne hiv _ _]
  simpa only [hjq, hr] using h

end ProjectiveTwistorEinsteinGerms.FixedCrossEdge
end
