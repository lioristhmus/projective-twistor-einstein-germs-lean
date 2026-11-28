module

public import ProjectiveTwistorEinsteinGerms.Spinor.NormalizedLowerProduct

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedContractionDiagram

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open scoped BigOperators

abbrev Port (edges : ℕ) := Fin edges × SpinIndex
abbrev Assignment (edges : ℕ) := Port edges → SpinIndex

/-- Ordered vertices are the original inputs. Each oriented edge has two
ports, and their explicit order selects the incident derivative words.
Every port occurs exactly once. Input degrees remain external data. -/
structure Diagram (arity edges : ℕ) where
  owner : Port edges → Fin arity
  portOrder : List (Port edges)
  portOrder_nodup : portOrder.Nodup
  portOrder_complete : ∀ t, t ∈ portOrder

def incidentPorts {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity) : List (Port edges) :=
  D.portOrder.filter (fun t => decide (D.owner t = v))

def incidentWord {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity)
    (s : Assignment edges) : List SpinIndex := (incidentPorts D v).map s

def Admissible {arity edges : ℕ} (D : Diagram arity edges) (p : Fin arity → ℕ) : Prop :=
  ∀ v, (incidentPorts D v).length ≤ p v

def LoopFree {arity edges : ℕ} (D : Diagram arity edges) : Prop :=
  ∀ e, D.owner (e, 0) ≠ D.owner (e, 1)

theorem incidentPorts_mem {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity)
    (t : Port edges) : t ∈ incidentPorts D v ↔ D.owner t = v := by
  simp [incidentPorts, D.portOrder_complete]

theorem incidentPorts_nodup {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity) :
    (incidentPorts D v).Nodup := D.portOrder_nodup.filter _

theorem incidentWord_length {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity)
    (s : Assignment edges) : (incidentWord D v s).length = (incidentPorts D v).length := by
  simp only [incidentWord, List.length_map]

theorem selected_normalizations_nonzero {arity edges : ℕ} (D : Diagram arity edges)
    (p : Fin arity → ℕ) (hD : Admissible D p) (v : Fin arity) (s : Assignment edges) :
    (((p v).descFactorial (incidentWord D v s).length : ℕ) : ℂ) ≠ 0 := by
  apply normalization_ne_zero
  rw [incidentWord_length]
  exact hD v

/-- Literal alternating contraction coefficients, in the source basis. -/
def edgeWeight {edges : ℕ} (s : Assignment edges) : Poly :=
  C (∏ e : Fin edges, epsilonUpper (s (e, 0)) (s (e, 1)))

def remainingProduct {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (s : Assignment edges) : Poly :=
  ∏ i ∈ Finset.univ.erase v, normalized (p i) (incidentWord D i s) (F i)

/-- Literal polynomial contraction formula. Its bridge to the full ordered
tensor readout and Hermitian norm is a separate gate. -/
def value {arity edges : ℕ} (D : Diagram arity edges) (p : Fin arity → ℕ)
    (F : Fin arity → Poly) : Poly :=
  ∑ s : Assignment edges, edgeWeight s *
    ∏ i : Fin arity, normalized (p i) (incidentWord D i s) (F i)

def focusedValue {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (T : List SpinIndex → Poly) : Poly :=
  ∑ s : Assignment edges, (edgeWeight s * remainingProduct D v p F s) * T (incidentWord D v s)

theorem value_eq_focused {arity edges : ℕ} (D : Diagram arity edges)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (v : Fin arity) :
    value D p F = focusedValue D v p F (fun w => normalized (p v) w (F v)) := by
  apply Finset.sum_congr rfl
  intro s _
  unfold remainingProduct
  rw [mul_assoc]
  congr 1
  exact (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ v)).symm

theorem remainingProduct_update {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (g : Poly) (s : Assignment edges) :
    remainingProduct D v p (Function.update F v g) s = remainingProduct D v p F s := by
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i ≠ v := (Finset.mem_erase.mp hi).1
  simp [Function.update, hne]

theorem value_update_eq_focused {arity edges : ℕ} (D : Diagram arity edges)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (v : Fin arity) (g : Poly) :
    value D p (Function.update F v g) =
      focusedValue D v p F (fun w => normalized (p v) w g) := by
  rw [value_eq_focused D p (Function.update F v g) v]
  unfold focusedValue
  simp only [remainingProduct_update]
  simp [Function.update]

theorem contract_finite_sum {ι : Type*} [Fintype ι] (T : ι → FreePoly) :
    contract (fun c => ∑ i, T i c) = ∑ i, contract (T i) := by
  simp only [contract, Finset.mul_sum, Finset.sum_add_distrib]

theorem contract_mul_left (A : Poly) (T : FreePoly) :
    contract (fun c => A * T c) = A * contract T := by
  unfold contract
  ring

theorem weighted_word_contraction {ι : Type*} [Fintype ι] (n : ℕ)
    (w : ι → List SpinIndex) (A : ι → Poly) (f : Poly) :
    contract (fun c => ∑ i, A i * normalized (n + 1) (w i) (lower f c)) =
      (((n + 1 : ℕ) : ℂ))⁻¹ •
        contract (fun c => ∑ i, A i * normalizedOpening n (w i) f c) := by
  rw [contract_finite_sum, contract_finite_sum]
  simp only [contract_mul_left, contract_normalized_lower, mul_smul_comm, Finset.smul_sum]

def lowerValue {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly) (c : SpinIndex) : Poly :=
  focusedValue D v p F (fun w => normalized (n + 1) w (lower f c))

/-- The word-erasure expansion inside the actual finite contraction sum.
Reindexing these terms as deleted-edge diagrams is the next combinatorial bridge. -/
def rawOpenedValue {arity edges : ℕ} (D : Diagram arity edges) (v : Fin arity)
    (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly) (c : SpinIndex) : Poly :=
  focusedValue D v p F (fun w => normalizedOpening n w f c)

theorem lowerValue_is_original_replacement {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly)
    (n : ℕ) (hp : p v = n + 1) (f : Poly) (c : SpinIndex) :
    lowerValue D v p F n f c = value D p (Function.update F v (lower f c)) := by
  rw [value_update_eq_focused, hp]
  rfl

theorem diagram_lower_contraction {arity edges : ℕ} (D : Diagram arity edges)
    (v : Fin arity) (p : Fin arity → ℕ) (F : Fin arity → Poly) (n : ℕ) (f : Poly) :
    contract (lowerValue D v p F n f) =
      (((n + 1 : ℕ) : ℂ))⁻¹ • contract (rawOpenedValue D v p F n f) :=
  weighted_word_contraction n (incidentWord D v)
    (fun s => edgeWeight s * remainingProduct D v p F s) f

def edgeKernel (distinguishedAtLeft : Bool) (a b : SpinIndex) : ℂ :=
  if distinguishedAtLeft then epsilonUpper a b else epsilonUpper b a

def orientationSign (distinguishedAtLeft : Bool) : ℂ :=
  if distinguishedAtLeft then -1 else 1

theorem edge_pair (left : Bool) (b c : SpinIndex) :
    (∑ a : SpinIndex, edgeKernel left a b * epsilonLower a c) =
      orientationSign left * (if b = c then 1 else 0) := by
  cases left
  · simpa [edgeKernel, orientationSign] using
      alternating_pair_forward b c
  · by_cases hbc : b = c <;>
      simpa [edgeKernel, orientationSign, hbc] using alternating_pair_reverse b c

/-- One actual marked edge, conditional on all other edge assignments.
The spectator contains exactly the remaining vertices and edge weights. -/
def markedEdgeTerm (left : Bool) (n m : ℕ) (wf wg : List SpinIndex)
    (f g spectator : Poly) (c : SpinIndex) : Poly :=
  (((n + 1 : ℕ) : ℂ))⁻¹ •
    ∑ b : SpinIndex, ∑ a : SpinIndex,
      (edgeKernel left a b * epsilonLower a c) •
        ((spectator * normalized n wf f) * normalized m (b :: wg) g)

theorem markedEdgeTerm_pair (left : Bool) (n m : ℕ) (wf wg : List SpinIndex)
    (f g spectator : Poly) (c : SpinIndex) :
    markedEdgeTerm left n m wf wg f g spectator c =
      (((n + 1 : ℕ) : ℂ))⁻¹ • (orientationSign left •
        ((spectator * normalized n wf f) * normalized m (c :: wg) g)) := by
  unfold markedEdgeTerm
  apply congrArg (fun P : Poly => (((n + 1 : ℕ) : ℂ))⁻¹ • P)
  simp only [← Finset.sum_smul, edge_pair]
  simp [mul_ite]

/-- Each opened incident edge has precisely sign/p. No partner degree is
left over, and arbitrary spectator diagrams are preserved multiplicatively. -/
theorem marked_edge_opening (left : Bool) (n m : ℕ) (wf wg : List SpinIndex)
    (f g spectator : Poly) (hg : g.IsHomogeneous m) (hw : wg.length < m) :
    contract (markedEdgeTerm left n m wf wg f g spectator) =
      orientationSign left • ((((n + 1 : ℕ) : ℂ))⁻¹ •
        ((spectator * normalized n wf f) * normalized m wg g)) := by
  have he : markedEdgeTerm left n m wf wg f g spectator =
      fun c => (((n + 1 : ℕ) : ℂ))⁻¹ • (orientationSign left •
        ((spectator * normalized n wf f) * normalized m (c :: wg) g)) := by
    funext c
    exact markedEdgeTerm_pair left n m wf wg f g spectator c
  rw [he, contract_smul, contract_smul, contract_mul_left,
    released_partner_cancel m wg g hg hw, smul_comm]

end ProjectiveTwistorEinsteinGerms.NormalizedContractionDiagram
end
