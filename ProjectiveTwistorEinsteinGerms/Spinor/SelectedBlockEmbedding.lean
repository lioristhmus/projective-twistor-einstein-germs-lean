module

public import ProjectiveTwistorEinsteinGerms.Spinor.JointFixedCrossEdge

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SelectedBlockEmbedding

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ActualContractionTensor BiContractionSeparation
open BiTensorDiagonal BiTensorDifferentiation BiTensorSeparation
open DiagramBlockEmbedding JointDiagramDerivative JointFixedCrossEdge FixedCrossEdge
open OrderedProductSelection
open scoped BigOperators

/-- Additional original input words split over the two disjoint occurrence
blocks. All untouched factors, old edges and ordered incident words remain. -/
theorem jointSelected_prepend {a b e f : ℕ} (D : Diagram b e) (E : Diagram b f)
    (s t : Fin a → ℕ) (p q : Fin b → ℕ) (F : Fin a → BiPoly) (G : Fin b → BiPoly)
    (w z : Fin a → List SpinIndex) (x y : Fin b → List SpinIndex) :
    jointSelected (prepend a D) (prepend a E) (degrees s p) (degrees t q)
        (Fin.append F G) (Fin.append w x) (Fin.append z y) =
      (∏ i : Fin a, selectedLinear (s i) (t i) (w i) (z i) (F i)) *
        jointSelected D E p q G x y := by
  simp only [jointSelected, Fin.prod_univ_add, selectedLinear_apply, incidentWord,
    incident_external, incident_inner, List.map_nil, degrees_external, degrees_inner,
    Fin.append_left, Fin.append_right, List.append_nil]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  exact (mul_smul_comm _ _ _).symm

theorem castAdd_eq_iff {a b : ℕ} (i j : Fin a) :
    Fin.castAdd b i = Fin.castAdd b j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    exact congrArg (fun k : Fin (a + b) => k.val) h
  · intro h
    exact congrArg (Fin.castAdd b) h

theorem pairHeads_split {a b : ℕ} (i : Fin a) (j : Fin b) (x y : SpinIndex) :
    pairHeads (Fin.castAdd b i) (Fin.natAdd a j) x y =
      Fin.append (headAt i x) (headAt j y) := by
  funext k
  refine Fin.addCases (fun v => ?_) (fun v => ?_) k
  · simp only [pairHeads, headAt, Fin.append_left, castAdd_eq_iff,
      ite_eq_right (Ne.symm (external_ne_inner v j))]
  · simp only [pairHeads, headAt, Fin.append_right,
      ite_eq_right (external_ne_inner i v), (inner_injective a b).eq_iff]

theorem nil_split (a b : ℕ) : (fun _ : Fin (a + b) => ([] : List SpinIndex)) =
    Fin.append (fun _ : Fin a => []) (fun _ : Fin b => []) := by
  funext k
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k <;>
    simp only [Fin.append_left, Fin.append_right]

def externalLeft {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i : Fin a) (x : SpinIndex) : BiPoly :=
  ∏ v : Fin a, selectedLinear (s v) (t v) (headAt i x v) [] (F v)

def externalRight {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i : Fin a) (x : SpinIndex) : BiPoly :=
  ∏ v : Fin a, selectedLinear (s v) (t v) [] (headAt i x v) (F v)

theorem selected_cross_left {a b e f : ℕ} (D : Diagram b e) (E : Diagram b f)
    (s t : Fin a → ℕ) (p q : Fin b → ℕ) (F : Fin a → BiPoly) (G : Fin b → BiPoly)
    (i : Fin a) (j : Fin b) (x y : SpinIndex) :
    jointSelected (prepend a D) (prepend a E) (degrees s p) (degrees t q)
        (Fin.append F G) (pairHeads (Fin.castAdd b i) (Fin.natAdd a j) x y) (fun _ => []) =
      externalLeft s t F i x * jointSelected D E p q G (headAt j y) (fun _ => []) := by
  rw [pairHeads_split, nil_split a b, jointSelected_prepend]
  rfl

theorem selected_cross_right {a b e f : ℕ} (D : Diagram b e) (E : Diagram b f)
    (s t : Fin a → ℕ) (p q : Fin b → ℕ) (F : Fin a → BiPoly) (G : Fin b → BiPoly)
    (i : Fin a) (j : Fin b) (x y : SpinIndex) :
    jointSelected (prepend a D) (prepend a E) (degrees s p) (degrees t q)
        (Fin.append F G) (fun _ => []) (pairHeads (Fin.castAdd b i) (Fin.natAdd a j) x y) =
      externalRight s t F i x * jointSelected D E p q G (fun _ => []) (headAt j y) := by
  rw [pairHeads_split, nil_split a b, jointSelected_prepend]
  rfl

end ProjectiveTwistorEinsteinGerms.SelectedBlockEmbedding
end
