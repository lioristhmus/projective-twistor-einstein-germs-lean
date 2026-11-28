module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualDiagramMultilinear
public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionOutputDegree
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FixedValenceDiagram

open FixedTangent Spinor FiniteTensorProduct NormalizedContractionDiagram
open ActualContractionTensor ActualDiagramMultilinear FullTensorHermitianNorm
open ContractionOutputDegree
open scoped BigOperators

def castLinear {n m n' m' : ℕ} (hn : n = n') (hm : m = m') :
    MixedInput ℂ n m →ₗ[ℂ] MixedInput ℂ n' m' := by
  cases hn
  cases hm
  exact LinearMap.id

theorem castLinear_apply {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (U : MixedInput ℂ n m) : castLinear hn hm U = castTensor hn hm U := by
  cases hn
  cases hm
  rfl

theorem fullNorm_cast {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (U : MixedInput ℂ n m) : fullNorm n' m' (castTensor hn hm U) = fullNorm n m U := by
  cases hn
  cases hm
  rfl

abbrev CoefficientMap {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) :=
  MultilinearMap ℂ (fun i : Fin a => MixedInput ℂ (p i) (q i)) (MixedInput ℂ n m)

/-- Bare atoms of the original ordered inputs and specified output valences.
The source excludes contractions joining two slots of the same symmetric input.
No arbitrary edge bound or alternate tensor normalization is imposed. -/
structure Atom {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) where
  leftEdges : ℕ
  rightEdges : ℕ
  left : Diagram a leftEdges
  right : Diagram a rightEdges
  left_valid : Admissible left p
  right_valid : Admissible right q
  left_loopFree : LoopFree left
  right_loopFree : LoopFree right
  left_output : rankSum (residual left p) (List.finRange a) = n
  right_output : rankSum (residual right q) (List.finRange a) = m

def atomMap {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) :
    CoefficientMap p q n m :=
  (castLinear A.left_output A.right_output).compMultilinearMap
    (diagramMap A.left A.right p q A.left_valid A.right_valid)

theorem atomMap_apply {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    atomMap A U = castTensor A.left_output A.right_output (diagram A.left A.right p q U) := by
  exact castLinear_apply A.left_output A.right_output _

theorem atomMap_norm_le {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    fullNorm n m (atomMap A U) ≤
      (2 : ℝ) ^ (((A.leftEdges + A.rightEdges : ℕ) : ℝ) / 2) *
        ∏ i : Fin a, fullNorm (p i) (q i) (U i) := by
  rw [atomMap_apply, fullNorm_cast]
  exact DiagramContractionNorm.diagram_norm_le A.left A.right p q U A.left_valid A.right_valid

private theorem rankSum_list {ι : Type*} (p : ι → ℕ) (L : List ι) :
    rankSum p L = (L.map p).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change p i + rankSum p L = p i + (L.map p).sum
    rw [ih]

private theorem output_rank {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ) :
    rankSum (residual D p) (List.finRange a) = outputDegree D p := by
  rw [rankSum_list, ← Fin.sum_univ_def]
  rfl

theorem valence_balance {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) :
    n + m + 2 * (A.leftEdges + A.rightEdges) =
      (∑ i : Fin a, p i) + ∑ i : Fin a, q i := by
  have hL := outputDegree_balance A.left p A.left_valid
  have hR := outputDegree_balance A.right q A.right_valid
  rw [← output_rank, A.left_output] at hL
  rw [← output_rank, A.right_output] at hR
  omega

theorem total_edges_eq {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) :
    A.leftEdges + A.rightEdges =
      ((∑ i : Fin a, p i) + (∑ i : Fin a, q i) - (n + m)) / 2 := by
  have h := valence_balance A
  omega

def synthesis {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) :
    (Atom p q n m →₀ ℂ) →ₗ[ℂ] CoefficientMap p q n m :=
  Finsupp.linearCombination ℂ atomMap

/-- Ambient span of the permitted actual atoms. Membership of the original
Q recursion will be proved separately; it is not assumed in the atom data. -/
def diagramSpan {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) :
    Submodule ℂ (CoefficientMap p q n m) := Submodule.span ℂ (Set.range atomMap)

theorem range_synthesis {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ) :
    LinearMap.range (synthesis p q n m) = diagramSpan p q n m :=
  Finsupp.range_linearCombination ℂ (v := atomMap)

theorem mem_diagramSpan_iff {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ)
    (B : CoefficientMap p q n m) :
    B ∈ diagramSpan p q n m ↔ ∃ c : Atom p q n m →₀ ℂ, synthesis p q n m c = B := by
  rw [← range_synthesis, LinearMap.mem_range]

theorem synthesis_single {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (c : ℂ) :
    synthesis p q n m (Finsupp.single A c) = c • atomMap A :=
  Finsupp.linearCombination_single ℂ (v := atomMap) c A

theorem synthesis_apply {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ)
    (c : Atom p q n m →₀ ℂ) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    synthesis p q n m c U = ∑ A ∈ c.support, c A • atomMap A U := by
  classical
  simp only [synthesis, Finsupp.linearCombination_apply, Finsupp.sum, sum_apply, smul_apply]

end ProjectiveTwistorEinsteinGerms.FixedValenceDiagram
end
