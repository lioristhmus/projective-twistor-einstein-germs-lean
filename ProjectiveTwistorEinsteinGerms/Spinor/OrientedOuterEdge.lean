module

public import ProjectiveTwistorEinsteinGerms.Spinor.DiagramOrderCanonical

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrientedOuterEdge

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open NormalizedContractionDiagram ActualContractionTensor BiTensorDiagonal BiContractionSeparation
open JointDiagramDerivative JointFixedCrossEdge SpecifiedCrossEdgeInsertion ContractionEdgeAddition
open scoped BigOperators

theorem pairHeads_swap {n : ℕ} (i j : Fin n) (hji : j ≠ i) (x y : SpinIndex) :
    pairHeads i j x y = pairHeads j i y x := by
  funext k
  by_cases hki : k = i
  · subst k
    simp only [pairHeads, ite_true, ite_eq_right (Ne.symm hji)]
  · by_cases hkj : k = j
    · subst k
      simp only [pairHeads, ite_true, ite_eq_right hji]
    · simp only [pairHeads, ite_eq_right hki, ite_eq_right hkj]

theorem epsilon_swap (x y : SpinIndex) : epsilonUpper y x = -epsilonUpper x y := by
  fin_cases x <;> fin_cases y <;> simp [epsilonUpper, epsilonLower]

/-- Reversing the actual oriented one-edge contraction contributes
exactly a minus sign, on arbitrary full original mixed inputs. -/
theorem reverse_left {n : ℕ} (p q : Fin n → ℕ) (U : ∀ k, MixedInput ℂ (p k) (q k))
    (i j : Fin n) (hji : j ≠ i) (hi : 0 < p i) (hj : 0 < p j) :
    jointValue (addDiagram (empty n) j i) (empty n) p q
        (fun k => jointDiagonal (p k) (q k) (U k)) =
      -jointValue (addDiagram (empty n) i j) (empty n) p q
        (fun k => jointDiagonal (p k) (q k) (U k)) := by
  rw [fixed_left_actual _ _ _ _ U j i (Ne.symm hji) hj,
    fixed_left_actual _ _ _ _ U i j hji hi]
  simp_rw [pairHeads_swap j i (Ne.symm hji)]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [epsilon_swap x y, neg_smul]

theorem reverse_right {n : ℕ} (p q : Fin n → ℕ) (U : ∀ k, MixedInput ℂ (p k) (q k))
    (i j : Fin n) (hji : j ≠ i) (hi : 0 < q i) (hj : 0 < q j) :
    jointValue (empty n) (addDiagram (empty n) j i) p q
        (fun k => jointDiagonal (p k) (q k) (U k)) =
      -jointValue (empty n) (addDiagram (empty n) i j) p q
        (fun k => jointDiagonal (p k) (q k) (U k)) := by
  rw [fixed_right_actual _ _ _ _ U j i (Ne.symm hji) hj,
    fixed_right_actual _ _ _ _ U i j hji hi]
  simp_rw [pairHeads_swap j i (Ne.symm hji)]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [epsilon_swap x y, neg_smul]

theorem coefficientMass_neg {τ : Type*} (c : τ →₀ ℂ) :
    FiniteAtomicMass.coefficientMass (-c) = FiniteAtomicMass.coefficientMass c := by
  simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using
    FiniteAtomicMass.coefficientMass_smul (-1 : ℂ) c

end ProjectiveTwistorEinsteinGerms.OrientedOuterEdge
end
