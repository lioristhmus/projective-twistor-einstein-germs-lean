module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorSeparation
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualContractionTensor
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiContractionSeparation

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal BiTensorDifferentiation
open NormalizedContractionDiagram ActualContractionTensor BiTensorSeparation
open scoped BigOperators

def selectedLinear (n m : ℕ) (w z : List SpinIndex) : BiPoly →ₗ[ℂ] BiPoly :=
  (leftNormalized n w).comp (rightNormalizedLinear m z)

theorem selectedLinear_apply (n m : ℕ) (w z : List SpinIndex) (P : BiPoly) :
    selectedLinear n m w z P = leftNormalized n w (rightNormalized m z P) := by
  change leftNormalized n w (rightNormalizedLinear m z P) = _
  rw [rightNormalizedLinear_apply]

theorem selected_sum {ι : Type*} [Fintype ι] (n m : ℕ) (w z : List SpinIndex) (F : ι → BiPoly) :
    leftNormalized n w (rightNormalized m z (∑ k, F k)) =
      ∑ k, leftNormalized n w (rightNormalized m z (F k)) := by
  simpa only [selectedLinear_apply] using map_sum (selectedLinear n m w z) F Finset.univ

def jointValue {a e f : ℕ} (D : Diagram a e) (E : Diagram a f) (p q : Fin a → ℕ)
    (F : Fin a → BiPoly) : BiPoly :=
  ∑ s : Assignment e, ∑ t : Assignment f, (alternatingWeight s * alternatingWeight t) •
    ∏ v : Fin a, leftNormalized (p v) (incidentWord D v s)
      (rightNormalized (q v) (incidentWord E v t) (F v))

theorem jointValue_actual {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v)) :
    jointValue D E p q (fun v => jointDiagonal (p v) (q v) (U v)) = polynomialDiagram D E p q U := by
  unfold jointValue polynomialDiagram
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (fun P : BiPoly => (alternatingWeight s * alternatingWeight t) • P)
  exact Fin.prod_univ_def (fun v => leftNormalized (p v) (incidentWord D v s)
    (rightNormalized (q v) (incidentWord E v t) (jointDiagonal (p v) (q v) (U v))))

theorem value_as_smul {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ) (F : Fin a → Poly) :
    value D p F = ∑ s : Assignment e, alternatingWeight s •
      ∏ v : Fin a, normalized (p v) (incidentWord D v s) (F v) := by
  unfold value edgeWeight alternatingWeight
  apply Finset.sum_congr rfl
  intro s _
  exact C_mul'

theorem jointValue_separate {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (A B : Fin a → Poly) :
    jointValue D E p q (fun v => separate (A v) (B v)) = separate (value D p A) (value E q B) := by
  simp only [jointValue, bothNormalized_separate, value_as_smul,
    separate_sum_left, separate_sum_right, separate_smul, separate_prod]
  rw [Finset.sum_comm]

theorem jointValue_sum_inputs {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) {κ : Fin a → Type*} [∀ v, Fintype (κ v)] (F : ∀ v, κ v → BiPoly) :
    jointValue D E p q (fun v => ∑ k, F v k) =
      ∑ r : ∀ v, κ v, jointValue D E p q (fun v => F v (r v)) := by
  calc
    _ = ∑ s : Assignment e, ∑ t : Assignment f, ∑ r : ∀ v, κ v,
        (alternatingWeight s * alternatingWeight t) • ∏ v : Fin a,
          leftNormalized (p v) (incidentWord D v s)
            (rightNormalized (q v) (incidentWord E v t) (F v (r v))) := by
      unfold jointValue
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      have hp : (∏ v : Fin a, leftNormalized (p v) (incidentWord D v s)
          (rightNormalized (q v) (incidentWord E v t) (∑ k, F v k))) =
          ∏ v : Fin a, ∑ k, leftNormalized (p v) (incidentWord D v s)
            (rightNormalized (q v) (incidentWord E v t) (F v k)) := by
        apply Finset.prod_congr rfl
        intro v _
        exact selected_sum (p v) (q v) (incidentWord D v s) (incidentWord E v t) (F v)
      rw [hp, Fintype.prod_sum, Finset.smul_sum]
    _ = ∑ s : Assignment e, ∑ r : ∀ v, κ v, ∑ t : Assignment f,
        (alternatingWeight s * alternatingWeight t) • ∏ v : Fin a,
          leftNormalized (p v) (incidentWord D v s)
            (rightNormalized (q v) (incidentWord E v t) (F v (r v))) := by
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_comm
    _ = ∑ r : ∀ v, κ v, ∑ s : Assignment e, ∑ t : Assignment f,
        (alternatingWeight s * alternatingWeight t) • ∏ v : Fin a,
          leftNormalized (p v) (incidentWord D v s)
            (rightNormalized (q v) (incidentWord E v t) (F v (r v))) := Finset.sum_comm
    _ = _ := rfl

theorem jointValue_expansion {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) {κ : Fin a → Type*} [∀ v, Fintype (κ v)] (A B : ∀ v, κ v → Poly) :
    jointValue D E p q (fun v => ∑ k, separate (A v k) (B v k)) =
      ∑ r : ∀ v, κ v, separate (value D p (fun v => A v (r v))) (value E q (fun v => B v (r v))) := by
  rw [jointValue_sum_inputs]
  apply Finset.sum_congr rfl
  intro r _
  exact jointValue_separate D E p q _ _

/-- Full ordered expansion of the ORIGINAL arbitrary mixed inputs into
two one-spin diagram values. No pure-tensor hypothesis is introduced. -/
theorem polynomialDiagram_expansion {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v)) :
    polynomialDiagram D E p q U =
      ∑ r : ∀ v : Fin a, Fin (q v) → SpinIndex,
        separate (value D p (fun v => diagonal (p v) (leftComponents (p v) (q v) (U v) (r v))))
          (value E q (fun v => monomial (slotExponent (q v) (r v)) 1)) := by
  calc
    _ = jointValue D E p q (fun v => jointDiagonal (p v) (q v) (U v)) :=
      (jointValue_actual D E p q U).symm
    _ = jointValue D E p q (fun v => ∑ t : Fin (q v) → SpinIndex,
        separate (diagonal (p v) (leftComponents (p v) (q v) (U v) t))
          (monomial (slotExponent (q v) t) 1)) := by
      apply congrArg (jointValue D E p q)
      funext v
      exact joint_separate_expansion (p v) (q v) (U v)
    _ = _ := jointValue_expansion D E p q _ _

end ProjectiveTwistorEinsteinGerms.BiContractionSeparation
end
