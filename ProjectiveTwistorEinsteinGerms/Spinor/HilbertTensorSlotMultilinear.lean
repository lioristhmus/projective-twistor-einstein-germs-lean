module

public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteHilbertTensorPower
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.HilbertTensorSlotMultilinear

open FixedTangent Spinor SpinConnectionAlgebra FiniteHilbertTensorPower
open FullTensorSlotHilbertBound
open scoped BigOperators

/-- The actual two-dimensional Hilbert operator space, with its operator norm. -/
abbrev Operator := EuclideanSpace ℂ SpinIndex →L[ℂ] EuclideanSpace ℂ SpinIndex

def basisInput (b : SpinIndex) : EuclideanSpace ℂ SpinIndex :=
  WithLp.toLp 2 (Pi.single b 1)

def matrixOf (L : Operator) : SpinMatrix := fun b a => L (basisInput b) a

theorem positiveOperator_matrixOf (L : Operator) : positiveOperator (matrixOf L) = L := by
  ext x a
  have hx : x = ∑ b : SpinIndex, x b • basisInput b := by
    ext c
    fin_cases c <;> simp [basisInput]
  rw [positiveOperator_apply]
  change (∑ b : SpinIndex, L (basisInput b) a * x b) = L x a
  conv_rhs => rw [hx, map_sum]
  change _ = ∑ b : SpinIndex, L (x b • basisInput b) a
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _hb
  exact mul_comm _ _

theorem matrixOf_positiveOperator (A : SpinMatrix) : matrixOf (positiveOperator A) = A := by
  funext b a
  simp [matrixOf, positiveOperator_apply, basisInput]

/-- Every matrix slot is independent; the last slot is the actual tensor input. -/
abbrev Slot (n : ℕ) : Fin n ⊕ Unit → Type
  | .inl _ => Operator
  | .inr _ => Array n

instance slotNormedAddCommGroup (n : ℕ) (s : Fin n ⊕ Unit) : NormedAddCommGroup (Slot n s) := by
  cases s <;> dsimp only [Slot] <;> infer_instance

instance slotNormedSpace (n : ℕ) (s : Fin n ⊕ Unit) : NormedSpace ℂ (Slot n s) := by
  cases s <;> dsimp only [Slot] <;> infer_instance

def entry (n : ℕ) (u v : Fin n → SpinIndex) (s : Fin n ⊕ Unit) : Slot n s →ₗ[ℂ] ℂ := by
  cases s with
  | inl i =>
    exact { toFun := fun L => L (basisInput (v i)) (u i)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
  | inr _ => exact EuclideanSpace.projₗ v

/-- The full ordered kernel, multilinear in all operators AND the tensor. -/
def raw (n : ℕ) : MultilinearMap ℂ (Slot n) (Array n) :=
  (WithLp.linearEquiv 2 ℂ ((Fin n → SpinIndex) → ℂ)).symm.toLinearMap.compMultilinearMap
    (MultilinearMap.pi (fun u => ∑ v : Fin n → SpinIndex,
      (MultilinearMap.mkPiAlgebra ℂ (Fin n ⊕ Unit) ℂ).compLinearMap (entry n u v)))

theorem raw_eq_power (n : ℕ) (z : ∀ s, Slot n s) :
    raw n z = applyPower n (fun i => matrixOf (z (.inl i))) (z (.inr ())) := by
  ext u
  rw [applyPower_components]
  change (∑ v : Fin n → SpinIndex,
    (MultilinearMap.mkPiAlgebra ℂ (Fin n ⊕ Unit) ℂ).compLinearMap (entry n u v)) z = _
  rw [sum_apply]
  change (∑ v : Fin n → SpinIndex, ∏ s : Fin n ⊕ Unit, entry n u v s (z s)) = _
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, entry, matrixOf]
  rfl

/-- Sharp product estimate in TRUE operator norms, without a dimension factor. -/
theorem raw_bound (n : ℕ) (z : ∀ s, Slot n s) :
    ‖raw n z‖ ≤ 1 * ∏ s, ‖z s‖ := by
  rw [raw_eq_power]
  have h := applyPower_norm_le n (fun i => matrixOf (z (.inl i))) (z (.inr ()))
  simpa only [positiveOperator_matrixOf, one_mul, Fintype.prod_sum_type,
    Fintype.prod_unique] using h

/-- A constructed continuous multilinear map, including the true tensor input. -/
def tensorCML (n : ℕ) : ContinuousMultilinearMap ℂ (Slot n) (Array n) :=
  (raw n).mkContinuous 1 (raw_bound n)

theorem tensorCML_norm_le (n : ℕ) : ‖tensorCML n‖ ≤ 1 :=
  (raw n).mkContinuous_norm_le zero_le_one (raw_bound n)

def inputs (n : ℕ) (A : Fin n → SpinMatrix) (T : Array n) : ∀ s, Slot n s
  | .inl i => positiveOperator (A i)
  | .inr _ => T

/-- Exact identification with the accepted independent original matrix action. -/
theorem tensorCML_inputs (n : ℕ) (A : Fin n → SpinMatrix) (T : Array n) :
    tensorCML n (inputs n A T) = applyPower n A T := by
  change raw n (inputs n A T) = _
  rw [raw_eq_power]
  simp only [inputs, matrixOf_positiveOperator]

theorem tensorCML_inputs_bound (n : ℕ) (A : Fin n → SpinMatrix) (T : Array n) :
    ‖tensorCML n (inputs n A T)‖ ≤ (∏ i, ‖positiveOperator (A i)‖) * ‖T‖ := by
  rw [tensorCML_inputs]
  exact applyPower_norm_le n A T

end ProjectiveTwistorEinsteinGerms.HilbertTensorSlotMultilinear
