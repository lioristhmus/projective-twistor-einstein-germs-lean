module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualContractionTensor
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorProductNorm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionKernelNorm

open FixedTangent Spinor NormalizedContractionDiagram ActualContractionTensor
open scoped BigOperators

theorem sum_pi_product {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {R : Type*} [CommSemiring R] (F : ∀ i, κ i → R) :
    (∑ x : ∀ i, κ i, ∏ i, F i (x i)) = ∏ i, ∑ j, F i j := (Fintype.prod_sum F).symm

def binaryPair : (SpinIndex → SpinIndex) ≃ SpinIndex × SpinIndex where
  toFun r := (r 0, r 1)
  invFun z := ![z.1, z.2]
  left_inv r := by funext a; fin_cases a <;> rfl
  right_inv _ := rfl

theorem epsilon_energy :
    (∑ r : SpinIndex → SpinIndex, ‖epsilonUpper (r 0) (r 1)‖ ^ 2) = (2 : ℝ) := by
  calc
    _ = ∑ z : SpinIndex × SpinIndex, ‖epsilonUpper z.1 z.2‖ ^ 2 :=
      Fintype.sum_bijective binaryPair binaryPair.bijective _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      norm_num [Fin.sum_univ_two, epsilonUpper, epsilonLower]

def curryAssignment (e : ℕ) : Assignment e ≃ (Fin e → SpinIndex → SpinIndex) where
  toFun s i a := s (i, a)
  invFun r z := r z.1 z.2
  left_inv s := by funext z; cases z; rfl
  right_inv _ := rfl

/-- The literal source alternating tensor, with no normalization change,
has squared full Hermitian norm 2 per edge, and 2^e for e edges. -/
theorem alternatingWeight_energy (e : ℕ) :
    (∑ s : Assignment e, ‖alternatingWeight s‖ ^ 2) = (2 : ℝ) ^ e := by
  calc
    _ = ∑ r : Fin e → SpinIndex → SpinIndex,
        ∏ i : Fin e, ‖epsilonUpper (r i 0) (r i 1)‖ ^ 2 := by
      have h := Fintype.sum_bijective (curryAssignment e) (curryAssignment e).bijective
        (fun s : Assignment e => ‖alternatingWeight s‖ ^ 2)
        (fun r : Fin e → SpinIndex → SpinIndex => ∏ i, ‖epsilonUpper (r i 0) (r i 1)‖ ^ 2)
        (fun _ => by simp only [alternatingWeight, norm_prod, Finset.prod_pow]; rfl)
      exact h
    _ = ∏ i : Fin e, ∑ r : SpinIndex → SpinIndex, ‖epsilonUpper (r 0) (r 1)‖ ^ 2 :=
      sum_pi_product (R := ℝ) (fun i : Fin e => fun r : SpinIndex → SpinIndex =>
        ‖epsilonUpper (r 0) (r 1)‖ ^ 2)
    _ = _ := by simp only [epsilon_energy, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem both_weights_energy (e f : ℕ) :
    (∑ s : Assignment e, ∑ t : Assignment f,
      ‖alternatingWeight s * alternatingWeight t‖ ^ 2) = (2 : ℝ) ^ (e + f) := by
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
    alternatingWeight_energy, pow_add]

theorem weighted_sum_norm_sq_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (c : ι → ℂ) (V : ι → E) :
    ‖∑ i, c i • V i‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * ∑ i, ‖V i‖ ^ 2 := by
  have hn : ‖∑ i, c i • V i‖ ≤ ∑ i, ‖c i‖ * ‖V i‖ := by
    calc
      _ ≤ ∑ i, ‖c i • V i‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul]
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr hn).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c i‖) (fun i => ‖V i‖))

/-- Cauchy-Schwarz for BOTH actual source edge assignments. The remaining
gate is the exact input-slot energy identity, not a changed tensor norm. -/
theorem source_weighted_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e f : ℕ) (V : Assignment e → Assignment f → E) :
    ‖∑ s : Assignment e, ∑ t : Assignment f,
      (alternatingWeight s * alternatingWeight t) • V s t‖ ^ 2 ≤
      (2 : ℝ) ^ (e + f) * ∑ s : Assignment e, ∑ t : Assignment f, ‖V s t‖ ^ 2 := by
  have h := weighted_sum_norm_sq_le
    (fun z : Assignment e × Assignment f => alternatingWeight z.1 * alternatingWeight z.2)
    (fun z : Assignment e × Assignment f => V z.1 z.2)
  simpa only [Fintype.sum_prod_type, both_weights_energy] using h

end ProjectiveTwistorEinsteinGerms.ContractionKernelNorm
end
