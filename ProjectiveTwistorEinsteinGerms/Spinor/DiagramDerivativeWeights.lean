module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionDifferentiation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DiagramDerivativeWeights

open FixedTangent MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open NormalizedContractionDiagram ContractionOutputDegree ContractionDifferentiation
open scoped BigOperators

/-- The number of unused slots of this ORIGINAL diagram input. -/
def freeSlots {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (j : Fin n) : ℕ :=
  p j - (incidentPorts D j).length

def weight {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (j : Fin n) : ℝ :=
  (freeSlots D p j : ℝ) / (outputDegree D p : ℝ)

def available {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (incidentPorts D j).length < p j)

theorem freeSlots_sum {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) :
    (∑ j : Fin n, freeSlots D p j) = outputDegree D p := rfl

theorem weight_nonneg {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (j : Fin n) :
    0 ≤ weight D p j := by
  unfold weight
  positivity

theorem weight_eq_zero_of_unavailable {n e : ℕ} (D : Diagram n e)
    (p : Fin n → ℕ) (j : Fin n) (hj : j ∉ available D p) : weight D p j = 0 := by
  have hn : p j ≤ (incidentPorts D j).length := by
    simpa only [available, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hj
  simp only [weight, freeSlots, Nat.sub_eq_zero_of_le hn, Nat.cast_zero, zero_div]

/-- No arity factor: every available normalized output derivative has
exactly total weight one, from the PROVED original output degree. -/
theorem weight_sum {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (hN : 0 < outputDegree D p) : (∑ j : Fin n, weight D p j) = 1 := by
  simp only [weight, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, freeSlots_sum]
  exact mul_inv_cancel₀ (by exact_mod_cast Nat.ne_of_gt hN)

theorem weight_available_sum {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (hN : 0 < outputDegree D p) : (∑ j ∈ available D p, weight D p j) = 1 := by
  rw [← weight_sum D p hN]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj =>
    weight_eq_zero_of_unavailable D p j hj)

theorem available_free {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (j : Fin n) (hj : j ∈ available D p) : (incidentPorts D j).length < p j := by
  exact (Finset.mem_filter.mp hj).2

theorem normalized_one (N : ℕ) (a : SpinIndex) (P : Poly) :
    normalized N [a] P = (N : ℂ)⁻¹ • pderiv a P := by
  simp [normalized, wordDerivative, Nat.descFactorial_succ]

/-- Exact original ordered-word formula, including the saturated inputs
with coefficient zero. No input or output degree is replaced. -/
theorem normalized_value {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) (a : SpinIndex) :
    normalized (outputDegree D p) [a] (value D p F) =
      ∑ j : Fin n, (weight D p j : ℂ) •
        focusedValue D j p F (fun w => normalized (p j) (a :: w) (F j)) := by
  rw [normalized_one, value_pderiv D p F hD hF a, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  congr 1
  simp [weight, freeSlots, div_eq_mul_inv, mul_comm]

/-- Only inputs with an actual free slot are retained, so every term is
eligible for a fixed-valence edge attachment. -/
theorem normalized_value_available {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (hD : Admissible D p)
    (hF : ∀ i, (F i).IsHomogeneous (p i)) (a : SpinIndex) :
    normalized (outputDegree D p) [a] (value D p F) =
      ∑ j ∈ available D p, (weight D p j : ℂ) •
        focusedValue D j p F (fun w => normalized (p j) (a :: w) (F j)) := by
  rw [normalized_value D p F hD hF a]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [weight_eq_zero_of_unavailable D p j hj, Complex.ofReal_zero, zero_smul]

theorem weighted_budget {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (hN : 0 < outputDegree D p) (cost : Fin n → ℝ) (C : ℝ)
    (hcost : ∀ j ∈ available D p, cost j ≤ C) :
    (∑ j ∈ available D p, weight D p j * cost j) ≤ C := by
  calc
    _ ≤ ∑ j ∈ available D p, weight D p j * C := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hcost j hj) (weight_nonneg D p j)
    _ = C := by rw [← Finset.sum_mul, weight_available_sum D p hN, one_mul]

end ProjectiveTwistorEinsteinGerms.DiagramDerivativeWeights
end
