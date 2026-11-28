module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_finite_cauchy_product
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A sum over `range M` of a sequence vanishing from `n` on equals the sum over `range n`. -/
theorem S_5_finite_cauchy_product_v1.trunc {A : Type} [Ring A] (n : ℕ) (f : ℕ → A)
    (hf : ∀ i, n ≤ i → f i = 0) (M : ℕ) (hM : n ≤ M) :
    ∑ i ∈ Finset.range M, f i = ∑ i ∈ Finset.range n, f i := by
  rw [← Finset.sum_range_add_sum_Ico f hM]
  rw [Finset.sum_eq_zero (fun i hi => hf i (Finset.mem_Ico.mp hi).1), add_zero]

/-- Flip the triangular sum (`Finset.sum_range_diag_flip`) and drop the vanishing terms. -/
theorem S_5_finite_cauchy_product_v1 : T_5_finite_cauchy_product := by
  intro A _ n u v hu hv
  have hflip := Finset.sum_range_diag_flip (2 * n) (fun j l => u j * v l)
  rw [hflip, Finset.sum_mul]
  rw [S_5_finite_cauchy_product_v1.trunc n _ (fun i hi => by simp [hu i hi]) (2 * n)
    (by omega)]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [← Finset.mul_sum]
  congr 1
  have hm' := Finset.mem_range.mp hm
  exact S_5_finite_cauchy_product_v1.trunc n v hv (2 * n - m) (by omega)

end ProjectiveTwistorEinsteinGerms.Cards
