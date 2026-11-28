module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedQuadraticBudget

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedLinearBudget

/-- The unchanged double-lower Spencer factor, with physical spin degrees n,m. -/
def spencerFactor (n m : ℝ) : ℝ := n * m / (n * m - 1)

def weightedMass (A B C : ℝ) : ℝ := 2 * A + 2 * B + C

/-- Applying the exact three rows of eq:gg-budget-linear-matrix, then
the original weights (2,2,1). Equality to actual diagram transfer is a
separate, still open, theorem; these are the paper's scalar coefficients. -/
def transferredMass (n m A B C : ℝ) : ℝ :=
  weightedMass (n / (n + 1) * A) (m / (m + 1) * B)
    (spencerFactor n m / (m + 1) * A +
      spencerFactor n m / (n + 1) * B + spencerFactor n m * C)

theorem spencerFactor_swap (n m : ℝ) : spencerFactor m n = spencerFactor n m := by
  simp only [spencerFactor, mul_comm]

theorem weightedMass_swap (A B C : ℝ) : weightedMass B A C = weightedMass A B C := by
  unfold weightedMass
  ring

theorem transferredMass_swap (n m A B C : ℝ) :
    transferredMass m n B A C = transferredMass n m A B C := by
  unfold transferredMass weightedMass
  rw [spencerFactor_swap]
  ring

theorem weightedMass_nonneg (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ weightedMass A B C := by
  unfold weightedMass
  positivity

theorem spencerFactor_pos (n m : ℝ) (h : 1 < n * m) : 0 < spencerFactor n m :=
  div_pos (by linarith) (by linarith)

theorem spencerFactor_one_add (n m : ℝ) (h : n * m ≠ 1) :
    spencerFactor n m = 1 + 1 / (n * m - 1) := by
  unfold spencerFactor
  have hd : n * m - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

theorem spencerFactor_one_le (n m : ℝ) (h : 1 < n * m) : 1 ≤ spencerFactor n m := by
  rw [spencerFactor_one_add n m (ne_of_gt h)]
  have hd : 0 ≤ 1 / (n * m - 1) := by positivity
  linarith

theorem first_column_reserve (n m : ℝ) (hn : 0 < n) (hm : 0 < m)
    (h : 1 < n * m) :
    2 * spencerFactor n m - (2 * n / (n + 1) + spencerFactor n m / (m + 1)) =
      n * (2 * (m + 1) ^ 2 - m * (n + 1)) /
        ((n + 1) * (m + 1) * (n * m - 1)) := by
  have h1 : n + 1 ≠ 0 := by positivity
  have h2 : m + 1 ≠ 0 := by positivity
  have h3 : n * m - 1 ≠ 0 := by linarith
  unfold spencerFactor
  field_simp
  ring

theorem first_column_le (n m : ℝ) (hn : 0 < n) (hm : 0 < m)
    (h : 1 < n * m) (hc : m * (n + 1) ≤ 2 * (m + 1) ^ 2) :
    2 * n / (n + 1) + spencerFactor n m / (m + 1) ≤ 2 * spencerFactor n m := by
  have he := first_column_reserve n m hn hm h
  have hp : 0 ≤ n * (2 * (m + 1) ^ 2 - m * (n + 1)) /
      ((n + 1) * (m + 1) * (n * m - 1)) :=
    div_nonneg (mul_nonneg hn.le (by linarith)) (by positivity)
  linarith

theorem second_column_le (n m : ℝ) (hn : 0 < n) (hm : 0 < m)
    (h : 1 < n * m) (hc : n * (m + 1) ≤ 2 * (n + 1) ^ 2) :
    2 * m / (m + 1) + spencerFactor n m / (n + 1) ≤ 2 * spencerFactor n m := by
  have ht := first_column_le m n hm hn (by simpa only [mul_comm] using h) hc
  simpa only [spencerFactor_swap] using ht

theorem transferredMass_weighted_le (n m A B C : ℝ)
    (hn : 0 < n) (hm : 0 < m) (h : 1 < n * m)
    (hcA : m * (n + 1) ≤ 2 * (m + 1) ^ 2)
    (hcB : n * (m + 1) ≤ 2 * (n + 1) ^ 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    transferredMass n m A B C ≤ spencerFactor n m * weightedMass A B C := by
  have h1 := mul_le_mul_of_nonneg_right (first_column_le n m hn hm h hcA) hA
  have h2 := mul_le_mul_of_nonneg_right (second_column_le n m hn hm h hcB) hB
  calc
    _ = (2 * n / (n + 1) + spencerFactor n m / (m + 1)) * A +
        (2 * m / (m + 1) + spencerFactor n m / (n + 1)) * B + spencerFactor n m * C := by
      unfold transferredMass weightedMass
      ring
    _ ≤ 2 * spencerFactor n m * A + 2 * spencerFactor n m * B + spencerFactor n m * C :=
      add_le_add (add_le_add h1 h2) le_rfl
    _ = _ := by unfold weightedMass; ring

/-- Original c_r, for r>=1; no replacement of the Spencer coefficients. -/
def c (r : ℕ) : ℝ := spencerFactor ((r : ℝ) + 4) r

theorem degree_product_gt_one (r : ℕ) (hr : 1 ≤ r) :
    1 < ((r : ℝ) + 4) * r := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [sq_nonneg (r : ℝ)]

theorem degree_first_comparison (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * ((r : ℝ) + 4 + 1) ≤ 2 * ((r : ℝ) + 1) ^ 2 := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) by positivity) (show 0 ≤ (r : ℝ) - 1 by linarith)]

theorem degree_second_comparison (r : ℕ) :
    ((r : ℝ) + 4) * ((r : ℝ) + 1) ≤ 2 * ((r : ℝ) + 4 + 1) ^ 2 := by
  nlinarith [sq_nonneg (r : ℝ), Nat.cast_nonneg (α := ℝ) r]

theorem c_pos (r : ℕ) (hr : 1 ≤ r) : 0 < c r :=
  spencerFactor_pos _ _ (degree_product_gt_one r hr)

theorem c_one_le (r : ℕ) (hr : 1 ≤ r) : 1 ≤ c r :=
  spencerFactor_one_le _ _ (degree_product_gt_one r hr)

theorem c_one_add (r : ℕ) (hr : 1 ≤ r) :
    c r = 1 + 1 / ((r : ℝ) * ((r : ℝ) + 4) - 1) := by
  rw [c, spencerFactor_one_add _ _ (ne_of_gt (degree_product_gt_one r hr))]
  ring

theorem positive_chirality_transfer (r : ℕ) (hr : 1 ≤ r) (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    transferredMass ((r : ℝ) + 4) r A B C ≤ c r * weightedMass A B C := by
  exact transferredMass_weighted_le _ _ _ _ _ (by positivity) (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr))
    (degree_product_gt_one r hr) (degree_first_comparison r hr) (degree_second_comparison r) hA hB

theorem negative_chirality_transfer (r : ℕ) (hr : 1 ≤ r) (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    transferredMass r ((r : ℝ) + 4) A B C ≤ c r * weightedMass A B C := by
  rw [transferredMass_swap]
  simpa only [weightedMass_swap A B C] using positive_chirality_transfer r hr B A C hB hA

end ProjectiveTwistorEinsteinGerms.OrderedLinearBudget
end
