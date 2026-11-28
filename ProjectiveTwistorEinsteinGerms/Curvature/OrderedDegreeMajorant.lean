module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedQuadraticBudget
public import ProjectiveTwistorEinsteinGerms.Arithmetic.CatalanMajorant

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedDegreeMajorant

open OrderedQuadraticBudget CatalanMajorant
open scoped BigOperators

def convolution (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n + 1), A i.val * A (n - i.val)

/-- The factor n-i+2 is exactly the number f of eligible ordered positions. -/
def weightedConvolution (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n + 1), ((n - i.val + 2 : ℕ) : ℝ) * A i.val * A (n - i.val)

theorem weighted_reflection (A : ℕ → ℝ) (n : ℕ) :
    weightedConvolution A n =
      ∑ i : Fin (n + 1), ((i.val + 2 : ℕ) : ℝ) * A i.val * A (n - i.val) := by
  calc
    _ = ∑ i : Fin (n + 1),
        ((n - ((reverseFin n) i).val + 2 : ℕ) : ℝ) *
          A ((reverseFin n) i).val * A (n - ((reverseFin n) i).val) :=
      ((reverseFin n).sum_comp _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have he : n - (n - i.val) = i.val := by omega
      simp only [reverseFin_val, he]
      ring

/-- Symmetrization is of the scalar degree budget only; input factor order
and the number of insertion positions in the source are not discarded. -/
theorem weighted_symmetry (A : ℕ → ℝ) (n : ℕ) :
    2 * weightedConvolution A n = ((n + 4 : ℕ) : ℝ) * convolution A n := by
  have hs : weightedConvolution A n +
      (∑ i : Fin (n + 1), ((i.val + 2 : ℕ) : ℝ) * A i.val * A (n - i.val)) =
      ((n + 4 : ℕ) : ℝ) * convolution A n := by
    rw [weightedConvolution, ← Finset.sum_add_distrib, convolution, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he : ((n - i.val + 2 : ℕ) : ℝ) + ((i.val + 2 : ℕ) : ℝ) = ((n + 4 : ℕ) : ℝ) := by
      exact_mod_cast (show n - i.val + 2 + (i.val + 2) = n + 4 by omega)
    calc
      _ = (((n - i.val + 2 : ℕ) : ℝ) + ((i.val + 2 : ℕ) : ℝ)) * A i.val * A (n - i.val) := by ring
      _ = _ := by rw [he]; ring
  rw [← weighted_reflection A n] at hs
  nlinarith only [hs]

theorem convolution_nonneg (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (n : ℕ) :
    0 ≤ convolution A n :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (hA _) (hA _))

theorem symmetrized_step (K : ℝ) (A : ℕ → ℝ) (n : ℕ) :
    K / ((2 * n + 3 : ℕ) : ℝ) * weightedConvolution A n =
      (K * ((n + 4 : ℕ) : ℝ) / (2 * ((2 * n + 3 : ℕ) : ℝ))) * convolution A n := by
  have hw : weightedConvolution A n = ((n + 4 : ℕ) : ℝ) / 2 * convolution A n := by
    nlinarith only [weighted_symmetry A n]
  rw [hw]
  have hd : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hd]

theorem step_le_two_thirds (K : ℝ) (hK : 0 ≤ K) (A : ℕ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (n : ℕ) :
    K / ((2 * n + 3 : ℕ) : ℝ) * weightedConvolution A n ≤
      (2 * K / 3) * convolution A n := by
  rw [symmetrized_step]
  apply mul_le_mul_of_nonneg_right ?_ (convolution_nonneg A hA n)
  apply (div_le_iff₀ (show 0 < (2 : ℝ) * ((2 * n + 3 : ℕ) : ℝ) by positivity)).mpr
  push_cast
  nlinarith [mul_nonneg hK (Nat.cast_nonneg (α := ℝ) n)]

/-- Original A_d recurrence, indexed by n=d-2. For d=n+3, the inner
degrees are e=i+2 and f=n-i+2, with e+f=d+1 and exactly f positions. -/
def degreeMajorant (a K : ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => a
  | n + 1 => K / ((2 * n + 3 : ℕ) : ℝ) *
      ∑ i : Fin (n + 1), ((n - i.val + 2 : ℕ) : ℝ) *
        degreeMajorant a K i.val * degreeMajorant a K (n - i.val)
termination_by n
decreasing_by all_goals omega

theorem degreeMajorant_zero (a K : ℝ) : degreeMajorant a K 0 = a := by
  rw [degreeMajorant]

theorem degreeMajorant_succ (a K : ℝ) (n : ℕ) :
    degreeMajorant a K (n + 1) =
      K / ((2 * n + 3 : ℕ) : ℝ) * weightedConvolution (degreeMajorant a K) n := by
  rw [degreeMajorant]
  rfl

theorem degreeMajorant_nonneg (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ degreeMajorant a K n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => rw [degreeMajorant_zero]; exact ha
      | succ n =>
          rw [degreeMajorant_succ, weightedConvolution]
          apply mul_nonneg (div_nonneg hK (by positivity))
          apply Finset.sum_nonneg
          intro i _
          exact mul_nonneg (mul_nonneg (by positivity) (ih _ (by omega))) (ih _ (by omega))

theorem degreeMajorant_convolution_le (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K) (n : ℕ) :
    degreeMajorant a K (n + 1) ≤ (2 * K / 3) * convolution (degreeMajorant a K) n := by
  rw [degreeMajorant_succ]
  exact step_le_two_thirds K hK _ (degreeMajorant_nonneg a K ha hK) n

theorem degreeMajorant_catalan (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K) (n : ℕ) :
    degreeMajorant a K n ≤ a * (2 * K * a / 3) ^ n * (catalan n : ℝ) := by
  let x : ℝ := 2 * K * a / 3
  have hx : 0 ≤ x := by dsimp [x]; positivity
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [degreeMajorant_zero]
      | succ n =>
          change degreeMajorant a K (n + 1) ≤ a * x ^ (n + 1) * (catalan (n + 1) : ℝ)
          have hs : (∑ i : Fin (n + 1),
              a ^ 2 * x ^ n * (catalan i.val : ℝ) * (catalan (n - i.val) : ℝ)) =
              a ^ 2 * x ^ n * (catalan (n + 1) : ℝ) := by
            rw [catalan_succ, Nat.cast_sum]
            simp only [Nat.cast_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          calc
            _ ≤ (2 * K / 3) * convolution (degreeMajorant a K) n :=
              degreeMajorant_convolution_le a K ha hK n
            _ ≤ (2 * K / 3) * (∑ i : Fin (n + 1),
                a ^ 2 * x ^ n * (catalan i.val : ℝ) * (catalan (n - i.val) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left ?_ (by positivity)
              apply Finset.sum_le_sum
              intro i _
              have hi := ih i.val (by omega)
              have hj := ih (n - i.val) (by omega)
              have hb := degreeMajorant_nonneg a K ha hK (n - i.val)
              have hc : 0 ≤ a * x ^ i.val * (catalan i.val : ℝ) := by positivity
              calc
                _ ≤ (a * x ^ i.val * (catalan i.val : ℝ)) *
                    (a * x ^ (n - i.val) * (catalan (n - i.val) : ℝ)) :=
                  mul_le_mul hi hj hb hc
                _ = a ^ 2 * (x ^ i.val * x ^ (n - i.val)) *
                    (catalan i.val : ℝ) * (catalan (n - i.val) : ℝ) := by ring
                _ = _ := by rw [← pow_add, show i.val + (n - i.val) = n by omega]
            _ = a * x ^ (n + 1) * (catalan (n + 1) : ℝ) := by
              rw [hs, pow_succ]
              dsimp [x]
              ring

theorem catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)

/-- The exact structural b of Theorem B.4, rather than an unspecified
larger exponential constant. This is a scalar-majorant bound only. -/
theorem degreeMajorant_geometric (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K) (n : ℕ) :
    degreeMajorant a K n ≤ a * (8 * K * a / 3) ^ n := by
  let x : ℝ := 2 * K * a / 3
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hcat : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast catalan_le_four_pow n
  have he : x * 4 = 8 * K * a / 3 := by dsimp [x]; ring
  calc
    _ ≤ a * x ^ n * (catalan n : ℝ) := degreeMajorant_catalan a K ha hK n
    _ ≤ a * x ^ n * (4 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hcat (mul_nonneg ha (pow_nonneg hx n))
    _ = a * (x * 4) ^ n := by rw [mul_pow]; ring
    _ = _ := by rw [he]

theorem geometric_constant_pos (a K : ℝ) (ha : 0 < a) (hK : 0 < K) :
    0 < 8 * K * a / 3 := by positivity

/-- Monotonicity retains every ordered insertion position and both factors. -/
theorem weightedConvolution_mono (A B : ℕ → ℝ) (n : ℕ)
    (hA : ∀ i, i ≤ n → 0 ≤ A i) (hAB : ∀ i, i ≤ n → A i ≤ B i) :
    weightedConvolution A n ≤ weightedConvolution B n := by
  apply Finset.sum_le_sum
  intro i _
  have hi : i.val ≤ n := by omega
  have hj : n - i.val ≤ n := Nat.sub_le n i.val
  have hp : A i.val * A (n - i.val) ≤ B i.val * B (n - i.val) :=
    mul_le_mul (hAB _ hi) (hAB _ hj) (hA _ hj) ((hA _ hi).trans (hAB _ hi))
  calc
    _ = ((n - i.val + 2 : ℕ) : ℝ) * (A i.val * A (n - i.val)) := by ring
    _ ≤ ((n - i.val + 2 : ℕ) : ℝ) * (B i.val * B (n - i.val)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

/-- Scalar comparison. Its original coefficient-mass premise remains open. -/
theorem degreeMajorant_dominates (a K : ℝ) (hK : 0 ≤ K) (B : ℕ → ℝ)
    (hB : ∀ n, 0 ≤ B n) (hzero : B 0 ≤ a)
    (hstep : ∀ n, B (n + 1) ≤
      K / ((2 * n + 3 : ℕ) : ℝ) * weightedConvolution B n) (n : ℕ) :
    B n ≤ degreeMajorant a K n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simpa only [degreeMajorant_zero] using hzero
      | succ n =>
          rw [degreeMajorant_succ]
          exact (hstep n).trans (mul_le_mul_of_nonneg_left
            (weightedConvolution_mono B (degreeMajorant a K) n
              (fun i _ => hB i) (fun i hi => ih i (by omega)))
            (div_nonneg hK (by positivity)))

theorem recurrence_geometric_bound (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hzero : B 0 ≤ a)
    (hstep : ∀ n, B (n + 1) ≤
      K / ((2 * n + 3 : ℕ) : ℝ) * weightedConvolution B n) (n : ℕ) :
    B n ≤ a * (8 * K * a / 3) ^ n :=
  (degreeMajorant_dominates a K hK B hB hzero hstep n).trans
    (degreeMajorant_geometric a K ha hK n)

/-- The paper's degree d sequence, with n=d-2. -/
def degreeBudget (a K : ℝ) (d : ℕ) : ℝ := degreeMajorant a K (d - 2)

theorem degreeBudget_two (a K : ℝ) : degreeBudget a K 2 = a := by
  exact degreeMajorant_zero a K

theorem eligible_degrees (d : ℕ) (hd : 3 ≤ d) (i : Fin (d - 2)) :
    2 ≤ i.val + 2 ∧ 2 ≤ d - i.val - 1 ∧ (i.val + 2) + (d - i.val - 1) = d + 1 := by
  omega

theorem eligible_degrees_complete (d e f : ℕ) (hd : 3 ≤ d)
    (he : 2 ≤ e) (hf : 2 ≤ f) (hs : e + f = d + 1) :
    ∃! i : Fin (d - 2), i.val + 2 = e ∧ d - i.val - 1 = f := by
  let i : Fin (d - 2) := ⟨e - 2, by omega⟩
  refine ⟨i, ?_, ?_⟩
  · dsimp [i]
    omega
  · intro j hj
    apply Fin.ext
    dsimp [i]
    omega

/-- Every pair e,f>=2 with e+f=d+1 occurs exactly once, and its
weight f is retained. No averaging of ordered source positions occurs. -/
theorem degreeBudget_recursion (a K : ℝ) (d : ℕ) (hd : 3 ≤ d) :
    degreeBudget a K d = K / ((2 * d - 3 : ℕ) : ℝ) *
      ∑ i : Fin (d - 2), ((d - i.val - 1 : ℕ) : ℝ) *
        degreeBudget a K (i.val + 2) * degreeBudget a K (d - i.val - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  simp only [degreeBudget, show n + 3 - 2 = n + 1 by omega,
    show 2 * (n + 3) - 3 = 2 * n + 3 by omega]
  rw [degreeMajorant_succ]
  unfold weightedConvolution
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [show n + 3 - i.val - 1 = n - i.val + 2 by omega, Nat.add_sub_cancel]

theorem degreeBudget_geometric (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K) (d : ℕ) :
    degreeBudget a K d ≤ a * (8 * K * a / 3) ^ (d - 2) :=
  degreeMajorant_geometric a K ha hK (d - 2)

end ProjectiveTwistorEinsteinGerms.OrderedDegreeMajorant
end
