module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedWeightedCoefficient
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualRecordOrderedInputSums

open ActualGroupedAnalyticRecordSpace ActualGroupedWeightedCoefficient
open scoped BigOperators

/-- All ordered input words,with repetitions and their original positions. -/
def orderedProduct (c : ℕ → ℝ) (d : ℕ) (j : Fin d → ℕ) : ℝ := ∏ i, c (j i)

def splitWord (d : ℕ) : (Fin (d + 1) → ℕ) ≃ (ℕ × (Fin d → ℕ)) where
  toFun j := (j 0,fun i => j i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv j := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  right_inv p := rfl

theorem orderedProduct_nonneg (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (d : ℕ) (j : Fin d → ℕ) :
    0 ≤ orderedProduct c d j := Finset.prod_nonneg (fun i _ => hc (j i))

/-- A genuine infinite ordered-Pi sum. The induction retains all words
and also includes d=0 and zero total input mass. -/
theorem orderedProduct_hasSum (c : ℕ → ℝ) (hc : Summable c) (hc0 : ∀ n, 0 ≤ c n) (d : ℕ) :
    HasSum (orderedProduct c d) ((∑' n, c n)^d) := by
  induction d with
  | zero =>
      let : Subsingleton (Fin 0 → ℕ) := ⟨fun f g => funext (fun i => Fin.elim0 i)⟩
      let : Fintype (Fin 0 → ℕ) := Fintype.ofSubsingleton (fun i => Fin.elim0 i)
      simpa [orderedProduct] using (hasSum_fintype (orderedProduct c 0))
  | succ d IH =>
      have hp : Summable (fun p : ℕ × (Fin d → ℕ) => c p.1 * orderedProduct c d p.2) :=
        hc.mul_of_nonneg IH.summable hc0 (orderedProduct_nonneg c hc0 d)
      have hm := hc.hasSum.mul IH hp
      have he := (splitWord d).hasSum_iff.mpr hm
      have hf : (fun j : Fin (d + 1) → ℕ => c (j 0) * orderedProduct c d (fun i => j i.succ)) =
          orderedProduct c (d + 1) := by
        funext j
        exact (Fin.prod_univ_succ (fun i => c (j i))).symm
      change HasSum (fun j : Fin (d + 1) → ℕ => c (j 0) * orderedProduct c d (fun i => j i.succ)) _ at he
      rw [hf] at he
      simpa only [pow_succ,mul_comm] using he

theorem orderedProduct_summable (c : ℕ → ℝ) (hc : Summable c) (hc0 : ∀ n, 0 ≤ c n) (d : ℕ) :
    Summable (orderedProduct c d) := (orderedProduct_hasSum c hc hc0 d).summable

theorem orderedProduct_tsum (c : ℕ → ℝ) (hc : Summable c) (hc0 : ∀ n, 0 ≤ c n) (d : ℕ) :
    ∑' j, orderedProduct c d j = (∑' n, c n)^d := (orderedProduct_hasSum c hc hc0 d).tsum_eq

theorem geometric_pow_le_one (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (k : ℕ) : q^k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k IH =>
      calc
        q^(k + 1) = q^k * q := pow_succ q k
        _ ≤ q^k * 1 := mul_le_mul_of_nonneg_left hq1.le (pow_nonneg hq k)
        _ ≤ 1 := by simpa only [mul_one] using IH

/-- A uniform geometric first-moment bound,including k=0 and q=0. -/
theorem geometric_moment_pointwise (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    (k : ℝ) * q^k ≤ q / (1 - q) := by
  have hanti : Antitone (fun n : ℕ => q^n) := antitone_nat_of_succ_le (fun n => by
    rw [pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1.le (pow_nonneg hq n))
  have hg : HasSum (fun n : ℕ => q^(n + 1)) (q / (1 - q)) := by
    simpa only [pow_succ,div_eq_mul_inv,mul_comm] using (hasSum_geometric_of_lt_one hq hq1).mul_right q
  calc
    (k : ℝ) * q^k = ∑ i ∈ Finset.range k, q^k := by simp
    _ ≤ ∑ i ∈ Finset.range k, q^(i + 1) := Finset.sum_le_sum (fun i hi =>
      hanti (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
    _ ≤ ∑' i : ℕ, q^(i + 1) := hg.summable.sum_le_tsum _ (fun i _ => pow_nonneg hq _)
    _ = q / (1 - q) := hg.tsum_eq

def dampedProduct (c : ℕ → ℝ) (d : ℕ) (q : ℝ) (j : Fin d → ℕ) : ℝ :=
  q^(∑ i, j i) * orderedProduct c d j

def momentProduct (c : ℕ → ℝ) (d : ℕ) (q : ℝ) (j : Fin d → ℕ) : ℝ :=
  ((∑ i, j i : ℕ) : ℝ) * q^(∑ i, j i) * orderedProduct c d j

theorem dampedProduct_sum_bound (c : ℕ → ℝ) (hc : Summable c) (hc0 : ∀ n, 0 ≤ c n)
    (d : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (dampedProduct c d q) ∧ ∑' j, dampedProduct c d q j ≤ (∑' n, c n)^d := by
  have hn (j : Fin d → ℕ) : 0 ≤ dampedProduct c d q j :=
    mul_nonneg (pow_nonneg hq _) (orderedProduct_nonneg c hc0 d j)
  have hb (j : Fin d → ℕ) : dampedProduct c d q j ≤ orderedProduct c d j := by
    exact mul_le_of_le_one_left (orderedProduct_nonneg c hc0 d j) (geometric_pow_le_one q hq hq1 _)
  have hs := Summable.of_nonneg_of_le hn hb (orderedProduct_summable c hc hc0 d)
  exact ⟨hs,(hs.tsum_le_tsum hb (orderedProduct_summable c hc hc0 d)).trans_eq
    (orderedProduct_tsum c hc hc0 d)⟩

/-- Stronger than the paper's d-fold bound:no input-order moment
summability at radius R is assumed. The smaller radius supplies the gain. -/
theorem momentProduct_sum_bound (c : ℕ → ℝ) (hc : Summable c) (hc0 : ∀ n, 0 ≤ c n)
    (d : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (momentProduct c d q) ∧
      ∑' j, momentProduct c d q j ≤ (q / (1 - q)) * (∑' n, c n)^d := by
  have hn (j : Fin d → ℕ) : 0 ≤ momentProduct c d q j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)) (orderedProduct_nonneg c hc0 d j)
  have hb (j : Fin d → ℕ) : momentProduct c d q j ≤ (q / (1 - q)) * orderedProduct c d j :=
    mul_le_mul_of_nonneg_right (geometric_moment_pointwise q hq hq1 _) (orderedProduct_nonneg c hc0 d j)
  have hs := Summable.of_nonneg_of_le hn hb ((orderedProduct_summable c hc hc0 d).mul_left (q / (1 - q)))
  refine ⟨hs,(hs.tsum_le_tsum hb ((orderedProduct_summable c hc hc0 d).mul_left _)).trans_eq ?_⟩
  rw [(orderedProduct_summable c hc hc0 d).tsum_mul_left,orderedProduct_tsum c hc hc0 d]

/-- The actual r=k+2d-3 coefficient factor,without dropping ordered positions. -/
def rankProduct (c : ℕ → ℝ) (d : ℕ) (q : ℝ) (j : Fin d → ℕ) : ℝ :=
  (((∑ i, j i) + (2 * d - 3) : ℕ) : ℝ) * q^(∑ i, j i) * orderedProduct c d j

theorem rankProduct_sum_bound (c : ℕ → ℝ) (hc : Summable c) (hc0 : ∀ n, 0 ≤ c n)
    (d : ℕ) (hd : 2 ≤ d) (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (rankProduct c d q) ∧
      ∑' j, rankProduct c d q j ≤ (d : ℝ) * (2 + q / (1 - q)) * (∑' n, c n)^d := by
  have ha : 0 ≤ q / (1 - q) := div_nonneg hq (by linarith)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdc : ((2 * d - 3 : ℕ) : ℝ) ≤ 2 * d := by exact_mod_cast Nat.sub_le (2 * d) 3
  have hn (j : Fin d → ℕ) : 0 ≤ rankProduct c d q j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)) (orderedProduct_nonneg c hc0 d j)
  have hb (j : Fin d → ℕ) : rankProduct c d q j ≤
      ((d : ℝ) * (2 + q / (1 - q))) * orderedProduct c d j := by
    have hm := geometric_moment_pointwise q hq hq1 (∑ i, j i)
    have hp := mul_le_mul_of_nonneg_left (geometric_pow_le_one q hq hq1 (∑ i, j i))
      (Nat.cast_nonneg (2 * d - 3) : (0 : ℝ) ≤ (2 * d - 3 : ℕ))
    have ham : q / (1 - q) ≤ (d : ℝ) * (q / (1 - q)) := by nlinarith
    have hsum : ((((∑ i, j i) + (2 * d - 3) : ℕ) : ℝ) * q^(∑ i, j i)) ≤
        (d : ℝ) * (2 + q / (1 - q)) := by
      rw [Nat.cast_add,add_mul]
      nlinarith
    exact mul_le_mul_of_nonneg_right hsum (orderedProduct_nonneg c hc0 d j)
  have hs := Summable.of_nonneg_of_le hn hb
    ((orderedProduct_summable c hc hc0 d).mul_left ((d : ℝ) * (2 + q / (1 - q))))
  refine ⟨hs,(hs.tsum_le_tsum hb ((orderedProduct_summable c hc hc0 d).mul_left _)).trans_eq ?_⟩
  rw [(orderedProduct_summable c hc hc0 d).tsum_mul_left,orderedProduct_tsum c hc hc0 d]

/-- The actual record has the complete ordered product sum M^d. -/
theorem actual_input_product_sum (R : ℝ) (hR : 0 < R) (X : Record R) (d : ℕ) :
    HasSum (orderedProduct (inputMass R X) d) (‖X‖^d) := by
  simpa only [inputMass_tsum R hR X] using
    orderedProduct_hasSum (inputMass R X) (inputMass_summable R hR X) (inputMass_nonneg R hR.le X) d

/-- The actual input sum needed by the B.4 nonlinear degree majorant. -/
theorem actual_input_rank_sum (R : ℝ) (hR : 0 < R) (X : Record R) (d : ℕ) (hd : 2 ≤ d)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (rankProduct (inputMass R X) d q) ∧
      ∑' j, rankProduct (inputMass R X) d q j ≤ (d : ℝ) * (2 + q / (1 - q)) * ‖X‖^d := by
  simpa only [inputMass_tsum R hR X] using
    rankProduct_sum_bound (inputMass R X) (inputMass_summable R hR X)
      (inputMass_nonneg R hR.le X) d hd q hq hq1

end ProjectiveTwistorEinsteinGerms.ActualRecordOrderedInputSums
end
