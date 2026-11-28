module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordOrderedInputSums

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualRecordIndependentInputSums

open ActualGroupedAnalyticRecordSpace ActualGroupedWeightedCoefficient ActualRecordOrderedInputSums
open scoped BigOperators

/-- Independent original input mass sequence at each ordered position. -/
def independentProduct {d : ℕ} (c : Fin d → ℕ → ℝ) (j : Fin d → ℕ) : ℝ :=
  ∏ i, c i (j i)

theorem independentProduct_nonneg {d : ℕ} (c : Fin d → ℕ → ℝ) (hc : ∀ i n, 0 ≤ c i n)
    (j : Fin d → ℕ) : 0 ≤ independentProduct c j :=
  Finset.prod_nonneg (fun i _ => hc i (j i))

/-- Infinite ordered-Pi summation with genuinely independent inputs,
including zero masses,degree zero,and every repeated ordered label. -/
theorem independentProduct_hasSum (d : ℕ) (c : Fin d → ℕ → ℝ)
    (hc : ∀ i, Summable (c i)) (hc0 : ∀ i n, 0 ≤ c i n) :
    HasSum (independentProduct c) (∏ i, ∑' n, c i n) := by
  revert c
  induction d with
  | zero =>
      intro c hc hc0
      let : Subsingleton (Fin 0 → ℕ) := ⟨fun f g => funext (fun i => Fin.elim0 i)⟩
      let : Fintype (Fin 0 → ℕ) := Fintype.ofSubsingleton (fun i => Fin.elim0 i)
      simpa [independentProduct] using (hasSum_fintype (independentProduct c))
  | succ d IH =>
      intro c hc hc0
      have ht := IH (fun i => c i.succ) (fun i => hc i.succ) (fun i => hc0 i.succ)
      have hp : Summable (fun p : ℕ × (Fin d → ℕ) => c 0 p.1 *
          independentProduct (fun i => c i.succ) p.2) :=
        (hc 0).mul_of_nonneg ht.summable (hc0 0)
          (independentProduct_nonneg _ (fun i => hc0 i.succ))
      have hm := (hc 0).hasSum.mul ht hp
      have he := (splitWord d).hasSum_iff.mpr hm
      have hf : (fun j : Fin (d+1) → ℕ => c 0 (j 0) *
          independentProduct (fun i => c i.succ) (fun i => j i.succ)) = independentProduct c := by
        funext j
        exact (Fin.prod_univ_succ (fun i => c i (j i))).symm
      change HasSum (fun j : Fin (d+1) → ℕ => c 0 (j 0) *
        independentProduct (fun i => c i.succ) (fun i => j i.succ)) _ at he
      rw [hf] at he
      simpa only [Fin.prod_univ_succ] using he

theorem independentProduct_summable {d : ℕ} (c : Fin d → ℕ → ℝ)
    (hc : ∀ i, Summable (c i)) (hc0 : ∀ i n, 0 ≤ c i n) : Summable (independentProduct c) :=
  (independentProduct_hasSum d c hc hc0).summable

theorem independentProduct_tsum {d : ℕ} (c : Fin d → ℕ → ℝ)
    (hc : ∀ i, Summable (c i)) (hc0 : ∀ i n, 0 ≤ c i n) :
    ∑' j, independentProduct c j = ∏ i, ∑' n, c i n :=
  (independentProduct_hasSum d c hc hc0).tsum_eq

def independentRank {d : ℕ} (c : Fin d → ℕ → ℝ) (q : ℝ) (j : Fin d → ℕ) : ℝ :=
  (((∑ i, j i)+(2*d-3) : ℕ) : ℝ) * q^(∑ i, j i) * independentProduct c j

theorem independentRank_sum_bound (d : ℕ) (c : Fin d → ℕ → ℝ)
    (hc : ∀ i, Summable (c i)) (hc0 : ∀ i n, 0 ≤ c i n) (hd : 2 ≤ d)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (independentRank c q) ∧
      ∑' j, independentRank c q j ≤ (d : ℝ) * (2+q/(1-q)) * (∏ i, ∑' n, c i n) := by
  have ha : 0 ≤ q/(1-q) := div_nonneg hq (by linarith)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdc : ((2*d-3 : ℕ) : ℝ) ≤ 2*d := by exact_mod_cast Nat.sub_le (2*d) 3
  have hn (j : Fin d → ℕ) : 0 ≤ independentRank c q j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))
      (independentProduct_nonneg c hc0 j)
  have hb (j : Fin d → ℕ) : independentRank c q j ≤
      ((d : ℝ)*(2+q/(1-q))) * independentProduct c j := by
    have hm := geometric_moment_pointwise q hq hq1 (∑ i, j i)
    have hp := mul_le_mul_of_nonneg_left (geometric_pow_le_one q hq hq1 (∑ i, j i))
      (Nat.cast_nonneg (2*d-3) : (0 : ℝ) ≤ (2*d-3 : ℕ))
    have ham : q/(1-q) ≤ (d : ℝ)*(q/(1-q)) := by nlinarith
    have hsum : ((((∑ i, j i)+(2*d-3) : ℕ) : ℝ)*q^(∑ i, j i)) ≤
        (d : ℝ)*(2+q/(1-q)) := by
      rw [Nat.cast_add,add_mul]
      nlinarith
    exact mul_le_mul_of_nonneg_right hsum (independentProduct_nonneg c hc0 j)
  have hs := Summable.of_nonneg_of_le hn hb
    ((independentProduct_summable c hc hc0).mul_left ((d : ℝ)*(2+q/(1-q))))
  refine ⟨hs,(hs.tsum_le_tsum hb ((independentProduct_summable c hc hc0).mul_left _)).trans_eq ?_⟩
  rw [(independentProduct_summable c hc hc0).tsum_mul_left,independentProduct_tsum c hc hc0]

theorem actual_independent_product_sum (R : ℝ) (hR : 0 < R) (d : ℕ) (V : Fin d → Record R) :
    HasSum (independentProduct (fun i => inputMass R (V i))) (∏ i, ‖V i‖) := by
  simpa only [inputMass_tsum R hR] using independentProduct_hasSum d (fun i => inputMass R (V i))
    (fun i => inputMass_summable R hR (V i)) (fun i => inputMass_nonneg R hR.le (V i))

theorem actual_independent_rank_sum (R : ℝ) (hR : 0 < R) (d : ℕ) (V : Fin d → Record R)
    (hd : 2 ≤ d) (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (independentRank (fun i => inputMass R (V i)) q) ∧
      ∑' j, independentRank (fun i => inputMass R (V i)) q j ≤
        (d : ℝ)*(2+q/(1-q))*(∏ i, ‖V i‖) := by
  simpa only [inputMass_tsum R hR] using independentRank_sum_bound d (fun i => inputMass R (V i))
    (fun i => inputMass_summable R hR (V i)) (fun i => inputMass_nonneg R hR.le (V i)) hd q hq hq1

/-- One genuine variation slot;all other original positions may be different
records with norm at most M,including mixed X/Y telescoping profiles. -/
theorem one_slot_product_bound {R : ℝ} {d : ℕ} (V : Fin d → Record R) (i : Fin d) (M : ℝ)
    (hV : ∀ k, k ≠ i → ‖V k‖ ≤ M) : (∏ k, ‖V k‖) ≤ ‖V i‖ * M^(d-1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ‖V k‖) (Finset.mem_univ i)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    (∏ k ∈ Finset.univ.erase i, ‖V k‖) ≤ ∏ _k ∈ Finset.univ.erase i, M :=
      Finset.prod_le_prod₀ (fun k _ => norm_nonneg (V k))
        (fun k hk => hV k (Finset.mem_erase.mp hk).1)
    _ = M^(d-1) := by simp

theorem actual_one_slot_rank_sum (R : ℝ) (hR : 0 < R) (d : ℕ) (V : Fin d → Record R)
    (hd : 2 ≤ d) (i : Fin d) (M : ℝ) (hV : ∀ k, k ≠ i → ‖V k‖ ≤ M)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (independentRank (fun k => inputMass R (V k)) q) ∧
      ∑' j, independentRank (fun k => inputMass R (V k)) q j ≤
        (d : ℝ)*(2+q/(1-q))*(‖V i‖*M^(d-1)) := by
  have h := actual_independent_rank_sum R hR d V hd q hq hq1
  have hden : 0 ≤ 1-q := by linarith
  have hC : 0 ≤ (d : ℝ)*(2+q/(1-q)) := by positivity
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left (one_slot_product_bound V i M hV) hC)⟩

end ProjectiveTwistorEinsteinGerms.ActualRecordIndependentInputSums
end
