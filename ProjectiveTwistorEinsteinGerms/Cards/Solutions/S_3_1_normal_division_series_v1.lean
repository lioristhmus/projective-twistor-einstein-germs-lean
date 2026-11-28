module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_normal_division_series

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_normal_division_series_v1.normalDivisionTerm (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ) (n : ℕ) (p : CechPt) :
    cechNormalTerm m c (n+1) p =
      p.1 0 * cechNormalTerm (m-1) (normalDivisionArray false c) n p +
      p.1 1 * cechNormalTerm (m-1) (normalDivisionArray true c) n p := by
  have cnt : cechJCount m (n+1) = cechJCount (m-1) n := by
    unfold cechJCount
    congr 1
    push_cast
    ring
  unfold cechNormalTerm
  rw [cnt,Finset.sum_range_succ _ (n+1)]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have h := Finset.mem_range.mp ha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have de : n + 1 - a = n - a + 1 := by omega
    simp [normalDivisionArray,show a ≤ n by omega,cechNormalMonomial,cechFiberMonomial,de,pow_succ]
    ring
  · conv_rhs => enter [2]; rw [Finset.sum_eq_single n (fun b _ hn => by simp [normalDivisionArray,hn]) (by simp)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [normalDivisionArray,cechNormalMonomial,cechFiberMonomial,pow_succ]
    ring

theorem S_3_1_normal_division_series_v1.main {m : ℤ} (hm : -1 ≤ m) (c : ℕ → ℕ → ℕ → ℂ) (p : CechPt)
    (s : ∀ b : Bool, Summable (fun n => cechNormalTerm (m-1) (normalDivisionArray b c) n p)) :
    cechNormalSeries m c p =
      p.1 0 * cechNormalSeries (m-1) (normalDivisionArray false c) p +
      p.1 1 * cechNormalSeries (m-1) (normalDivisionArray true c) p := by
  have zero : cechNormalTerm m c 0 p = 0 := by
    have h : cechJCount m 0 = 0 := by unfold cechJCount; omega
    simp [cechNormalTerm,h]
  have tail := ((s false).hasSum.mul_left (p.1 0)).add ((s true).hasSum.mul_left (p.1 1))
  simp only [← normalDivisionTerm] at tail
  unfold cechNormalSeries
  apply HasSum.tsum_eq
  apply (hasSum_nat_add_iff' 1).1
  simpa [cechNormalSeries,zero] using tail

theorem S_3_1_normal_division_series_v1 : T_3_1_normal_division_series := by
  unfold T_3_1_normal_division_series
  exact S_3_1_normal_division_series_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
