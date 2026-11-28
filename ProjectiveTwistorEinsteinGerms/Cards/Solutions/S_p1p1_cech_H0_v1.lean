module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_polynomial
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_negative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- One factor: the multiplier times the transported monomial is the reversed monomial. -/
theorem S_p1p1_cech_H0_v1.pw (A m : ℕ) (hm : m ≤ A) (i : Bool) (z : ℂ) (hz : z ≠ 0) :
    (if i then z ^ (A : ℤ) else 1) * (if i then z⁻¹ else z) ^ m =
      z ^ (if i then A - m else m) := by
  cases i
  · show 1 * z ^ m = z ^ m
    exact one_mul _
  · show z ^ (A : ℤ) * z⁻¹ ^ m = z ^ (A - m)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, A = m + k := ⟨A - m, by omega⟩
    subst hk
    rw [zpow_natCast, Nat.add_sub_cancel_left, inv_pow, pow_add, mul_comm (z ^ m) (z ^ k),
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hz), mul_one]

theorem S_p1p1_cech_H0_v1 (hglue : T_p1p1_cech_H0_glue) (hpoly : T_p1p1_section_polynomial)
    (hneg : T_p1p1_section_negative) : T_p1p1_cech_H0 := by
  unfold T_p1p1_cech_H0_glue at hglue
  unfold T_p1p1_section_polynomial at hpoly
  unfold T_p1p1_section_negative at hneg
  unfold T_p1p1_cech_H0
  intro a b R f hR hf hcoc
  obtain ⟨s, ⟨hd, h1, h2⟩, hs⟩ := hglue a b R f hR hf hcoc
  by_cases hab : a < 0 ∨ b < 0
  · refine ⟨fun _ _ => 0, fun σ p hp => ?_⟩
    obtain ⟨i, j⟩ := σ
    rw [← hs i j p hp, hneg a b s hab hd h1 h2 i j p]
    simp [p1p1PolyChart]
  simp only [not_or, not_lt] at hab
  obtain ⟨ha0, hb0⟩ := hab
  have ha : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
  have hb : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
  have hA1 : (a + 1).toNat = a.toNat + 1 := by omega
  have hB1 : (b + 1).toNat = b.toNat + 1 := by omega
  have h1' : ∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 →
      s false j p = p.1 ^ ((a.toNat : ℕ) : ℤ) * s true j (p.1⁻¹, p.2) := by
    rw [ha]
    exact h1
  have h2' : ∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 →
      s i false p = p.2 ^ ((b.toNat : ℕ) : ℤ) * s i true (p.1, p.2⁻¹) := by
    rw [hb]
    exact h2
  obtain ⟨C, hC⟩ := hpoly a.toNat b.toNat s hd h1' h2' false false
  -- the swapped transition rules
  have r1 : ∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 →
      s true j p = p.1 ^ ((a.toNat : ℕ) : ℤ) * s false j (p.1⁻¹, p.2) := by
    intro j p hp
    have h := h1' j (p.1⁻¹, p.2) (inv_ne_zero hp)
    simp only [inv_inv, Prod.mk.eta] at h
    rw [h, inv_zpow, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hp), one_mul]
  have r2 : ∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 →
      s i true p = p.2 ^ ((b.toNat : ℕ) : ℤ) * s i false (p.1, p.2⁻¹) := by
    intro i p hp
    have h := h2' i (p.1, p.2⁻¹) (inv_ne_zero hp)
    simp only [inv_inv, Prod.mk.eta] at h
    rw [h, inv_zpow, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hp), one_mul]
  have hff : ∀ (i j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → p.2 ≠ 0 →
      s i j p = (if i then p.1 ^ ((a.toNat : ℕ) : ℤ) else 1) *
        (if j then p.2 ^ ((b.toNat : ℕ) : ℤ) else 1) *
        s false false (if i then p.1⁻¹ else p.1, if j then p.2⁻¹ else p.2) := by
    intro i j p hp1 hp2
    cases i <;> cases j
    · show s false false p = 1 * 1 * s false false (p.1, p.2)
      simp
    · show s false true p = 1 * p.2 ^ ((b.toNat : ℕ) : ℤ) * s false false (p.1, p.2⁻¹)
      rw [one_mul]
      exact r2 false p hp2
    · show s true false p = p.1 ^ ((a.toNat : ℕ) : ℤ) * 1 * s false false (p.1⁻¹, p.2)
      rw [mul_one]
      exact r1 false p hp1
    · show s true true p = p.1 ^ ((a.toNat : ℕ) : ℤ) * p.2 ^ ((b.toNat : ℕ) : ℤ) *
        s false false (p.1⁻¹, p.2⁻¹)
      rw [r1 true p hp1, r2 false (p.1⁻¹, p.2) hp2]
      ring
  refine ⟨C, fun σ p hp => ?_⟩
  obtain ⟨i, j⟩ := σ
  rw [← hs i j p hp]
  have hc1 : Continuous (s i j) := (hd i j).continuous
  have hc2 : Continuous (p1p1PolyChart a b C (i, j)) := by
    unfold p1p1PolyChart
    fun_prop
  have hdense : Dense (({0}ᶜ : Set ℂ) ×ˢ ({0}ᶜ : Set ℂ)) :=
    (dense_compl_singleton (0 : ℂ)).prod (dense_compl_singleton (0 : ℂ))
  refine congrFun (Continuous.ext_on hdense hc1 hc2 (fun q hq => ?_)) p
  have hq1 : q.1 ≠ 0 := hq.1
  have hq2 : q.2 ≠ 0 := hq.2
  rw [hff i j q hq1 hq2, hC, Finset.mul_sum]
  show _ = ∑ m ∈ Finset.range (a + 1).toNat, ∑ n ∈ Finset.range (b + 1).toNat,
    C m n * q.1 ^ (if i then a.toNat - m else m) * q.2 ^ (if j then b.toNat - n else n)
  rw [hA1, hB1]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hm' : m ≤ a.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hn' : n ≤ b.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [← S_p1p1_cech_H0_v1.pw a.toNat m hm' i q.1 hq1,
    ← S_p1p1_cech_H0_v1.pw b.toNat n hn' j q.2 hq2]
  show _ = C m n * ((if i then q.1 ^ ((a.toNat : ℕ) : ℤ) else 1) *
      (if i then q.1⁻¹ else q.1) ^ m) *
    ((if j then q.2 ^ ((b.toNat : ℕ) : ℤ) else 1) * (if j then q.2⁻¹ else q.2) ^ n)
  ring

end ProjectiveTwistorEinsteinGerms.Cards
