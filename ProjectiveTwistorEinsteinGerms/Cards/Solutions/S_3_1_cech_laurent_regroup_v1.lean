module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_laurent_regroup

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The `h ≥ 0` part of the family, from its `ℕ³`-indexed version. -/
theorem S_3_1_cech_laurent_regroup_v1.north (b : ℕ → ℕ → ℤ → ℂ) (p : CechPt) (AN : ℂ)
    (hAN : HasSum (fun i : ℕ × ℕ × ℕ =>
        b i.1 i.2.1 (i.2.2 : ℤ) * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)) AN) :
    HasSum (fun i : ℕ × ℕ × ℤ => if 0 ≤ i.2.2 then
        b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) else 0) AN := by
  let e : ℕ × ℕ × ℕ → ℕ × ℕ × ℤ := fun i => (i.1, i.2.1, (i.2.2 : ℤ))
  have hinj : Function.Injective e := by
    rintro ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ hxy
    simp only [e, Prod.mk.injEq, Nat.cast_inj] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    rw [h1, h2, h3]
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro x hx
    by_cases h0 : 0 ≤ x.2.2
    · exact (hx ⟨(x.1, x.2.1, x.2.2.toNat), by simp [e, Int.toNat_of_nonneg h0]⟩).elim
    · exact ite_eq_right h0
  · have hfun : ((fun i : ℕ × ℕ × ℤ => if 0 ≤ i.2.2 then
          b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) else 0) ∘ e) =
        fun i : ℕ × ℕ × ℕ =>
          b i.1 i.2.1 (i.2.2 : ℤ) * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) := by
      funext i
      simp [e]
    rw [hfun]
    exact hAN

/-- The weight-`m` pullback of a south monomial. -/
theorem S_3_1_cech_laurent_regroup_v1.south_pull (m : ℤ) (k0 k1 K : ℕ) (p : CechPt)
    (h0 : p.2 ≠ 0) :
    p.2 ^ m * ((cechSouthCoord p).1 0 ^ k0 * (cechSouthCoord p).1 1 ^ k1 *
      (cechSouthCoord p).2 ^ K) =
      p.1 0 ^ k0 * p.1 1 ^ k1 * p.2 ^ (m - ((k0 + k1 : ℕ) : ℤ) - (K : ℤ)) := by
  show p.2 ^ m * ((p.1 0 / p.2) ^ k0 * (p.1 1 / p.2) ^ k1 * p.2⁻¹ ^ K) = _
  rw [zpow_sub₀ h0, zpow_sub₀ h0, zpow_natCast, zpow_natCast, pow_add, div_pow, div_pow,
    inv_pow]
  field_simp

/-- The south part of the family, from the south series. -/
theorem S_3_1_cech_laurent_regroup_v1.south (m : ℤ) (b : ℕ → ℕ → ℤ → ℂ) (p : CechPt)
    (AS : ℂ) (h0 : p.2 ≠ 0)
    (hAS : HasSum (fun i : ℕ × ℕ × ℕ =>
        (if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 then
            b i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) else 0) *
          ((cechSouthCoord p).1 0 ^ i.1 * (cechSouthCoord p).1 1 ^ i.2.1 *
            (cechSouthCoord p).2 ^ i.2.2)) AS) :
    HasSum (fun i : ℕ × ℕ × ℤ =>
        if i.2.2 < 0 ∧ i.2.2 ≤ m - ((i.1 + i.2.1 : ℕ) : ℤ) then
          b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) else 0)
      (p.2 ^ m * AS) := by
  let e : ℕ × ℕ × ℕ → ℕ × ℕ × ℤ :=
    fun i => (i.1, i.2.1, m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ))
  have hinj : Function.Injective e := by
    rintro ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ hxy
    simp only [e, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    subst h1
    subst h2
    have h3' : x3 = y3 := by omega
    rw [h3']
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro x hx
    by_cases hc : x.2.2 < 0 ∧ x.2.2 ≤ m - ((x.1 + x.2.1 : ℕ) : ℤ)
    · refine (hx ⟨(x.1, x.2.1, (m - ((x.1 + x.2.1 : ℕ) : ℤ) - x.2.2).toNat), ?_⟩).elim
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show m - ((x.1 + x.2.1 : ℕ) : ℤ) -
          (((m - ((x.1 + x.2.1 : ℕ) : ℤ) - x.2.2).toNat : ℕ) : ℤ) = x.2.2
      omega
    · exact ite_eq_right hc
  · have hfun : ((fun i : ℕ × ℕ × ℤ =>
          if i.2.2 < 0 ∧ i.2.2 ≤ m - ((i.1 + i.2.1 : ℕ) : ℤ) then
            b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) else 0) ∘ e) =
        fun i : ℕ × ℕ × ℕ => p.2 ^ m *
          ((if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 then
              b i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) else 0) *
            ((cechSouthCoord p).1 0 ^ i.1 * (cechSouthCoord p).1 1 ^ i.2.1 *
              (cechSouthCoord p).2 ^ i.2.2)) := by
      funext i
      show (if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 ∧
            m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) ≤ m - ((i.1 + i.2.1 : ℕ) : ℤ) then
          b i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) *
            (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)))
          else 0) = _
      by_cases hc : m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0
      · rw [ite_eq_left ⟨hc, by omega⟩, ite_eq_left hc,
          ← S_3_1_cech_laurent_regroup_v1.south_pull m i.1 i.2.1 i.2.2 p h0]
        ring
      · rw [ite_eq_right (fun h => hc h.1), ite_eq_right hc]
        ring
    rw [hfun]
    exact hAS.mul_left (p.2 ^ m)

/-- The middle part of the family, regrouped by fiber degree into the normal series. -/
theorem S_3_1_cech_laurent_regroup_v1.middle (m : ℤ) (b : ℕ → ℕ → ℤ → ℂ) (p : CechPt)
    (c : ℕ → ℕ → ℕ → ℂ)
    (hc : ∀ n a j : ℕ, c n a j =
      if a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - m - 2 then b (n - a) a (-(j : ℤ) - 1) else 0)
    (T : ℂ)
    (hT : HasSum (fun i : ℕ × ℕ × ℤ =>
        if i.2.2 < 0 ∧ m - ((i.1 + i.2.1 : ℕ) : ℤ) < i.2.2 then
          b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) else 0) T) :
    HasSum (fun n : ℕ => cechNormalTerm m c n p) T := by
  have key : ∀ n a j : ℕ, a ≤ n → (j : ℤ) ≤ (n : ℤ) - m - 2 →
      (if -(j : ℤ) - 1 < 0 ∧ m - ((n - a + a : ℕ) : ℤ) < -(j : ℤ) - 1 then
          b (n - a) a (-(j : ℤ) - 1) *
            (p.1 0 ^ (n - a) * p.1 1 ^ a * p.2 ^ (-(j : ℤ) - 1)) else 0) =
        c n a j * cechNormalMonomial n a j p := by
    intro n a j ha hj
    rw [Nat.sub_add_cancel ha,
      ite_eq_left (show -(j : ℤ) - 1 < 0 ∧ m - ((n : ℕ) : ℤ) < -(j : ℤ) - 1 by omega),
      hc, ite_eq_left ⟨ha, hj⟩]
    rfl
  have zero : ∀ n a j : ℕ, ¬ (a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - m - 2) → c n a j = 0 := by
    intro n a j h
    rw [hc, ite_eq_right h]
  have surv : ∀ n a j : ℕ, c n a j * cechNormalMonomial n a j p ≠ 0 →
      a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - m - 2 := by
    intro n a j hx
    by_contra h
    exact hx (by rw [zero n a j h, zero_mul])
  have hg : HasSum (fun x : (Σ _ : ℕ, ℕ × ℕ) =>
      c x.1 x.2.1 x.2.2 * cechNormalMonomial x.1 x.2.1 x.2.2 p) T := by
    refine (hasSum_iff_hasSum_of_ne_zero_bij
      (g := fun x : (Σ _ : ℕ, ℕ × ℕ) =>
        c x.1 x.2.1 x.2.2 * cechNormalMonomial x.1 x.2.1 x.2.2 p)
      (fun x => ((x.1.1 - x.1.2.1, x.1.2.1, -(x.1.2.2 : ℤ) - 1) : ℕ × ℕ × ℤ)) ?_ ?_ ?_).1 hT
    · rintro ⟨⟨n, a, j⟩, hx⟩ ⟨⟨n', a', j'⟩, hy⟩ hxy
      have sx := surv n a j hx
      have sy := surv n' a' j' hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      have hn : n = n' := by omega
      have ha : a = a' := h2
      have hj : j = j' := by omega
      subst hn
      subst ha
      subst hj
      rfl
    · rintro ⟨y1, y2, y3⟩ hy
      have hy' : y3 < 0 ∧ m - ((y1 + y2 : ℕ) : ℤ) < y3 := by
        by_contra h
        exact hy (ite_eq_right h)
      have ha : y2 ≤ y1 + y2 := Nat.le_add_left y2 y1
      have hj : (((-y3 - 1).toNat : ℕ) : ℤ) ≤ ((y1 + y2 : ℕ) : ℤ) - m - 2 := by omega
      have hiy : ((y1 + y2 - y2, y2, -(((-y3 - 1).toNat : ℕ) : ℤ) - 1) : ℕ × ℕ × ℤ) =
          (y1, y2, y3) := by
        refine Prod.ext (Nat.add_sub_cancel y1 y2) (Prod.ext rfl ?_)
        show -(((-y3 - 1).toNat : ℕ) : ℤ) - 1 = y3
        omega
      refine ⟨⟨⟨y1 + y2, (y2, (-y3 - 1).toNat)⟩, ?_⟩, hiy⟩
      intro hzero
      apply hy
      rw [← hiy]
      exact (key (y1 + y2) y2 ((-y3 - 1).toNat) ha hj).trans hzero
    · rintro ⟨⟨n, a, j⟩, hx⟩
      have sx := surv n a j hx
      exact key n a j sx.1 sx.2
  refine hg.sigma (fun n => ?_)
  have hfin : HasSum (fun y : ℕ × ℕ => c n y.1 y.2 * cechNormalMonomial n y.1 y.2 p)
      (∑ y ∈ Finset.range (n + 1) ×ˢ Finset.range (cechJCount m n),
        c n y.1 y.2 * cechNormalMonomial n y.1 y.2 p) := by
    refine hasSum_sum_of_ne_finset_zero (fun y hy => ?_)
    have hns : ¬ (y.1 ≤ n ∧ (y.2 : ℤ) ≤ (n : ℤ) - m - 2) := by
      intro h
      apply hy
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      unfold cechJCount
      omega
    show c n y.1 y.2 * cechNormalMonomial n y.1 y.2 p = 0
    rw [zero n y.1 y.2 hns, zero_mul]
  rw [Finset.sum_product] at hfin
  exact hfin

theorem S_3_1_cech_laurent_regroup_v1 : T_3_1_cech_laurent_regroup := by
  unfold T_3_1_cech_laurent_regroup
  intro m b p G AN AS h0 hG hAN hAS
  have hN := S_3_1_cech_laurent_regroup_v1.north b p AN hAN
  have hS := S_3_1_cech_laurent_regroup_v1.south m b p AS h0 hAS
  have hM := (hG.sub hN).sub hS
  have hfun : (fun i : ℕ × ℕ × ℤ =>
        b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) -
          (if 0 ≤ i.2.2 then
            b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) else 0) -
          (if i.2.2 < 0 ∧ i.2.2 ≤ m - ((i.1 + i.2.1 : ℕ) : ℤ) then
            b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) else 0)) =
      fun i : ℕ × ℕ × ℤ =>
        if i.2.2 < 0 ∧ m - ((i.1 + i.2.1 : ℕ) : ℤ) < i.2.2 then
          b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) else 0 := by
    funext i
    split_ifs <;> first | omega | ring1
  have hM' : HasSum (fun i : ℕ × ℕ × ℤ =>
        if i.2.2 < 0 ∧ m - ((i.1 + i.2.1 : ℕ) : ℤ) < i.2.2 then
          b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) else 0)
      (G - p.2 ^ m * AS - AN) := by
    have hval : G - p.2 ^ m * AS - AN = G - AN - p.2 ^ m * AS := by ring
    rw [hval, ← hfun]
    exact hM
  exact S_3_1_cech_laurent_regroup_v1.middle m b p _ (fun _ _ _ => rfl) _ hM'

end ProjectiveTwistorEinsteinGerms.Cards
