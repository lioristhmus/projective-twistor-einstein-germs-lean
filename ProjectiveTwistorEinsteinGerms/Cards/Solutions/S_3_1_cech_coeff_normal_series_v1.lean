module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_normal_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_monomial
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The normal term at a point with explicit fiber coordinates. -/
theorem S_3_1_cech_coeff_normal_series_v1.term (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ) (k : ℕ)
    (x y z : ℂ) :
    cechNormalTerm m c k (![x, y], z) = ∑ a' ∈ Finset.range (k + 1),
      ∑ j' ∈ Finset.range (cechJCount m k), c k a' j' * (x ^ (k - a') * y ^ a' * z ^ (-(j' : ℤ) - 1)) :=
  rfl

theorem S_3_1_cech_coeff_normal_series_v1.contMono (r : ℝ) (_hr : 0 < r) (k a' j' : ℕ) (b : ℂ) :
    Continuous (fun θ : ℝ × ℝ × ℝ => b * (circleMap 0 r θ.1 ^ (k - a') *
      circleMap 0 r θ.2.1 ^ a' * circleMap 0 1 θ.2.2 ^ (-(j' : ℤ) - 1))) := by
  have c0 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 r θ.1) :=
    (continuous_circleMap 0 r).comp continuous_fst
  have c1 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 r θ.2.1) :=
    (continuous_circleMap 0 r).comp (continuous_fst.comp continuous_snd)
  have c2 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 1 θ.2.2) :=
    (continuous_circleMap 0 1).comp (continuous_snd.comp continuous_snd)
  exact continuous_const.mul (((c0.pow _).mul (c1.pow _)).mul
    (c2.zpow₀ _ (fun _ => Or.inl (circleMap_ne_center one_ne_zero))))

theorem S_3_1_cech_coeff_normal_series_v1.normMono (r : ℝ) (hr : 0 < r) (k a' j' : ℕ)
    (ha : a' ≤ k) (b : ℂ) (θ0 θ1 θ2 : ℝ) :
    ‖b * (circleMap 0 r θ0 ^ (k - a') * circleMap 0 r θ1 ^ a' * circleMap 0 1 θ2 ^ (-(j' : ℤ) - 1))‖
      = ‖b‖ * r ^ k := by
  simp only [norm_mul, norm_pow, norm_zpow, norm_circleMap_zero, abs_of_pos hr, abs_one,
    one_zpow, mul_one]
  rw [← pow_add, Nat.sub_add_cancel ha]

/-- Linearity of the coefficient functional over finite sums. -/
theorem S_3_1_cech_coeff_normal_series_v1.fsum (hlin : T_3_1_cech_coeff_linear) (r : ℝ)
    (hr : 0 < r) (n a : ℕ) (h : ℤ) {β : Type} [DecidableEq β] (s : Finset β)
    (Fb : β → CechPt → ℂ)
    (hc : ∀ b, Continuous (fun θ : ℝ × ℝ × ℝ =>
      Fb b (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 1 θ.2.2))) :
    cechCoeff r 1 n a h (fun p => ∑ b ∈ s, Fb b p) = ∑ b ∈ s, cechCoeff r 1 n a h (Fb b) := by
  have hl := hlin
  unfold T_3_1_cech_coeff_linear at hl
  induction s using Finset.induction_on with
  | empty =>
    have h0 := (hl r 1 n a h hr one_pos).1 0 (fun _ => 0)
    simpa using h0
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    rw [(hl r 1 n a h hr one_pos).2 (Fb b) (fun p => ∑ x ∈ s, Fb x p) (hc b)
      (continuous_finsetSum _ (fun x _ => hc x)), ih]

theorem S_3_1_cech_coeff_normal_series_v1.coeffTerm (hlin : T_3_1_cech_coeff_linear)
    (hmono : T_3_1_cech_coeff_monomial) (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ) (r : ℝ) (hr : 0 < r)
    (n a j k : ℕ) (han : a ≤ n) :
    cechCoeff r 1 n a (-(j : ℤ) - 1) (cechNormalTerm m c k) =
      ∑ a' ∈ Finset.range (k + 1), ∑ j' ∈ Finset.range (cechJCount m k),
        c k a' j' * (if n = k ∧ a = a' ∧ (-(j : ℤ) - 1) = -(j' : ℤ) - 1 then 1 else 0) := by
  have hl := hlin
  unfold T_3_1_cech_coeff_linear at hl
  have hm := hmono
  unfold T_3_1_cech_coeff_monomial at hm
  have cJ : ∀ a' j', Continuous (fun θ : ℝ × ℝ × ℝ =>
      c k a' j' * cechNormalMonomial k a' j'
        (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 1 θ.2.2)) :=
    fun a' j' => S_3_1_cech_coeff_normal_series_v1.contMono r hr k a' j' (c k a' j')
  have cA : ∀ a', Continuous (fun θ : ℝ × ℝ × ℝ =>
      ∑ j' ∈ Finset.range (cechJCount m k), c k a' j' * cechNormalMonomial k a' j'
        (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 1 θ.2.2)) :=
    fun a' => continuous_finsetSum _ (fun j' _ => cJ a' j')
  show cechCoeff r 1 n a _ (fun p => ∑ a' ∈ Finset.range (k + 1),
    ∑ j' ∈ Finset.range (cechJCount m k), c k a' j' * cechNormalMonomial k a' j' p) = _
  rw [S_3_1_cech_coeff_normal_series_v1.fsum hlin r hr n a _ (Finset.range (k + 1))
    (fun a' p => ∑ j' ∈ Finset.range (cechJCount m k), c k a' j' * cechNormalMonomial k a' j' p)
    cA]
  refine Finset.sum_congr rfl (fun a' ha' => ?_)
  rw [S_3_1_cech_coeff_normal_series_v1.fsum hlin r hr n a _ (Finset.range (cechJCount m k))
    (fun j' p => c k a' j' * cechNormalMonomial k a' j' p) (cJ a')]
  refine Finset.sum_congr rfl (fun j' _ => ?_)
  rw [(hl r 1 n a _ hr one_pos).1 (c k a' j') (cechNormalMonomial k a' j')]
  congr 1
  exact hm r 1 hr one_pos n a _ k a' _ han (Finset.mem_range_succ_iff.1 ha')

theorem S_3_1_cech_coeff_normal_series_v1.value (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ)
    (hsupp : CechSupported m c) (n a j k : ℕ) (han : a ≤ n) :
    (∑ a' ∈ Finset.range (k + 1), ∑ j' ∈ Finset.range (cechJCount m k),
      c k a' j' * (if n = k ∧ a = a' ∧ (-(j : ℤ) - 1) = -(j' : ℤ) - 1 then (1 : ℂ) else 0)) =
      if k = n then c n a j else 0 := by
  by_cases hk : n = k
  · rw [← hk, ite_eq_left rfl, Finset.sum_eq_single a]
    · by_cases hj : j < cechJCount m n
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne
          have hne' : (-(j : ℤ) - 1) ≠ -(j' : ℤ) - 1 := by omega
          simp [hne']
        · intro hjn
          exact absurd (Finset.mem_range.2 hj) hjn
      · rw [Finset.sum_eq_zero]
        · refine (hsupp n a j (fun hs => hj ?_)).symm
          have h2 := hs.2
          simp only [cechJCount]
          omega
        · intro j' hj'
          have hlt := Finset.mem_range.1 hj'
          have hne' : (-(j : ℤ) - 1) ≠ -(j' : ℤ) - 1 := by omega
          simp [hne']
    · intro a' _ hne
      refine Finset.sum_eq_zero (fun j' _ => ?_)
      have hne' : a ≠ a' := fun h => hne h.symm
      simp [hne']
    · intro han'
      exact absurd (Finset.mem_range_succ_iff.2 han) han'
  · rw [ite_eq_right (fun h => hk h.symm)]
    refine Finset.sum_eq_zero (fun a' _ => Finset.sum_eq_zero (fun j' _ => ?_))
    simp [hk]

theorem S_3_1_cech_coeff_normal_series_v1 (hsum : T_3_1_cech_coeff_hasSum)
    (hlin : T_3_1_cech_coeff_linear) (hmono : T_3_1_cech_coeff_monomial) :
    T_3_1_cech_coeff_normal_series := by
  have hs := hsum
  unfold T_3_1_cech_coeff_hasSum at hs
  unfold T_3_1_cech_coeff_normal_series
  intro m c A B r hsupp hB hc hr hBr n a j han
  have hA : 0 ≤ A := by
    have h0 := (norm_nonneg _).trans (hc 0 0 0)
    simpa using h0
  set x : ℝ := B * r with hx
  have hx0 : 0 ≤ x := (mul_pos hB hr).le
  have hx1 : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx0]; exact hBr
  set M : ℝ := (cechJCount m 0 : ℝ) with hM
  set u : ℕ → ℝ := fun k => ((k : ℝ) + 1) * ((cechJCount m k : ℝ) * (A * x ^ k)) with hu
  have hbound : ∀ (k : ℕ) (θ0 θ1 θ2 : ℝ),
      ‖cechNormalTerm m c k (![circleMap 0 r θ0, circleMap 0 r θ1], circleMap 0 1 θ2)‖ ≤ u k := by
    intro k θ0 θ1 θ2
    rw [S_3_1_cech_coeff_normal_series_v1.term]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun a' _ => norm_sum_le _ _)).trans ?_
    have hterm : ∀ a' ∈ Finset.range (k + 1), ∀ j' ∈ Finset.range (cechJCount m k),
        ‖c k a' j' * (circleMap 0 r θ0 ^ (k - a') * circleMap 0 r θ1 ^ a' *
          circleMap 0 1 θ2 ^ (-(j' : ℤ) - 1))‖ ≤ A * x ^ k := by
      intro a' ha' j' _
      rw [S_3_1_cech_coeff_normal_series_v1.normMono r hr k a' j'
        (Finset.mem_range_succ_iff.1 ha'), hx, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc k a' j') (pow_nonneg hr.le k)
    refine (Finset.sum_le_sum (fun a' ha' => Finset.sum_le_sum (hterm a' ha'))).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hu, Nat.cast_add, Nat.cast_one,
      le_refl]
  have hsumm : Summable u := by
    have s0 := summable_pow_mul_geometric_of_norm_lt_one 0 hx1
    have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 hx1
    have s2 := summable_pow_mul_geometric_of_norm_lt_one 2 hx1
    have S : Summable (fun k : ℕ => A * (((k : ℝ) + 1) * ((k : ℝ) + M) * x ^ k)) :=
      (((s2.add (s1.mul_left (M + 1))).add (s0.mul_left M)).mul_left A).congr
        (fun k => by ring)
    refine S.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    · exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hA (pow_nonneg hx0 _)))
    · have hJ : (cechJCount m k : ℝ) ≤ (k : ℝ) + M := by
        have hJn : cechJCount m k ≤ k + cechJCount m 0 := by
          simp only [cechJCount]
          omega
        rw [hM]
        exact_mod_cast hJn
      have hAx : 0 ≤ A * x ^ k * ((k : ℝ) + 1) :=
        mul_nonneg (mul_nonneg hA (pow_nonneg hx0 _)) (by positivity)
      calc ((k : ℝ) + 1) * ((cechJCount m k : ℝ) * (A * x ^ k))
          = A * x ^ k * ((k : ℝ) + 1) * (cechJCount m k : ℝ) := by ring
        _ ≤ A * x ^ k * ((k : ℝ) + 1) * ((k : ℝ) + M) := mul_le_mul_of_nonneg_left hJ hAx
        _ = A * (((k : ℝ) + 1) * ((k : ℝ) + M) * x ^ k) := by ring
  have hcont : ∀ k, Continuous (fun θ : ℝ × ℝ × ℝ =>
      cechNormalTerm m c k (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 1 θ.2.2)) := by
    intro k
    simp only [S_3_1_cech_coeff_normal_series_v1.term]
    exact continuous_finsetSum _ (fun a' _ => continuous_finsetSum _ (fun j' _ =>
      S_3_1_cech_coeff_normal_series_v1.contMono r hr k a' j' (c k a' j')))
  have hlim : ∀ θ0 θ1 θ2 : ℝ,
      HasSum (fun k => cechNormalTerm m c k (![circleMap 0 r θ0, circleMap 0 r θ1], circleMap 0 1 θ2))
        (cechNormalSeries m c (![circleMap 0 r θ0, circleMap 0 r θ1], circleMap 0 1 θ2)) :=
    fun θ0 θ1 θ2 => (Summable.of_norm_bounded hsumm (fun k => hbound k θ0 θ1 θ2)).hasSum
  have H := hs ℕ r 1 (fun k => cechNormalTerm m c k) (cechNormalSeries m c) u hr one_pos hcont
    hsumm hbound hlim n a (-(j : ℤ) - 1)
  simp only [S_3_1_cech_coeff_normal_series_v1.coeffTerm hlin hmono m c r hr n a j _ han,
    S_3_1_cech_coeff_normal_series_v1.value m c hsupp n a j _ han] at H
  exact H.unique (hasSum_ite_eq n (c n a j))

end ProjectiveTwistorEinsteinGerms.Cards
