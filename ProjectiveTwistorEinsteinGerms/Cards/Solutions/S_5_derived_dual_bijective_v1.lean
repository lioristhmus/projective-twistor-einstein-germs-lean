module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_support
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_exp_transfer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_bijective

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_derived_dual_bijective_v1.cancel (s F G x : ℂ) (hs : s * s = 1) (hF : F ≠ 0)
    (hG : G ≠ 0) : s * F / G * (s * G / F * x) = x := by
  calc s * F / G * (s * G / F * x) = (s * s) * (F / F) * (G / G) * x := by ring
    _ = x := by rw [hs, div_self hF, div_self hG, one_mul, one_mul, one_mul]

theorem S_5_derived_dual_bijective_v1.sign (r : ℕ) : ((-1 : ℂ) ^ r) * (-1) ^ r = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem S_5_derived_dual_bijective_v1 (hs : T_5_derived_dual_support)
    (he : T_5_derived_dual_exp_transfer) : T_5_derived_dual_bijective := by
  have hs' := hs
  have he' := he
  unfold T_5_derived_dual_support at hs'
  unfold T_5_derived_dual_exp_transfer at he'
  obtain ⟨hs1, hs2⟩ := hs'
  obtain ⟨he1, he2⟩ := he'
  unfold T_5_derived_dual_bijective
  refine ⟨fun c hc => ?_, fun d hd => ?_, fun c => ?_, fun d hd => ?_⟩
  · obtain ⟨hsup, A, B, hA, hB, hcb⟩ := hc
    have h2m : 0 < 2 * max B 1 := by
      have := le_max_right B 1
      linarith
    unfold CechNormalArray CechExpBounded
    exact ⟨hs1 c hsup, A, 2 * max B 1, hA, h2m, he1 c A B hB hsup hcb⟩
  · obtain ⟨hsup, A, B, hA, hB, hdb⟩ := hd
    unfold CechNormalArray CechExpBounded
    exact ⟨hs2 d hsup, 2 ^ 16 * A * B ^ 4, 2 ^ 5 * B,
      mul_nonneg (mul_nonneg (by norm_num) hA) (pow_nonneg hB.le 4),
      mul_pos (by norm_num) hB, he2 d A B hB hsup hdb⟩
  · funext r a j
    have hF : ((Nat.factorial (r + 4 - j) * Nat.factorial j : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    have hG : ((Nat.factorial (r - a) * Nat.factorial a : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    unfold derivedDualInverseArray derivedDualArray
    rw [ite_eq_left (Nat.le_add_left 4 r), Nat.add_sub_cancel]
    unfold derivedDualMultiplier
    exact S_5_derived_dual_bijective_v1.cancel _ _ _ _ (S_5_derived_dual_bijective_v1.sign r) hF hG
  · funext n j a
    by_cases h4 : 4 ≤ n
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
      have hF : ((Nat.factorial (r + 4 - j) * Nat.factorial j : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
      have hG : ((Nat.factorial (r - a) * Nat.factorial a : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
      unfold derivedDualArray
      rw [ite_eq_left h4, Nat.add_sub_cancel]
      unfold derivedDualMultiplier derivedDualInverseArray
      exact S_5_derived_dual_bijective_v1.cancel _ _ _ _ (S_5_derived_dual_bijective_v1.sign r) hG hF
    · have h0 : d n j a = 0 := hd n j a (by
        intro h
        have h' : j ≤ n ∧ (a : ℤ) ≤ (n : ℤ) - 2 - 2 := h
        omega)
      unfold derivedDualArray
      rw [ite_eq_right h4, h0]

end ProjectiveTwistorEinsteinGerms.Cards
