module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_support
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_exp_transfer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_bijective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_family
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_derived_dual_family_v1 (hs : T_5_derived_dual_support)
    (he : T_5_derived_dual_exp_transfer) (hb : T_5_derived_dual_bijective) :
    T_5_derived_dual_family := by
  have hs' := hs
  have he' := he
  have hb' := hb
  unfold T_5_derived_dual_support at hs'
  unfold T_5_derived_dual_exp_transfer at he'
  unfold T_5_derived_dual_bijective at hb'
  obtain ⟨hs1, hs2⟩ := hs'
  obtain ⟨he1, he2⟩ := he'
  obtain ⟨_, _, hb3, _⟩ := hb'
  unfold T_5_derived_dual_family
  intro k T c
  unfold IsCechHoloArrayFamily
  constructor
  · rintro ⟨hT, hsup, ⟨A, B, hA, hB, hcb⟩, hdiff⟩
    have h2m : 0 < 2 * max B 1 := by
      have := le_max_right B 1
      linarith
    refine ⟨hT, fun t ht => hs1 (c t) (hsup t ht),
      ⟨A, 2 * max B 1, hA, h2m, fun t ht => he1 (c t) A B hB (hsup t ht) (hcb t ht)⟩,
      fun n j a => ?_⟩
    by_cases h4 : 4 ≤ n
    · refine ((hdiff (n - 4) a j).const_mul (derivedDualMultiplier (n - 4) a j)).congr ?_
      intro t _
      unfold derivedDualArray
      exact ite_eq_left h4
    · refine (differentiableOn_const (0 : ℂ)).congr ?_
      intro t _
      unfold derivedDualArray
      exact ite_eq_right h4
  · rintro ⟨hT, hsup, ⟨A, B, hA, hB, hcb⟩, hdiff⟩
    have hc : ∀ t, derivedDualInverseArray (derivedDualArray (c t)) = c t := fun t => hb3 (c t)
    refine ⟨hT, fun t ht => ?_,
      ⟨2 ^ 16 * A * B ^ 4, 2 ^ 5 * B,
        mul_nonneg (mul_nonneg (by norm_num) hA) (pow_nonneg hB.le 4),
        mul_pos (by norm_num) hB, fun t ht r a j => ?_⟩, fun r a j => ?_⟩
    · rw [← hc t]
      exact hs2 _ (hsup t ht)
    · rw [← hc t]
      exact he2 _ A B hB (hsup t ht) (hcb t ht) r a j
    · refine ((hdiff (r + 4) j a).const_mul
        ((-1) ^ r * ((Nat.factorial (r + 4 - j) * Nat.factorial j : ℕ) : ℂ) /
          ((Nat.factorial (r - a) * Nat.factorial a : ℕ) : ℂ))).congr ?_
      intro t _
      exact (congrFun (congrFun (congrFun (hc t) r) a) j).symm

end ProjectiveTwistorEinsteinGerms.Cards
