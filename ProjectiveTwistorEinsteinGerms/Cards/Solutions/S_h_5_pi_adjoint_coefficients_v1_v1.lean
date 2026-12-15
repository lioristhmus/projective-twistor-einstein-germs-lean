module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_adjoint_coefficients_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

private theorem succCast (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

private theorem facCast (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero n

private theorem binomStep (a : ℂ) (n : ℕ) :
    h5PiBinom a (n+1) * ((n : ℂ)+1) = (a - (n : ℂ)) * h5PiBinom a n := by
  rw [h5PiBinom, div_mul_cancel₀ _ (succCast n)]

private theorem pascal (a : ℂ) (n : ℕ) :
    h5PiBinom (a + 1) (n + 1) = h5PiBinom a (n + 1) + h5PiBinom a n := by
  induction n with
  | zero => simp [h5PiBinom]
  | succ n ih =>
    let N : ℂ := (n : ℂ) + 1
    have hN' : N + 1 ≠ 0 := by
      dsimp [N]
      exact_mod_cast Nat.succ_ne_zero (n+1)
    have hb := binomStep a n
    simp only [h5PiBinom.eq_2 (a + 1) (n+1), h5PiBinom.eq_2 a (n+1), ih, Nat.cast_add, Nat.cast_one]
    change (a + 1 - N) * (h5PiBinom a (n+1) + h5PiBinom a n) / (N+1) =
      (a - N) * h5PiBinom a (n+1) / (N+1) + h5PiBinom a (n+1)
    apply (div_eq_iff hN').2
    rw [add_mul, div_mul_cancel₀ _ hN']
    linear_combination -hb

private theorem pathAdvance (a : ℂ) (b s t : ℕ) :
    ((s : ℂ)+(t : ℂ)+2) * h5PiAdjPath a b (s+1) (t+1) =
      h5PiAdjPath a b s (t+1) +
        (2*((s : ℂ)+1)+(b : ℂ)+(t : ℂ)-2*a) * h5PiAdjPath a b (s+1) t := by
  let c : ℂ := 2*a - (b : ℂ) - ((s : ℂ)+1)
  have hbc := binomStep c t
  have hc : 2*a - (b : ℂ) - (s : ℂ) = c+1 := by dsimp [c]; ring
  unfold h5PiAdjPath
  rw [Nat.factorial_succ]
  push_cast
  rw [hc, pascal]
  field_simp [facCast s, succCast s]
  linear_combination -((-1 : ℂ)^t) * hbc

private theorem zeroBinom (j : ℕ) : h5PiBinom 0 (j+1) = 0 := by
  induction j with
  | zero => simp [h5PiBinom]
  | succ j ih => rw [h5PiBinom,ih,mul_zero,zero_div]

private theorem alternatingSucc (a n : ℂ) (j : ℕ) :
    h5PiAdjAlternating (a+1) n (j+1) =
    h5PiAdjAlternating a n (j+1) - h5PiAdjAlternating a (n-1) j := by
  unfold h5PiAdjAlternating
  rw [Finset.sum_range_succ' (f := fun b =>
    (-1 : ℂ)^b * h5PiBinom (a+1) b * h5PiBinom (n-(b : ℂ)) (j+1-b))]
  rw [Finset.sum_range_succ' (f := fun b =>
    (-1 : ℂ)^b * h5PiBinom a b * h5PiBinom (n-(b : ℂ)) (j+1-b))]
  simp only [pow_succ, pow_zero, h5PiBinom.eq_1, mul_one, one_mul, Nat.cast_zero, sub_zero,
    Nat.sub_zero, Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pascal]
  have hn : n - ((b : ℂ)+1) = n - 1 - (b : ℂ) := by ring
  rw [hn]
  ring

private theorem alternatingEnd (a : ℤ) (n : ℂ) (j : ℕ) :
    h5PiAdjAlternating (a : ℂ) n j = h5PiBinom (n-(a : ℂ)) j := by
  induction j generalizing a n with
  | zero => simp [h5PiAdjAlternating,h5PiBinom]
  | succ j ih =>
    induction a using Int.induction_on generalizing n with
    | zero =>
      unfold h5PiAdjAlternating
      rw [Finset.sum_eq_single 0]
      · simp [h5PiBinom]
      · intro b _ hb
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
        simp [zeroBinom]
      · simp
    | succ a ha =>
      push_cast
      have h₁ : h5PiAdjAlternating (a : ℂ) n (j+1) = h5PiBinom (n - (a : ℂ)) (j+1) := by
        simpa using ha n
      have h₂ : h5PiAdjAlternating (a : ℂ) (n-1) j = h5PiBinom (n-1-(a : ℂ)) j := by
        simpa using ih (a : ℤ) (n-1)
      rw [alternatingSucc, h₁, h₂]
      have hn : n - 1 - (a : ℂ) + 1 = n - (a : ℂ) := by ring
      have hs : n - ((a : ℂ)+1) = n - 1 - (a : ℂ) := by ring
      rw [hs, ← hn, pascal, add_sub_cancel_right]
    | pred a ha =>
      let b : ℤ := -(a : ℤ) - 1
      have hb : (b : ℂ) + 1 = -(a : ℂ) := by dsimp [b]; push_cast; ring
      have step := alternatingSucc (b : ℂ) n j
      rw [hb] at step
      rw [show h5PiAdjAlternating (b : ℂ) n (j+1) =
            h5PiAdjAlternating (-(a : ℂ)) n (j+1) +
              h5PiAdjAlternating (b : ℂ) (n-1) j by linear_combination -step]
      have h₁ : h5PiAdjAlternating (-(a : ℂ)) n (j+1) =
          h5PiBinom (n - (-(a : ℂ))) (j+1) := by
        simpa using ha n
      rw [h₁, ih b]
      have hn : n - 1 - (b : ℂ) = n - (-(a : ℂ)) := by
        dsimp [b]; push_cast; ring
      have hs : n - (b : ℂ) = n - (-(a : ℂ)) + 1 := by
        dsimp [b]; push_cast; ring
      rw [hn, hs, pascal]

theorem S_h_5_pi_adjoint_coefficients_v1_v1 : T_h_5_pi_adjoint_coefficients_v1 := by
  refine ⟨?_,?_,?_,pathAdvance,alternatingEnd⟩
  · intro a b
    simp [h5PiAdjPath,h5PiBinom]
  · intro a b s
    simp [h5PiAdjPath,h5PiBinom,Nat.factorial_succ,
      mul_comm,mul_left_comm,succCast s]
  · intro a b t
    simp only [h5PiAdjPath,Nat.cast_zero,Nat.factorial_zero,Nat.cast_one,sub_zero,div_one,pow_succ]
    have h := binomStep (2*a-(b : ℂ)) t
    linear_combination -((-1 : ℂ)^t) * h

end ProjectiveTwistorEinsteinGerms.Cards
end
