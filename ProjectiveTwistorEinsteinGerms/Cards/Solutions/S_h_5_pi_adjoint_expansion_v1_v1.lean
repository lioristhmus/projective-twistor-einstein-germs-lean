module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_adjoint_expansion_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_adjoint_coefficients_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

private theorem sumSwap {V : Type} [AddCommMonoid V] (n : ℕ) (f : ℕ → ℕ → V) :
    (∑ b ∈ Finset.range (n+1), ∑ s ∈ Finset.range (n+1-b), f b s) =
    ∑ s ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1-s), f b s := by
  conv_lhs => rw [Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2,x.1⟩) (fun x hx => ?_)
    (fun x hx y hy eq => ?_) (fun y hy => ?_) (fun x hx => rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · cases x
    cases y
    simpa [and_comm] using eq
  · refine ⟨⟨y.2,y.1⟩,?_ ,?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢
      omega
    · cases y; rfl

private theorem onePath {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : Module.End ℂ V) (F : ℕ → ℕ → V) (a : ℂ)
    (hF : ∀ s j, L (F s j) = F (s+1) j + (2*(s : ℂ)+(j : ℂ)-2*a) • F s (j+1))
    (coef : T_h_5_pi_adjoint_coefficients_v1) (b k : ℕ) :
    ((k.factorial : ℂ)⁻¹) • (L^k) (F 0 b) =
      ∑ s ∈ Finset.range (k+1), h5PiAdjPath a b s (k-s) • F s (b+(k-s)) := by
  let W := fun k : ℕ => ∑ s ∈ Finset.range (k+1), h5PiAdjPath a b s (k-s) • F s (b+(k-s))
  have h0 : W 0 = F 0 b := by simp [W,coef.1]
  have step (k : ℕ) : L (W k) = ((k : ℂ)+1) • W (k+1) := by
    let path := fun s t => h5PiAdjPath a b s t
    let X := fun s t => path s t • F (s+1) (b+t)
    let Y := fun s t : ℕ => ((2*(s : ℂ)+((b+t : ℕ) : ℂ)-2*a)*path s t) • F s (b+t+1)
    have h : L (W k) = (∑ s ∈ Finset.range (k+1), X s (k-s)) +
        ∑ s ∈ Finset.range (k+1), Y s (k-s) := by
      dsimp only [W]
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, hF, smul_add,smul_smul]
      simp [X,Y,path,mul_comm]
    rw [h]
    change _ = ((k : ℂ)+1) • ∑ s ∈ Finset.range (k+1+1),
      path s (k+1-s) • F s (b+(k+1-s))
    rw [Finset.smul_sum]
    have he (s : ℕ) (hs : s < k+1+1) :
        ((k : ℂ)+1) • (path s (k+1-s) • F s (b+(k+1-s))) =
        (if s=0 then 0 else X (s-1) (k+1-s)) +
          if s=k+1 then 0 else Y s (k-s) := by
      rcases s with _ | s
      · simp only [Nat.sub_zero, eq_self, ite_true, zero_add, smul_smul]
        change (((k : ℂ)+1) * path 0 (k+1)) • F 0 (b+(k+1)) = _
        rw [show ((k : ℂ)+1) * path 0 (k+1) =
          ((b : ℂ)+(k : ℂ)-2*a) * path 0 k from coef.2.2.1 a b k]
        simp [Y,add_assoc]
      · have hsk : s ≤ k := by omega
        have hs0 : s+1 ≠ 0 := Nat.succ_ne_zero s
        by_cases ht : s=k
        · subst s
          simp only [hs0,ite_false,Nat.add_sub_cancel,Nat.sub_self,ite_true,add_zero,smul_smul]
          change (((k : ℂ)+1) * path (k+1) 0) • F (k+1) b = _
          rw [show ((k : ℂ)+1) * path (k+1) 0 = path k 0 from coef.2.1 a b k]
          simp [X]
        · have ht' : s+1 ≠ k+1 := by omega
          have h₁ : k+1-(s+1) = (k-(s+1))+1 := by omega
          have h₂ : (k : ℂ)+1 = (s : ℂ) + ((k-(s+1) : ℕ) : ℂ) + 2 := by
            have hs' : s + (k-(s+1)) + 2 = k+1 := by omega
            exact_mod_cast hs'.symm
          simp only [hs0,ht',ite_false,Nat.add_sub_cancel,h₁,smul_smul]
          rw [h₂, coef.2.2.2.1 a b s (k-(s+1)), add_smul]
          simp [X,Y,path, add_assoc]
    rw [Finset.sum_congr rfl (fun s hs => he s (Finset.mem_range.mp hs)), Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ' (f := fun s => if s=0 then 0 else X (s-1) (k+1-s))]
      simp [Nat.add_sub_add_right]
    · rw [Finset.sum_range_succ (f := fun s => if s=k+1 then 0 else Y s (k-s))]
      simp only [ite_true,add_zero]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [ite_eq_right (ne_of_lt (Finset.mem_range.mp hs))]
  induction k with
  | zero =>
    change ((Nat.factorial 0 : ℂ)⁻¹) • (L^0) (F 0 b) = W 0
    simp [h0]
  | succ k ih =>
    change (((k+1).factorial : ℂ)⁻¹) • (L^(k+1)) (F 0 b) = W (k+1)
    change _ = W k at ih
    have hk : (k : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have e := congrArg L ih
    rw [map_smul, step k] at e
    rw [pow_succ', Module.End.mul_apply, Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,mul_inv, mul_smul, e, smul_smul, inv_mul_cancel₀ hk,one_smul]

private theorem endSum (coef : T_h_5_pi_adjoint_coefficients_v1) (a : ℤ) (s j : ℕ) :
    (∑ b ∈ Finset.range (j+1), h5PiBinom (a : ℂ) b * h5PiAdjPath (a : ℂ) b s (j-b)) =
    (-1 : ℂ)^j * h5PiBinom ((a : ℂ)-(s : ℂ)) j / (s.factorial : ℂ) := by
  have e := coef.2.2.2.2 a (2*(a : ℂ)-(s : ℂ)) j
  have ea : 2*(a : ℂ)-(s : ℂ)-(a : ℂ) = (a : ℂ)-(s : ℂ) := by ring
  rw [← ea, ←e]
  unfold h5PiAdjAlternating
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hle : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hpow : (-1 : ℂ)^(j-b) = (-1 : ℂ)^j * (-1 : ℂ)^b := by
    conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
    rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  unfold h5PiAdjPath
  rw [hpow]
  have hta : 2*(a : ℂ)-(b : ℂ)-(s : ℂ) = 2*(a : ℂ)-(s : ℂ)-(b : ℂ) := by ring
  rw [hta]
  ring

theorem S_h_5_pi_adjoint_expansion_v1_v1 (coef : T_h_5_pi_adjoint_coefficients_v1) :
    T_h_5_pi_adjoint_expansion_v1 := by
  intro V _ _ L F a hf n
  simp only [div_eq_mul_inv, mul_smul]
  have heq :
      (∑ b ∈ Finset.range (n+1), h5PiBinom (a : ℂ) b •
        (((n-b).factorial : ℂ)⁻¹ • (L^(n-b)) (F 0 b))) =
      ∑ b ∈ Finset.range (n+1), ∑ s ∈ Finset.range (n+1-b),
        (h5PiBinom (a : ℂ) b * h5PiAdjPath (a : ℂ) b s (n-b-s)) • F s (n-s) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbr : n-b+1=n+1-b := by simp only [Finset.mem_range] at hb; omega
    rw [onePath L F (a : ℂ) hf coef, hbr,Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hn : b+(n-b-s)=n-s := by
      simp only [Finset.mem_range] at hb hs
      omega
    rw [hn,smul_smul]
  rw [heq,sumSwap]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsr : n+1-s=n-s+1 := by simp only [Finset.mem_range] at hs; omega
  simp_rw [show ∀ b : ℕ, n-b-s=n-s-b by omega]
  rw [← Finset.sum_smul,hsr,endSum coef]
  simp only [div_eq_mul_inv, mul_smul]

end ProjectiveTwistorEinsteinGerms.Cards
end
