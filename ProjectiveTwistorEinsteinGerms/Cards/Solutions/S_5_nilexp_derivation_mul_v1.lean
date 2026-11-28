module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_nilexp_derivation_mul
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_finite_cauchy_product
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `(k!)⁻¹ · C(k,j) = (j!)⁻¹ ((k-j)!)⁻¹`, as a scalar identity on `A`. -/
theorem S_5_nilexp_derivation_mul_v1.coef {A : Type} [Ring A] [Algebra ℂ A] (w : A) {j k : ℕ} (hj : j ≤ k) :
    ((k.factorial : ℂ))⁻¹ • ((k.choose j) • w) =
      (((j.factorial : ℂ))⁻¹ * (((k - j).factorial : ℂ))⁻¹) • w := by
  rw [← Nat.cast_smul_eq_nsmul (R := ℂ), smul_smul]
  congr 1
  have hfac : ((k.choose j : ℕ) : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((k - j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
  have h3 : ((k.choose j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  rw [← hfac]
  field_simp

/-- Leibniz rule for the iterates of a derivation. -/
theorem S_5_nilexp_derivation_mul_v1.leibniz {A : Type} [Ring A] [Algebra ℂ A] (D : Module.End ℂ A)
    (hD : ∀ x y : A, D (x * y) = D x * y + x * D y) (x y : A) (k : ℕ) :
    (D ^ k) (x * y) =
      ∑ j ∈ Finset.range (k + 1), k.choose j • ((D ^ j) x * (D ^ (k - j)) y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum]
    have hstep : ∀ j ∈ Finset.range (k + 1),
        D (k.choose j • ((D ^ j) x * (D ^ (k - j)) y)) =
          k.choose j • ((D ^ (j + 1)) x * (D ^ (k - j)) y) +
            k.choose j • ((D ^ j) x * (D ^ (k - j + 1)) y) := by
      intro j _
      rw [map_nsmul, hD, smul_add]
      simp only [pow_succ', Module.End.mul_apply]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hs : ∑ i ∈ Finset.range (k + 2), (k + 1).choose i • ((D ^ i) x * (D ^ (k + 1 - i)) y) =
        ∑ i ∈ Finset.range (k + 1), k.choose i • ((D ^ i) x * (D ^ (k + 1 - i)) y) +
          ∑ i ∈ Finset.range (k + 1), k.choose i • ((D ^ (i + 1)) x * (D ^ (k - i)) y) :=
      Finset.sum_choose_succ_nsmul (fun i l => (D ^ i) x * (D ^ l) y) k
    rw [show k + 1 + 1 = k + 2 from rfl, hs]
    refine (add_comm _ _).trans ?_
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.sub_add_comm hj']

/-- A sum over `range M` of a sequence vanishing from `n` on equals the sum over `range n`. -/
theorem S_5_nilexp_derivation_mul_v1.trunc {A : Type} [Ring A] (n : ℕ) (f : ℕ → A)
    (hf : ∀ i, n ≤ i → f i = 0) (M : ℕ) (hM : n ≤ M) :
    ∑ i ∈ Finset.range M, f i = ∑ i ∈ Finset.range n, f i := by
  rw [← Finset.sum_range_add_sum_Ico f hM]
  rw [Finset.sum_eq_zero (fun i hi => hf i (Finset.mem_Ico.mp hi).1), add_zero]

/-- Leibniz expansion of `D^k (x y)` and the finite Cauchy product. -/
theorem S_5_nilexp_derivation_mul_v1 (hC : T_5_finite_cauchy_product) : T_5_nilexp_derivation_mul := by
  intro A _ _ D n hD hDn x y
  have hz : ∀ k, n ≤ k → D ^ k = 0 := fun k hk => pow_eq_zero_of_le hk hDn
  have hu : ∀ i, n ≤ i → ((i.factorial : ℂ))⁻¹ • (D ^ i) x = 0 := fun i hi => by
    rw [hz i hi, LinearMap.zero_apply, smul_zero]
  have hv : ∀ i, n ≤ i → ((i.factorial : ℂ))⁻¹ • (D ^ i) y = 0 := fun i hi => by
    rw [hz i hi, LinearMap.zero_apply, smul_zero]
  have h := hC A n _ _ hu hv
  have happ : ∀ z : A, nilExp n D z =
      ∑ k ∈ Finset.range n, ((k.factorial : ℂ))⁻¹ • (D ^ k) z := by
    intro z
    simp only [nilExp, LinearMap.sum_apply, LinearMap.smul_apply]
  have ht : ∑ k ∈ Finset.range (2 * n), ((k.factorial : ℂ))⁻¹ • (D ^ k) (x * y) =
      ∑ k ∈ Finset.range n, ((k.factorial : ℂ))⁻¹ • (D ^ k) (x * y) :=
    S_5_nilexp_derivation_mul_v1.trunc n (fun k => ((k.factorial : ℂ))⁻¹ • (D ^ k) (x * y))
      (fun k hk => by rw [hz k hk, LinearMap.zero_apply, smul_zero]) (2 * n) (by omega)
  rw [happ, happ, happ, ← h, ← ht]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [S_5_nilexp_derivation_mul_v1.leibniz D hD x y k, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [S_5_nilexp_derivation_mul_v1.coef _ hj', smul_mul_smul_comm]

end ProjectiveTwistorEinsteinGerms.Cards
