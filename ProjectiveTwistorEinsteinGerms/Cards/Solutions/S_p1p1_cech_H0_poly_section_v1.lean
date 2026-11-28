module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0_poly_section
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A coordinate in a cut factor of an overlap is nonzero. -/
theorem S_p1p1_cech_H0_poly_section_v1.ne_zero {R : ℝ} {z : ℂ} {cut : Prop}
    (h : ‖z‖ < R ∧ (cut → R⁻¹ < ‖z‖)) (hc : cut) : z ≠ 0 := by
  intro hz
  subst hz
  have h0 : (0 : ℝ) < R := by simpa using h.1
  have h1 : R⁻¹ < 0 := by simpa using h.2 hc
  linarith [inv_pos.mpr h0]

/-- One factor: the monomial of exponent `m` (reversed in the south chart) is a local section
of `𝒪(a)`. -/
theorem S_p1p1_cech_H0_poly_section_v1.factor (a : ℤ) (m : ℕ) (hm : m < (a + 1).toNat)
    (s t : Bool) (z : ℂ) (hz : s ≠ t → z ≠ 0) :
    p1FactorMult a s t z * p1FactorCoord s t z ^ (if t then a.toNat - m else m) =
      z ^ (if s then a.toNat - m else m) := by
  have h1 : (m : ℤ) < a + 1 := Int.lt_toNat.mp hm
  have ha : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a.toNat = m + k := ⟨a.toNat - m, by omega⟩
  have hza : z ^ a = z ^ (m + k) := by
    rw [← hk, ← zpow_natCast, ha]
  cases s <;> cases t
  · show (1 : ℂ) * z ^ m = z ^ m
    exact one_mul _
  · have h0 : z ≠ 0 := hz (by decide)
    show z ^ a * z⁻¹ ^ (a.toNat - m) = z ^ m
    rw [hza, hk, Nat.add_sub_cancel_left, inv_pow, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero k h0), mul_one]
  · have h0 : z ≠ 0 := hz (by decide)
    show z ^ a * z⁻¹ ^ m = z ^ (a.toNat - m)
    rw [hza, hk, Nat.add_sub_cancel_left, inv_pow, pow_add, mul_comm (z ^ m) (z ^ k), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero m h0), mul_one]
  · show (1 : ℂ) * z ^ (a.toNat - m) = z ^ (a.toNat - m)
    exact one_mul _

theorem S_p1p1_cech_H0_poly_section_v1 : T_p1p1_cech_H0_poly_section := by
  unfold T_p1p1_cech_H0_poly_section
  intro a b R C _
  refine ⟨fun σ => ?_, fun σ τ p hp => ?_⟩
  · have hd : Differentiable ℂ (fun p : ℂ × ℂ =>
        ∑ m ∈ Finset.range (a + 1).toNat, ∑ n ∈ Finset.range (b + 1).toNat,
          C m n * p.1 ^ (if σ.1 then a.toNat - m else m) *
            p.2 ^ (if σ.2 then b.toNat - n else n)) := by
      have hmon : ∀ (c : ℂ) (k l : ℕ),
          Differentiable ℂ (fun p : ℂ × ℂ => c * p.1 ^ k * p.2 ^ l) := by
        intro c k l
        fun_prop
      exact Differentiable.fun_sum (fun m _ => Differentiable.fun_sum (fun n _ => hmon _ _ _))
    exact hd.differentiableOn
  · have hp' : (‖p.1‖ < R ∧ (σ.1 ≠ τ.1 → R⁻¹ < ‖p.1‖)) ∧
        (‖p.2‖ < R ∧ (σ.2 ≠ τ.2 → R⁻¹ < ‖p.2‖)) := hp
    have hz1 := S_p1p1_cech_H0_poly_section_v1.ne_zero hp'.1
    have hz2 := S_p1p1_cech_H0_poly_section_v1.ne_zero hp'.2
    show (p1FactorMult a σ.1 τ.1 p.1 * p1FactorMult b σ.2 τ.2 p.2) *
        (∑ m ∈ Finset.range (a + 1).toNat, ∑ n ∈ Finset.range (b + 1).toNat,
          C m n * p1FactorCoord σ.1 τ.1 p.1 ^ (if τ.1 then a.toNat - m else m) *
            p1FactorCoord σ.2 τ.2 p.2 ^ (if τ.2 then b.toNat - n else n)) -
      (∑ m ∈ Finset.range (a + 1).toNat, ∑ n ∈ Finset.range (b + 1).toNat,
          C m n * p.1 ^ (if σ.1 then a.toNat - m else m) *
            p.2 ^ (if σ.2 then b.toNat - n else n)) = 0
    rw [sub_eq_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [← S_p1p1_cech_H0_poly_section_v1.factor a m (Finset.mem_range.mp hm) σ.1 τ.1 p.1 hz1,
      ← S_p1p1_cech_H0_poly_section_v1.factor b n (Finset.mem_range.mp hn) σ.2 τ.2 p.2 hz2]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
