module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_unit_circle_coeff
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Powers of `exp (2πi/N)` equal one exactly at multiples of `N`. -/
theorem S_3_1_residue_unit_circle_coeff_v1.pow_eq_one_iff (N : ℕ) (hN : N ≠ 0) (D : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / N) ^ D = 1 ↔ N ∣ D := by
  rw [← Complex.exp_nat_mul,
    show (D : ℂ) * (2 * Real.pi * Complex.I / N) = 2 * Real.pi * Complex.I * D / N by ring]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN

theorem S_3_1_residue_unit_circle_coeff_v1.norm_root (N : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / N)‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I / N = ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Orthogonality of the `N`-th roots of unity. -/
theorem S_3_1_residue_unit_circle_coeff_v1.orth (N : ℕ) (hN : N ≠ 0) (D : ℕ) :
    ∑ l ∈ Finset.range N, (Complex.exp (2 * Real.pi * Complex.I / N) ^ D) ^ l =
      if N ∣ D then (N : ℂ) else 0 := by
  by_cases hD : N ∣ D
  · rw [ite_eq_left hD, (S_3_1_residue_unit_circle_coeff_v1.pow_eq_one_iff N hN D).mpr hD]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hD]
    have hz : Complex.exp (2 * Real.pi * Complex.I / N) ^ D ≠ 1 :=
      fun h => hD ((S_3_1_residue_unit_circle_coeff_v1.pow_eq_one_iff N hN D).mp h)
    have hzN : (Complex.exp (2 * Real.pi * Complex.I / N) ^ D) ^ N = 1 := by
      rw [← pow_mul, Nat.mul_comm D N, pow_mul,
        (S_3_1_residue_unit_circle_coeff_v1.pow_eq_one_iff N hN N).mpr (dvd_refl N), one_pow]
    rw [geom_sum_eq hz N, hzN, sub_self, zero_div]

theorem S_3_1_residue_unit_circle_coeff_v1.dvd_iff (N k i : ℕ) (hk : k < N) (hi : i < N) :
    N ∣ N - k + i ↔ i = k := by
  constructor
  · rintro ⟨c, hc⟩
    have h2 : N * c < N * 2 := by omega
    have hc2 : c < 2 := Nat.lt_of_mul_lt_mul_left h2
    match c, hc2, hc with
    | 0, _, hc => rw [Nat.mul_zero] at hc; omega
    | 1, _, hc => rw [Nat.mul_one] at hc; omega
    | _ + 2, h, _ => exact absurd h (by omega)
  · intro h
    subst h
    exact ⟨1, by omega⟩

theorem S_3_1_residue_unit_circle_coeff_v1 : T_3_1_residue_unit_circle_coeff := by
  unfold T_3_1_residue_unit_circle_coeff
  intro d q E hP k hk
  have hN : d + 1 ≠ 0 := Nat.succ_ne_zero d
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((d + 1 : ℕ) : ℂ)) with hω
  have hnorm : ∀ l : ℕ, ‖ω ^ l‖ = 1 := fun l => by
    rw [norm_pow, hω, S_3_1_residue_unit_circle_coeff_v1.norm_root, one_pow]
  -- the averaged sum equals `(d+1) q k`
  have hS : ∑ l ∈ Finset.range (d + 1), (ω ^ l) ^ (d + 1 - k) *
        ∑ i ∈ Finset.range (d + 1), q i * (ω ^ l) ^ i = ((d + 1 : ℕ) : ℂ) * q k := by
    calc ∑ l ∈ Finset.range (d + 1), (ω ^ l) ^ (d + 1 - k) *
          ∑ i ∈ Finset.range (d + 1), q i * (ω ^ l) ^ i
        = ∑ l ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1),
            q i * (ω ^ (d + 1 - k + i)) ^ l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
      _ = ∑ i ∈ Finset.range (d + 1), q i *
            ∑ l ∈ Finset.range (d + 1), (ω ^ (d + 1 - k + i)) ^ l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range (d + 1), q i *
            (if d + 1 ∣ d + 1 - k + i then ((d + 1 : ℕ) : ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hω, S_3_1_residue_unit_circle_coeff_v1.orth (d + 1) hN]
      _ = q k * ((d + 1 : ℕ) : ℂ) := by
          rw [Finset.sum_eq_single k]
          · rw [ite_eq_left ((S_3_1_residue_unit_circle_coeff_v1.dvd_iff (d + 1) k k
              (by omega) (by omega)).mpr rfl)]
          · intro i hi hik
            have hi' : i < d + 1 := Finset.mem_range.mp hi
            rw [ite_eq_right (fun h => hik ((S_3_1_residue_unit_circle_coeff_v1.dvd_iff
              (d + 1) k i (by omega) hi').mp h)), mul_zero]
          · intro hk'
            exact absurd (Finset.mem_range.mpr (by omega)) hk'
      _ = ((d + 1 : ℕ) : ℂ) * q k := mul_comm _ _
  have hle : ‖((d + 1 : ℕ) : ℂ) * q k‖ ≤ ((d + 1 : ℕ) : ℝ) * E := by
    rw [← hS]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l ∈ Finset.range (d + 1), ‖(ω ^ l) ^ (d + 1 - k) *
            ∑ i ∈ Finset.range (d + 1), q i * (ω ^ l) ^ i‖
        ≤ ∑ _l ∈ Finset.range (d + 1), E := by
          refine Finset.sum_le_sum (fun l _ => ?_)
          rw [norm_mul, norm_pow, hnorm l, one_pow, one_mul]
          exact hP (ω ^ l) (hnorm l)
      _ = ((d + 1 : ℕ) : ℝ) * E := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [norm_mul, Complex.norm_natCast] at hle
  have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  exact le_of_mul_le_mul_left hle hpos

end ProjectiveTwistorEinsteinGerms.Cards
