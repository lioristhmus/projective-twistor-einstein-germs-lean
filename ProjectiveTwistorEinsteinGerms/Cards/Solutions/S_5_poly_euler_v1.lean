module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_euler

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_poly_euler_v1.term (d : Index →₀ ℕ) (a : ℂ) (i : Index) :
    (X i : D5Poly) * pderiv i (monomial d a) = monomial d (a * (d i : ℂ)) := by
  rw [pderiv_monomial]
  rcases Nat.eq_zero_or_pos (d i) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero, map_zero, map_zero, mul_zero]
  · have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hpos
    rw [← pow_one (X i : D5Poly), ← monomial_single_add, add_tsub_cancel_of_le hle]

theorem S_5_poly_euler_v1.mono (d : Index →₀ ℕ) (a : ℂ) :
    ∑ i, (X i : D5Poly) * pderiv i (monomial d a) = (d.degree : ℂ) • monomial d a := by
  simp only [S_5_poly_euler_v1.term]
  rw [← map_sum, ← Finset.mul_sum, smul_monomial, smul_eq_mul, mul_comm,
    Finsupp.degree_eq_sum, Nat.cast_sum]

theorem S_5_poly_euler_v1 : T_5_poly_euler := by
  intro k p hp
  have hp' : p.IsHomogeneous k := hp
  show ∑ i, (X i : D5Poly) * pderiv i p = (k : ℂ) • p
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d.degree = k := by
    by_contra h
    exact (mem_support_iff.mp hd) (hp'.coeff_eq_zero h)
  rw [S_5_poly_euler_v1.mono, hdeg]

end ProjectiveTwistorEinsteinGerms.Cards
