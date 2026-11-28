module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_poly_pderiv_hom_v1.mono (k : ℕ) (i : Index) (d : Index →₀ ℕ) (a : ℂ)
    (hd : d.degree = k) : pderiv i (monomial d a : D5Poly) ∈ d5Hom (k - 1) := by
  rw [pderiv_monomial]
  rcases Nat.eq_zero_or_pos (d i) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero, map_zero]
    exact Submodule.zero_mem _
  · show IsHomogeneous _ (k - 1)
    refine isHomogeneous_monomial _ ?_
    have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hpos
    have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single] at h
    omega

theorem S_5_poly_pderiv_hom_v1 : T_5_poly_pderiv_hom := by
  intro k i p hp
  have hp' : p.IsHomogeneous k := hp
  refine ⟨?_, fun hk => ?_⟩
  · show pderiv i p ∈ d5Hom (k - 1)
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg : d.degree = k := by
      by_contra h
      exact (mem_support_iff.mp hd) (hp'.coeff_eq_zero h)
    exact S_5_poly_pderiv_hom_v1.mono k i d _ hdeg
  · subst hk
    have hc : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous Index).mpr hp')
    show pderiv i p = 0
    rw [hc, pderiv_C]

end ProjectiveTwistorEinsteinGerms.Cards
