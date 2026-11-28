module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_marked_weight_partial

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude MvPowerSeries MarkedTrial
open scoped BigOperators

theorem S_5_5_marked_weight_partial_v1.coeff_weight {N : ℕ} (d : ℕ) (F : MarkedTrial.Field N)
    (α : Index →₀ ℕ) :
    (weight d F).coeff α = if α.degree = d then highest N (coeff α F) else 0 := by
  rw [weight, coeff_truncTotal_eq_ite, coeff_homogeneousComponent]
  by_cases h : α.degree = d
  · simp [h, coeff_apply, spatialTop]
  · simp [h]

theorem S_5_5_marked_weight_partial_v1.weight_partial {N : ℕ} (d : ℕ) (f : MarkedTrial.Field N)
    (i : Index) :
    weight d (pderiv i f) = d5PD i (weight (d+1) f) := by
  ext α
  change (weight d (pderiv i f)).coeff α = (MvPolynomial.pderiv i (weight (d+1) f)).coeff α
  rw [coeff_weight, coeff_pderiv, MvPolynomial.coeff_pderiv, coeff_weight,
    map_add, Finsupp.degree_single]
  by_cases e : α.degree = d
  · simp only [e, ↓reduceIte]
    have h (a : JetAlgebra (N+1)) (k : ℕ) :
        highest N (a*((k : JetAlgebra (N+1))+1)) = highest N a * ((k : ℂ)+1) := by
      have eq : a*((k : JetAlgebra (N+1))+1) = (k+1) • a := by simp [nsmul_eq_mul, mul_comm]
      rw [eq, map_nsmul, nsmul_eq_mul]
      push_cast
      ring
    apply h
  · simp [e]

/-- Proof: compare coefficients; the derivative of a power series multiplies the shifted
coefficient by `k+1`, which commutes with the highest-coefficient functional. -/
theorem S_5_5_marked_weight_partial_v1 : T_5_5_marked_weight_partial := by
  unfold T_5_5_marked_weight_partial
  exact S_5_5_marked_weight_partial_v1.weight_partial

end ProjectiveTwistorEinsteinGerms.Cards
