module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_closed_one_exact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_euler

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_poly_closed_one_exact_v1.pd_lin (a : Index) (H : Index → D5Poly) :
    d5PD a (∑ q, (X q : D5Poly) * H q) = H a + ∑ q, (X q : D5Poly) * d5PD a (H q) := by
  show pderiv a (∑ q, (X q : D5Poly) * H q) = H a + ∑ q, (X q : D5Poly) * pderiv a (H q)
  simp only [map_sum, pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_poly_closed_one_exact_v1 (hEul : T_5_poly_euler) : T_5_poly_closed_one_exact := by
  intro k α hα hcl b
  have h1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hκ : ((k : ℂ) + 1)⁻¹ * ((k : ℂ) + 1) = 1 := inv_mul_cancel₀ h1
  have hsym : ∀ c, d5PD b (α c) = d5PD c (α b) := by
    intro c
    have h := congrFun (congrFun hcl b) c
    have h' : d5PD b (α c) - d5PD c (α b) = 0 := h
    linear_combination h'
  have hsum : ∑ c, (X c : D5Poly) * d5PD b (α c) = (k : ℂ) • α b := by
    rw [← hEul k (α b) (hα b)]
    exact Finset.sum_congr rfl fun c _ => by rw [hsym c]
  rw [map_smul, S_5_poly_closed_one_exact_v1.pd_lin, hsum]
  linear_combination (norm := module) hκ • α b

end ProjectiveTwistorEinsteinGerms.Cards
