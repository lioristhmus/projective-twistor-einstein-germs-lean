module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_closed_two_exact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_euler

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_poly_closed_two_exact_v1.pd_lin (a : Index) (H : Index → D5Poly) :
    d5PD a (∑ q, (X q : D5Poly) * H q) = H a + ∑ q, (X q : D5Poly) * d5PD a (H q) := by
  show pderiv a (∑ q, (X q : D5Poly) * H q) = H a + ∑ q, (X q : D5Poly) * pderiv a (H q)
  simp only [map_sum, pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem S_5_poly_closed_two_exact_v1.mem_closed (k : ℕ) (X : D5Tensor) :
    X ∈ d5ClosedTwo k ↔
      (∀ a b, X a b ∈ d5Hom k) ∧ (∀ a b, X a b + X b a = 0) ∧ d5Ext2 X = 0 := by
  simp only [d5ClosedTwo, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mem_ker, LinearMap.add_apply, and_assoc]
  exact Iff.rfl

theorem S_5_poly_closed_two_exact_v1 (hEul : T_5_poly_euler) : T_5_poly_closed_two_exact := by
  intro k ω hω
  obtain ⟨hhom, hanti, hcl⟩ := (S_5_poly_closed_two_exact_v1.mem_closed k ω).mp hω
  have h2 : ((k : ℂ) + 2) ≠ 0 := by
    have h : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h
    exact h
  have hκ : ((k : ℂ) + 2)⁻¹ * ((k : ℂ) + 2) = 1 := inv_mul_cancel₀ h2
  funext a b
  have hcl' : ∀ c, d5PD a (ω c b) - d5PD b (ω c a) = d5PD c (ω a b) := by
    intro c
    have h := congrFun (congrFun (congrFun hcl a) b) c
    have h' : d5PD a (ω b c) + d5PD b (ω c a) + d5PD c (ω a b) = 0 := h
    have hcb : ω c b = -ω b c := by linear_combination hanti b c
    rw [hcb, map_neg]
    linear_combination -h'
  have hsum : ∑ c, (X c : D5Poly) * d5PD a (ω c b) - ∑ c, (X c : D5Poly) * d5PD b (ω c a) =
      (k : ℂ) • ω a b := by
    rw [← Finset.sum_sub_distrib, ← hEul k (ω a b) (hhom a b)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_sub, hcl' c]
  have hba : ω b a = -ω a b := by linear_combination hanti a b
  show d5PD a (((k : ℂ) + 2)⁻¹ • ∑ c, (X c : D5Poly) * ω c b) -
    d5PD b (((k : ℂ) + 2)⁻¹ • ∑ c, (X c : D5Poly) * ω c a) = ω a b
  rw [map_smul, map_smul, S_5_poly_closed_two_exact_v1.pd_lin,
    S_5_poly_closed_two_exact_v1.pd_lin]
  linear_combination (norm := module) ((k : ℂ) + 2)⁻¹ • hsum - ((k : ℂ) + 2)⁻¹ • hba +
    hκ • ω a b

end ProjectiveTwistorEinsteinGerms.Cards
