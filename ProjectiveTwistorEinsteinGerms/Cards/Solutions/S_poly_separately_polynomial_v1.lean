module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_poly_separately_polynomial
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_poly_separately_polynomial_v1 : T_poly_separately_polynomial := by
  unfold T_poly_separately_polynomial
  intro a b F h1 h2
  let x : Fin (a + 1) → ℂ := fun k => ((k : ℕ) : ℂ)
  have hx : Function.Injective x := by
    intro k l hkl
    exact Fin.ext (Nat.cast_injective hkl)
  have hunit : IsUnit (Matrix.vandermonde x).det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr hx).isUnit
  choose d hd using fun k : Fin (a + 1) => h2 (x k)
  refine ⟨fun m n => if hm : m < a + 1 then
    ∑ k, (Matrix.vandermonde x)⁻¹ ⟨m, hm⟩ k * d k n else 0, ?_⟩
  intro p
  obtain ⟨c, hc⟩ := h1 p.2
  have hV : ∀ k : Fin (a + 1),
      Matrix.mulVec (Matrix.vandermonde x) (fun i : Fin (a + 1) => c i) k = F (x k, p.2) := by
    intro k
    rw [hc (x k), Finset.sum_range]
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcv : (fun i : Fin (a + 1) => c i) =
      Matrix.mulVec (Matrix.vandermonde x)⁻¹ (fun k => F (x k, p.2)) := by
    rw [← funext hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hci : ∀ i : Fin (a + 1), c i =
      ∑ k, (Matrix.vandermonde x)⁻¹ i k * ∑ n ∈ Finset.range (b + 1), d k n * p.2 ^ n := by
    intro i
    have h := congrFun hcv i
    simp only [Matrix.mulVec, dotProduct] at h
    rw [h]
    exact Finset.sum_congr rfl fun k _ => by rw [hd k p.2]
  calc F p = ∑ m ∈ Finset.range (a + 1), c m * p.1 ^ m := hc p.1
    _ = ∑ i : Fin (a + 1), c i * p.1 ^ (i : ℕ) := Finset.sum_range (fun m => c m * p.1 ^ m)
    _ = ∑ i : Fin (a + 1), ∑ n ∈ Finset.range (b + 1),
          (∑ k, (Matrix.vandermonde x)⁻¹ i k * d k n) * p.1 ^ (i : ℕ) * p.2 ^ n := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hci i]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
      symm
      rw [Finset.sum_range (n := a + 1)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
      simp
      intro h
      exact absurd h (by have := i.isLt; omega)

end ProjectiveTwistorEinsteinGerms.Cards
