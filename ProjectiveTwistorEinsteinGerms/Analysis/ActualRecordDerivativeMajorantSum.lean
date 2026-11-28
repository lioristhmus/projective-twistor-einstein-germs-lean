module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordNonlinearMajorantSum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualRecordDerivativeMajorantSum

open ActualRecordNonlinearMajorantSum
open scoped BigOperators

def derivativeKernel (t : ℝ) (n : ℕ) : ℝ := ((n+2 : ℕ) : ℝ)^2 * t^n

/-- The extra ORIGINAL degree factor for one input variation,including theta=0. -/
theorem derivativeKernel_hasSum (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    HasSum (derivativeKernel t) ((4-3*t+t^2)/(1-t)^3) := by
  have hn : ‖t‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg ht] using ht1
  have h2 := hasSum_pow_mul_geometric_of_norm_lt_one 2 hn
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h0 := hasSum_geometric_of_lt_one ht ht1
  have h := h2.add ((h1.mul_left (4 : ℝ)).add (h0.mul_left (4 : ℝ)))
  convert h using 1
  · funext n
    unfold derivativeKernel
    push_cast
    ring
  · have hd : 1-t ≠ 0 := (sub_pos.mpr ht1).ne'
    norm_num [Finset.sum_range_succ,Nat.stirlingSecond]
    field_simp [hd]
    ring

def derivativeCost (A b s R M : ℝ) (n : ℕ) : ℝ :=
  A * b^n * s^(2*(n+2)-3) * ((n+2 : ℕ) : ℝ)^2 *
    (2+(s/R)/(1-s/R)) * M^(n+1)

theorem derivativeCost_factorization (A b s R M : ℝ) (n : ℕ) :
    derivativeCost A b s R M n =
      (A*s*M*(2+(s/R)/(1-s/R))) * derivativeKernel (theta b s M) n := by
  have he : 2*(n+2)-3=2*n+1 := by omega
  unfold derivativeCost derivativeKernel theta
  rw [he,pow_add,pow_mul]
  simp only [mul_pow,pow_add,pow_one]
  ring

def derivativeBudget (A b s R M : ℝ) : ℝ :=
  A*s*M*(2+s/(R-s)) * ((4-3*theta b s M+(theta b s M)^2)/(1-theta b s M)^3)

/-- Exact sum of the scalar derivative-degree majorant. Applying this to
the actual field's derivative is a separate,still required theorem. -/
theorem derivativeCost_hasSum (A b s R M : ℝ) (hR : 0 < R) (hsR : s < R)
    (ht : 0 ≤ theta b s M) (ht1 : theta b s M < 1) :
    HasSum (derivativeCost A b s R M) (derivativeBudget A b s R M) := by
  have h := (derivativeKernel_hasSum (theta b s M) ht ht1).mul_left
    (A*s*M*(2+(s/R)/(1-s/R)))
  rw [funext (derivativeCost_factorization A b s R M)]
  simpa only [derivativeBudget,radius_ratio_identity s R hR hsR] using h

theorem derivativeCost_nonneg (A b s R M : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (hM : 0 ≤ M) (n : ℕ) :
    0 ≤ derivativeCost A b s R M n := by
  have hq : 0 ≤ s/R := div_nonneg hs hR.le
  have hd : 0 < 1-s/R := sub_pos.mpr ((div_lt_one hR).mpr hsR)
  unfold derivativeCost
  positivity

end ProjectiveTwistorEinsteinGerms.ActualRecordDerivativeMajorantSum
end
