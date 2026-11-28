module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualScalarTaylorPDE

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ComplexScalarPDEUniqueness

open Finset ActualScalarComplexification BivariateFormalTaylor ActualScalarRationalTaylor
open ActualScalarTaylorPDE BivariateScalarTaylor ActualScalarInitialTaylor
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow FormalGeometricInverse
open NormalizedQGroupedCoefficientBounds
open scoped BigOperators

/-- All spatial coefficients agree at every ordinary time degree at most k. -/
def AgreeUpTo (F G : ComplexBivariate) (k : ℕ) : Prop :=
  ∀ r n, n ≤ k → complexCoeff F r n = complexCoeff G r n

theorem agree_refl (F : ComplexBivariate) (k : ℕ) : AgreeUpTo F F k := fun _ _ _ => rfl

theorem agree_add (F G H I : ComplexBivariate) (k : ℕ)
    (hf : AgreeUpTo F G k) (hh : AgreeUpTo H I k) : AgreeUpTo (F+H) (G+I) k := by
  intro r n hn
  simp only [complexCoeff,map_add]
  exact congrArg₂ (fun a b : ℂ => a+b) (hf r n hn) (hh r n hn)

theorem agree_sub (F G H I : ComplexBivariate) (k : ℕ)
    (hf : AgreeUpTo F G k) (hh : AgreeUpTo H I k) : AgreeUpTo (F-H) (G-I) k := by
  intro r n hn
  simp only [complexCoeff,map_sub]
  exact congrArg₂ (fun a b : ℂ => a-b) (hf r n hn) (hh r n hn)

theorem agree_mul (F G H I : ComplexBivariate) (k : ℕ)
    (hf : AgreeUpTo F G k) (hh : AgreeUpTo H I k) : AgreeUpTo (F*H) (G*I) k := by
  intro r n hn
  rw [complexCoeff_mul,complexCoeff_mul]
  apply sum_congr rfl
  intro i hi
  have hi' : i < n+1 := mem_range.mp hi
  apply sum_congr rfl
  intro j _hj
  rw [hf j i (by omega),hh (r-j) (n-i) (by omega)]

theorem agree_square (F G : ComplexBivariate) (k : ℕ) (hf : AgreeUpTo F G k) :
    AgreeUpTo (F^2) (G^2) k := by
  simpa only [pow_two] using agree_mul F G F G k hf hf

/-- Formal unit identities preserve the time prefix,without a convergence assumption. -/
theorem agree_geometricInverse (F G : ComplexBivariate) (k : ℕ)
    (hf : AgreeUpTo F G k) (hF : PowerSeries.constantCoeff F = 0)
    (hG : PowerSeries.constantCoeff G = 0) :
    AgreeUpTo (geometricInverse F) (geometricInverse G) k := by
  have hgf : AgreeUpTo G F k := fun r n hn => (hf r n hn).symm
  have hs := agree_sub 1 1 G F k (agree_refl 1 k) hgf
  have hm := agree_mul (1-G) (1-F) (geometricInverse G) (geometricInverse G) k hs
    (agree_refl (geometricInverse G) k)
  have h := agree_mul (geometricInverse F) (geometricInverse F)
    ((1-G)*geometricInverse G) ((1-F)*geometricInverse G) k
    (agree_refl (geometricInverse F) k) hm
  rw [mul_geometricInverse G hG,mul_one,← mul_assoc,geometricInverse_mul F hF,one_mul] at h
  exact h

theorem agree_complexV (a b : ℝ) (F G : ComplexBivariate) (k : ℕ) (hf : AgreeUpTo F G k) :
    AgreeUpTo (complexV a b F) (complexV a b G) k := by
  have hk : AgreeUpTo (complexKernel b F) (complexKernel b G) k :=
    agree_mul _ _ F G k (agree_refl _ k) hf
  have hn : AgreeUpTo (complexNumerator a F) (complexNumerator a G) k :=
    agree_mul _ _ (F^2) (G^2) k (agree_refl _ k) (agree_square F G k hf)
  exact agree_mul _ _ _ _ k hn
    (agree_geometricInverse _ _ k hk (complexKernel_constantCoeff b F) (complexKernel_constantCoeff b G))

theorem agree_spatialDerivative (F G : ComplexBivariate) (k : ℕ) (hf : AgreeUpTo F G k) :
    AgreeUpTo (PowerSeries.derivative F) (PowerSeries.derivative G) k := by
  intro r n hn
  rw [complexCoeff_spatialDerivative,complexCoeff_spatialDerivative,hf (r+1) n hn]

theorem agree_euler (F G : ComplexBivariate) (k : ℕ) (hf : AgreeUpTo F G k) :
    AgreeUpTo (complexEuler F) (complexEuler G) k :=
  agree_mul PowerSeries.X PowerSeries.X _ _ k (agree_refl _ k) (agree_spatialDerivative F G k hf)

/-- Uniqueness for the original formal rational PDE,at all spatial/time degrees. -/
theorem formal_scalar_PDE_unique (A : ℂ) (a b : ℝ) (F G : ComplexBivariate)
    (hF : complexTimeDerivative F = PowerSeries.C (PowerSeries.C A)*
      (PowerSeries.derivative F+complexEuler (complexV a b F)))
    (hG : complexTimeDerivative G = PowerSeries.C (PowerSeries.C A)*
      (PowerSeries.derivative G+complexEuler (complexV a b G)))
    (h0 : ∀ r, complexCoeff F r 0 = complexCoeff G r 0) : F = G := by
  have hc : ∀ k r, complexCoeff F r k = complexCoeff G r k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro r
      cases k with
      | zero => exact h0 r
      | succ k =>
        have hp : AgreeUpTo F G k := fun r n hn => ih n (by omega) r
        have hs := agree_add _ _ _ _ k (agree_spatialDerivative F G k hp)
          (agree_euler _ _ k (agree_complexV a b F G k hp))
        have hm := agree_mul (PowerSeries.C (PowerSeries.C A)) (PowerSeries.C (PowerSeries.C A))
          _ _ k (agree_refl _ k) hs
        have he : complexCoeff (complexTimeDerivative F) r k =
            complexCoeff (complexTimeDerivative G) r k := by
          rw [hF,hG]
          exact hm r k le_rfl
        rw [complexCoeff_timeDerivative,complexCoeff_timeDerivative] at he
        have hk : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        exact mul_left_cancel₀ hk he
  exact bivariate_ext F G (fun r k => hc k r)

theorem actual_Taylor_eq_complexSeries (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) :
    formalTaylor (actualSeries A M R) = complexSeries (scalarCoefficients A M R) := by
  apply formal_scalar_PDE_unique (A : ℂ) groupedA groupedB _ _
    (actual_formal_scalar_PDE A M R hM hR) (actual_complex_scalar_PDE A M R)
  intro r
  rw [coeff_formalTaylor,coeff_complexSeries,scalarCoefficients_zero]
  exact actual_initial_coefficient A M R hM hR r

/-- The actual holomorphic solution has exactly the constructed scalar coefficients. -/
theorem actual_coefficient_eq_scalar (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) (k r : ℕ) :
    actualCoefficient A M R k r = (scalarCoefficients A M R k r : ℂ) := by
  have h := congrArg (fun F => complexCoeff F r k) (actual_Taylor_eq_complexSeries A M R hM hR)
  rw [coeff_formalTaylor,coeff_complexSeries] at h
  exact h

theorem actual_initialized_ordered_scalar_recurrence (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) (k r : ℕ) :
    ((k+1 : ℕ) : ℂ)*actualCoefficient A M R (k+1) r =
      complexScalarRhs (A : ℂ) (actualCoefficient A M R) k r := by
  have he : actualCoefficient A M R = fun n q => (scalarCoefficients A M R n q : ℂ) := by
    funext n q
    exact actual_coefficient_eq_scalar A M R hM hR n q
  rw [he]
  exact complexified_scalar_recurrence_equation A M R k r

end ProjectiveTwistorEinsteinGerms.ComplexScalarPDEUniqueness
