module

public import ProjectiveTwistorEinsteinGerms.Analysis.BivariateTaylorDoubleProduct

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BivariateFormalTaylor

open Finset Filter BivariateScalarTaylor BivariateTaylorInvariance BivariateTaylorDerivatives
open BivariateTaylorProducts BivariateTaylorDoubleProduct ActualScalarComplexification
open ActualScalarCharacteristicField CharacteristicInverseDomain
open scoped BigOperators Topology

/-- The SAME outer spatial z and inner ordinary time convention as ComplexBivariate. -/
def formalTaylor (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) : ComplexBivariate :=
  PowerSeries.mk (fun r => PowerSeries.mk (fun k => coefficient p k r))

theorem coeff_formalTaylor (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (r k : ℕ) :
    complexCoeff (formalTaylor p) r k = coefficient p k r := by
  simp only [formalTaylor,complexCoeff,PowerSeries.coeff_mk]

theorem bivariate_ext (F G : ComplexBivariate)
    (h : ∀ r k, complexCoeff F r k = complexCoeff G r k) : F = G := by
  apply PowerSeries.ext
  intro r
  apply PowerSeries.ext
  intro k
  exact h r k

theorem formalTaylor_of_eventuallyEq (f g : PhaseSpace → ℂ)
    (p q : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (heq : f =ᶠ[𝓝 (0 : PhaseSpace)] g) : formalTaylor p = formalTaylor q := by
  apply bivariate_ext
  intro r k
  rw [coeff_formalTaylor,coeff_formalTaylor]
  exact coefficient_eq_of_eventuallyEq f g p q 0 hp hq heq k r

theorem complexCoeff_mul (F G : ComplexBivariate) (r k : ℕ) :
    complexCoeff (F*G) r k = ∑ i ∈ range (k+1), ∑ j ∈ range (r+1),
      complexCoeff F j i*complexCoeff G (r-j) (k-i) := by
  unfold complexCoeff
  rw [PowerSeries.coeff_mul,map_sum]
  have hout :
      (∑ x ∈ Finset.antidiagonal r,
        PowerSeries.coeff k (PowerSeries.coeff x.1 F*PowerSeries.coeff x.2 G)) =
      ∑ j ∈ range (r+1), PowerSeries.coeff k (PowerSeries.coeff j F*PowerSeries.coeff (r-j) G) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff k (PowerSeries.coeff a F*PowerSeries.coeff b G)) r
  rw [hout]
  have hin : ∀ f g : ComplexTimeSeries, PowerSeries.coeff k (f*g) =
      ∑ i ∈ range (k+1), PowerSeries.coeff i f*PowerSeries.coeff (k-i) g := by
    intro f g
    rw [PowerSeries.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a f*PowerSeries.coeff b g) k
  simp_rw [hin]
  rw [sum_comm]

theorem complexCoeff_constant_mul (a : ℂ) (F : ComplexBivariate) (r k : ℕ) :
    complexCoeff (PowerSeries.C (PowerSeries.C a)*F) r k = a*complexCoeff F r k := by
  unfold complexCoeff
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul]

theorem complexCoeff_timeDerivative (F : ComplexBivariate) (r k : ℕ) :
    complexCoeff (complexTimeDerivative F) r k = ((k+1 : ℕ) : ℂ)*complexCoeff F r (k+1) := by
  unfold complexCoeff complexTimeDerivative
  rw [PowerSeries.coeff_mk,ActualScalarBivariateCoefficients.coeff_derivative_nsmul]
  simp only [nsmul_eq_mul]

theorem complexCoeff_spatialDerivative (F : ComplexBivariate) (r k : ℕ) :
    complexCoeff (PowerSeries.derivative F) r k = ((r+1 : ℕ) : ℂ)*complexCoeff F (r+1) k := by
  unfold complexCoeff
  rw [ActualScalarBivariateCoefficients.coeff_derivative_nsmul,map_nsmul]
  simp only [nsmul_eq_mul]

theorem formalTaylor_add (p q : FormalMultilinearSeries ℂ PhaseSpace ℂ) :
    formalTaylor (p+q) = formalTaylor p+formalTaylor q := by
  apply bivariate_ext
  intro r k
  simp only [formalTaylor,complexCoeff,PowerSeries.coeff_mk,map_add,coefficient_add]

theorem formalTaylor_zero : formalTaylor (0 : FormalMultilinearSeries ℂ PhaseSpace ℂ) = 0 := by
  apply bivariate_ext
  intro r k
  simp only [formalTaylor,complexCoeff,PowerSeries.coeff_mk,map_zero,coefficient_zero]

theorem formalTaylor_smul (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (a : ℂ) :
    formalTaylor (a • p) = PowerSeries.C (PowerSeries.C a)*formalTaylor p := by
  apply bivariate_ext
  intro r k
  rw [coeff_formalTaylor,complexCoeff_constant_mul,coeff_formalTaylor,coefficient_smul]

theorem formalTaylor_product (f g : PhaseSpace → ℂ)
    (p q s : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (hs : HasFPowerSeriesAt (fun u => f u*g u) s 0) :
    formalTaylor s = formalTaylor p*formalTaylor q := by
  apply bivariate_ext
  intro r k
  rw [coeff_formalTaylor,complexCoeff_mul]
  simp only [coeff_formalTaylor]
  exact coefficient_product f g p q s hp hq hs k r

theorem formalTaylor_timeDerivative (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) :
    formalTaylor (directionSeries p (1,0)) = complexTimeDerivative (formalTaylor p) := by
  apply bivariate_ext
  intro r k
  rw [coeff_formalTaylor,complexCoeff_timeDerivative,coeff_formalTaylor,coefficient_time_derivative]

theorem formalTaylor_spatialDerivative (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) :
    formalTaylor (directionSeries p (0,1)) = PowerSeries.derivative (formalTaylor p) := by
  apply bivariate_ext
  intro r k
  rw [coeff_formalTaylor,complexCoeff_spatialDerivative,coeff_formalTaylor,coefficient_spatial_derivative]

theorem coefficient_constant (a : ℂ) (k r : ℕ) :
    coefficient (constFormalMultilinearSeries ℂ PhaseSpace a) k r = if k = 0 ∧ r = 0 then a else 0 := by
  cases k <;> cases r <;> simp [coefficient,homogeneousCoefficient,constFormalMultilinearSeries]

theorem formalTaylor_constant (a : ℂ) :
    formalTaylor (constFormalMultilinearSeries ℂ PhaseSpace a) = PowerSeries.C (PowerSeries.C a) := by
  apply bivariate_ext
  intro r k
  rw [coeff_formalTaylor,coefficient_constant]
  cases k <;> cases r <;> simp [complexCoeff]

theorem actual_square_formalTaylor (A M R : ℝ) :
    formalTaylor (actualSquareSeries A M R) = (formalTaylor (actualSeries A M R))^2 := by
  simpa only [pow_two] using formalTaylor_product (scalarSolution A M R) (scalarSolution A M R)
    (actualSeries A M R) (actualSeries A M R) (actualSquareSeries A M R)
    (hasFPowerSeries_actualSeries A M R) (hasFPowerSeries_actualSeries A M R)
    (hasFPowerSeries_actualSquareSeries A M R)

end ProjectiveTwistorEinsteinGerms.BivariateFormalTaylor
