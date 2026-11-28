module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFormalGenerator

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualScalarBivariateCoefficients

open ActualOriginalTimeCoefficients ActualOriginalFormalFlow
open scoped BigOperators

abbrev TimeSeries := PowerSeries ℝ
abbrev Bivariate := PowerSeries TimeSeries

/-- Spatial z is outer;ordinary time is the inner coefficient series. -/
def timeSeries (f : ℕ → ℕ → ℝ) (r : ℕ) : TimeSeries := PowerSeries.mk (fun k => f k r)

def series (f : ℕ → ℕ → ℝ) : Bivariate := PowerSeries.mk (timeSeries f)

def doubleCoeff (F : Bivariate) (r k : ℕ) : ℝ := PowerSeries.coeff k (PowerSeries.coeff r F)

theorem doubleCoeff_series (f : ℕ → ℕ → ℝ) (r k : ℕ) : doubleCoeff (series f) r k = f k r := by
  simp only [doubleCoeff,series,timeSeries,PowerSeries.coeff_mk]

/-- The exact ordered product coefficient formula,also over the time-series coefficient ring. -/
theorem coeff_fin_product {S : Type*} [CommSemiring S] {d : ℕ}
    (F : Fin d → PowerSeries S) (k : ℕ) :
    PowerSeries.coeff k (∏ i, F i) =
      ∑ ell ∈ allocations d k, ∏ i, PowerSeries.coeff (ell i) (F i) := by
  classical
  rw [PowerSeries.coeff_prod]
  unfold Finset.finsuppAntidiag
  rw [Finset.sum_map]
  change (∑ ell ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) k).attach,
    ∏ i, PowerSeries.coeff (ell.val i) (F i)) = _
  have h := Finset.sum_attach (Finset.piAntidiag (Finset.univ : Finset (Fin d)) k)
    (fun ell : Fin d → ℕ => ∏ i, PowerSeries.coeff (ell i) (F i))
  rw [h,Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]
  rfl

theorem doubleCoeff_power (f : ℕ → ℕ → ℝ) (d q k : ℕ) :
    doubleCoeff ((series f)^d) q k =
      ∑ j ∈ allocations d q, scalarCoefficient j f k := by
  classical
  have hp : (series f)^d = ∏ _i : Fin d, series f := by simp
  unfold doubleCoeff
  rw [hp,coeff_fin_product,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_fin_product]
  simp only [series,timeSeries,PowerSeries.coeff_mk,scalarCoefficient]

theorem coeff_derivative_nsmul {S : Type*} [CommSemiring S] (F : PowerSeries S) (r : ℕ) :
    PowerSeries.coeff r (PowerSeries.derivative F) = (r+1) • PowerSeries.coeff (r+1) F := by
  rw [PowerSeries.coeff_derivative]
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm]

def timeDerivative (F : Bivariate) : Bivariate :=
  PowerSeries.mk (fun r => PowerSeries.derivative (PowerSeries.coeff r F))

def euler (F : Bivariate) : Bivariate := PowerSeries.X*PowerSeries.derivative F

theorem doubleCoeff_timeDerivative (F : Bivariate) (r k : ℕ) :
    doubleCoeff (timeDerivative F) r k = (k+1) • doubleCoeff F r (k+1) := by
  unfold doubleCoeff timeDerivative
  rw [PowerSeries.coeff_mk,coeff_derivative_nsmul]

theorem doubleCoeff_spatialDerivative (F : Bivariate) (r k : ℕ) :
    doubleCoeff (PowerSeries.derivative F) r k = (r+1) • doubleCoeff F (r+1) k := by
  unfold doubleCoeff
  rw [coeff_derivative_nsmul,map_nsmul]

theorem doubleCoeff_euler (F : Bivariate) (r k : ℕ) :
    doubleCoeff (euler F) r k = r • doubleCoeff F r k := by
  cases r with
  | zero =>
    unfold doubleCoeff euler
    rw [PowerSeries.coeff_zero_X_mul,map_zero,zero_smul]
  | succ r =>
    unfold doubleCoeff euler
    rw [PowerSeries.coeff_succ_X_mul,coeff_derivative_nsmul,map_nsmul]

/-- The SAME original degree term a0*b0^(d-2)*z^(2d-3)*F^d. -/
def degreeTerm (a b : ℝ) (f : ℕ → ℕ → ℝ) (d : ℕ) : Bivariate :=
  PowerSeries.C (PowerSeries.C (a*b^(d-2)))*PowerSeries.X^(2*d-3)*(series f)^d

theorem doubleCoeff_degreeTerm (a b : ℝ) (f : ℕ → ℕ → ℝ) (d q k : ℕ) :
    doubleCoeff (degreeTerm a b f d) (q+(2*d-3)) k =
      a*b^(d-2)*∑ j ∈ allocations d q, scalarCoefficient j f k := by
  unfold degreeTerm doubleCoeff
  rw [mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul,PowerSeries.coeff_C_mul]
  exact congrArg (fun z : ℝ => a*b^(d-2)*z) (doubleCoeff_power f d q k)

theorem doubleCoeff_degreeTerm_low (a b : ℝ) (f : ℕ → ℕ → ℝ) (d r k : ℕ)
    (h : r < 2*d-3) : doubleCoeff (degreeTerm a b f d) r k = 0 := by
  unfold degreeTerm doubleCoeff
  rw [mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',
    ite_eq_right (by omega : ¬ 2*d-3 ≤ r),mul_zero,map_zero]

/-- The rank r factor is EXACTLY the total spatial Euler derivative. -/
theorem doubleCoeff_euler_degreeTerm (a b : ℝ) (f : ℕ → ℕ → ℝ) (d q k : ℕ) :
    doubleCoeff (euler (degreeTerm a b f d)) (q+(2*d-3)) k =
      ((q+(2*d-3) : ℕ) : ℝ)*(a*b^(d-2)*∑ j ∈ allocations d q, scalarCoefficient j f k) := by
  rw [doubleCoeff_euler,doubleCoeff_degreeTerm,nsmul_eq_mul]

theorem actual_timeDerivative_coeff (A M R : ℝ) (r k : ℕ) :
    doubleCoeff (timeDerivative (series (scalarCoefficients A M R))) r k =
      scalarRhs A (scalarCoefficients A M R) k r := by
  rw [doubleCoeff_timeDerivative,doubleCoeff_series,nsmul_eq_mul]
  exact scalarCoefficients_equation A M R k r

theorem actual_initial_coeff (A M R : ℝ) (r : ℕ) :
    doubleCoeff (series (scalarCoefficients A M R)) r 0 = M/R^r := by
  rw [doubleCoeff_series,scalarCoefficients_zero]

end ProjectiveTwistorEinsteinGerms.ActualScalarBivariateCoefficients
end
