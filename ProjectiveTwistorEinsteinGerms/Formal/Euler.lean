module

public import ProjectiveTwistorEinsteinGerms.Formal.NormalMetric
public import Mathlib.Data.Finsupp.Weight

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalEuler

open FixedTangent FormalNormalMetric
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

section Coefficients
omit [Algebra ℂ R]

/-- The actual Euler derivation on the original four spatial variables. -/
def euler : Derivation R (Series R) (Series R) :=
  ∑ i : Index, (MvPowerSeries.X i : Series R) • MvPowerSeries.pderiv (R := R) i

theorem euler_apply (f : Series R) :
    euler f = ∑ i : Index, MvPowerSeries.X i * MvPowerSeries.pderiv i f := by
  simp only [euler,_root_.sum_apply,Derivation.smul_apply,smul_eq_mul]

theorem euler_X (i : Index) : euler (MvPowerSeries.X i : Series R) = MvPowerSeries.X i := by
  rw [euler_apply]
  simp [MvPowerSeries.pderiv_X,Pi.single_apply]

theorem euler_C (c : R) : euler (MvPowerSeries.C c : Series R) = 0 := by
  rw [euler_apply]
  simp only [MvPowerSeries.pderiv_C,mul_zero,Finset.sum_const_zero]

theorem coeff_X_pderiv (f : Series R) (d : Index →₀ ℕ) (i : Index) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * MvPowerSeries.pderiv i f) =
      MvPowerSeries.coeff d f * (d i : R) := by
  by_cases hi : d i = 0
  · have hn : ¬ Finsupp.single i 1 ≤ d := by
      simp only [Finsupp.single_le_iff,hi]
      omega
    rw [MvPowerSeries.X_def,MvPowerSeries.coeff_monomial_mul,
      ite_eq_right hn,hi,Nat.cast_zero,mul_zero]
  · have hdi : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hi
    have hd : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hdi
    rw [MvPowerSeries.X_def,MvPowerSeries.coeff_monomial_mul,
      ite_eq_left hd,one_mul,MvPowerSeries.coeff_pderiv,
      tsub_add_cancel_of_le hd,Finsupp.tsub_apply,Finsupp.single_eq_same,
      Nat.cast_sub hdi,Nat.cast_one,sub_add_cancel]

theorem coeff_euler (f : Series R) (d : Index →₀ ℕ) :
    MvPowerSeries.coeff d (euler f) = MvPowerSeries.coeff d f * (d.degree : R) := by
  rw [euler_apply,map_sum]
  simp_rw [coeff_X_pderiv]
  rw [← Finset.mul_sum,Finsupp.degree_eq_sum,Nat.cast_sum]

end Coefficients

/-- Nonzero complex integers are mapped as UNITS;the coefficient ring need
not be a field or a domain,and can have zero divisors. -/
theorem coeff_eigen_zero (f : Series R) (n : ℕ) (hE : euler f = n • f)
    (d : Index →₀ ℕ) (hd : d.degree ≠ n) : MvPowerSeries.coeff d f = 0 := by
  have hc := congrArg (MvPowerSeries.coeff d) hE
  rw [coeff_euler,map_nsmul,nsmul_eq_mul] at hc
  have hn : (d.degree : ℂ)-(n : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hd
  let u : R := algebraMap ℂ R (((d.degree : ℂ)-(n : ℂ))⁻¹)
  have hu : ((d.degree : R)-(n : R))*u = 1 := by
    calc
      _ = algebraMap ℂ R (((d.degree : ℂ)-(n : ℂ))*((d.degree : ℂ)-(n : ℂ))⁻¹) := by
        simp only [u,map_mul,map_sub,map_natCast]
      _ = 1 := by rw [mul_inv_cancel₀ hn,map_one]
  have hz : MvPowerSeries.coeff d f*((d.degree : R)-(n : R)) = 0 := by
    linear_combination hc
  calc
    _ = MvPowerSeries.coeff d f * 1 := by rw [mul_one]
    _ = MvPowerSeries.coeff d f * (((d.degree : R)-(n : R))*u) := by rw [hu]
    _ = (MvPowerSeries.coeff d f*((d.degree : R)-(n : R)))*u := (mul_assoc _ _ _).symm
    _ = 0 := by rw [hz,zero_mul]

/-- Euler eigenvectors with their possible homogeneous part zero are zero,
proved coefficientwise over the original complex parameter algebra. -/
theorem eigen_zero (f : Series R) (n : ℕ) (hE : euler f = n • f)
    (hn : ∀ d : Index →₀ ℕ, d.degree = n → MvPowerSeries.coeff d f = 0) : f = 0 := by
  apply MvPowerSeries.ext
  intro d
  change MvPowerSeries.coeff d f = 0
  by_cases hd : d.degree = n
  · exact hn d hd
  · exact coeff_eigen_zero f n hE d hd

theorem euler_zero_constant_zero (f : Series R) (hE : euler f = 0)
    (h0 : MvPowerSeries.constantCoeff f = 0) : f = 0 := by
  apply eigen_zero f 0 (by simpa only [zero_nsmul] using hE)
  intro d hd
  have hz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hd
  subst d
  simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using h0

end ProjectiveTwistorEinsteinGerms.FormalEuler
