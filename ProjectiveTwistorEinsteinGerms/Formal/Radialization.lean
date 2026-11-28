module

public import ProjectiveTwistorEinsteinGerms.Formal.Euler
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalRadialization

open FixedTangent FormalNormalMetric FormalEuler
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The actual coordinate images for the radial substitution x ↦ t x. -/
def coordinate (i : Index) : PowerSeries (Series R) :=
  PowerSeries.C (MvPowerSeries.X i) * PowerSeries.X

theorem coordinate_constant (i : Index) :
    MvPowerSeries.constantCoeff (coordinate (R := R) i) = 0 := by
  change PowerSeries.constantCoeff (PowerSeries.C (MvPowerSeries.X i) * PowerSeries.X) = 0
  simp

theorem coordinate_hasSubst : MvPowerSeries.HasSubst (coordinate (R := R)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero coordinate_constant

/-- Genuine substitution, with no assumed radial curve or solution witness. -/
def radial : Series R →ₐ[R] PowerSeries (Series R) :=
  MvPowerSeries.substAlgHom coordinate_hasSubst

theorem radial_apply (f : Series R) :
    radial f = MvPowerSeries.subst coordinate f :=
  congrFun (MvPowerSeries.coe_substAlgHom coordinate_hasSubst) f

theorem radial_X (i : Index) :
    radial (MvPowerSeries.X i : Series R) = coordinate i := by
  rw [radial_apply,MvPowerSeries.subst_X coordinate_hasSubst]

theorem radial_C (c : R) :
    radial (MvPowerSeries.C c : Series R) = PowerSeries.C (MvPowerSeries.C c) := by
  simpa only [MvPowerSeries.algebraMap_apply,PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self,RingHom.id_apply,PowerSeries.C_apply] using (radial (R := R)).commutes c

theorem coordinate_product (d : Index →₀ ℕ) :
    d.prod (fun i n => (coordinate (R := R) i) ^ n) =
      PowerSeries.C (MvPowerSeries.monomial d 1) * PowerSeries.X ^ d.degree := by
  simp only [coordinate,mul_pow,Finsupp.prod_mul]
  have hC : d.prod (fun i n => (PowerSeries.C (MvPowerSeries.X i : Series R)) ^ n) =
      PowerSeries.C (d.prod (fun i n => (MvPowerSeries.X i : Series R) ^ n)) := by
    rw [map_finsuppProd]
    apply congrArg (Finsupp.prod d)
    funext i n
    exact (map_pow PowerSeries.C (MvPowerSeries.X i) n).symm
  rw [hC,← MvPowerSeries.monomial_one_eq]
  congr 1
  exact Finset.prod_pow_eq_pow_sum d.support (fun i => d i) PowerSeries.X

theorem time_coeff_coordinate_product (d : Index →₀ ℕ) (r : ℕ) :
    PowerSeries.coeff r (d.prod (fun i n => (coordinate (R := R) i) ^ n)) =
      if r = d.degree then MvPowerSeries.monomial d 1 else 0 := by
  rw [coordinate_product,PowerSeries.coeff_C_mul_X_pow]

/-- Exact double coefficients; there is no factorial in radial substitution. -/
theorem spatial_time_coeff (f : Series R) (r : ℕ) (d : Index →₀ ℕ) :
    MvPowerSeries.coeff d (PowerSeries.coeff r (radial f)) =
      if d.degree = r then MvPowerSeries.coeff d f else 0 := by
  classical
  rw [radial_apply]
  change MvPowerSeries.coeff d
    (MvPowerSeries.coeff (Finsupp.single () r) (MvPowerSeries.subst coordinate f)) = _
  rw [MvPowerSeries.coeff_subst coordinate_hasSubst]
  rw [map_finsum (MvPowerSeries.coeff d)
    (MvPowerSeries.coeff_subst_finite coordinate_hasSubst f (Finsupp.single () r))]
  have ht (e : Index →₀ ℕ) :
      MvPowerSeries.coeff d
        (MvPowerSeries.coeff e f •
          MvPowerSeries.coeff (Finsupp.single () r)
            (e.prod (fun i n => (coordinate (R := R) i) ^ n))) =
        if e = d then (if d.degree = r then MvPowerSeries.coeff d f else 0) else 0 := by
    change MvPowerSeries.coeff d
      (MvPowerSeries.coeff e f •
        PowerSeries.coeff r (e.prod (fun i n => (coordinate (R := R) i) ^ n))) = _
    rw [time_coeff_coordinate_product]
    by_cases he : e = d
    · subst e
      rw [ite_eq_left rfl]
      by_cases hr : r = d.degree
      · rw [ite_eq_left hr,ite_eq_left hr.symm,map_smul,
          MvPowerSeries.coeff_monomial_same,smul_eq_mul,mul_one]
      · rw [ite_eq_right hr,ite_eq_right (Ne.symm hr),smul_zero,map_zero]
    · rw [ite_eq_right he]
      by_cases hr : r = e.degree
      · rw [ite_eq_left hr,map_smul,MvPowerSeries.coeff_monomial,
          ite_eq_right (Ne.symm he),smul_zero]
      · rw [ite_eq_right hr,smul_zero,map_zero]
  rw [finsum_eq_single _ d (fun e he => by rw [ht,ite_eq_right he])]
  rw [ht,ite_eq_left rfl]

theorem time_coeff (f : Series R) (r : ℕ) :
    PowerSeries.coeff r (radial f) = MvPowerSeries.homogeneousComponent r f := by
  apply MvPowerSeries.ext
  intro d
  rw [spatial_time_coeff,MvPowerSeries.coeff_homogeneousComponent]

theorem radial_injective : Function.Injective (radial (R := R)) := by
  intro f g h
  apply MvPowerSeries.ext
  intro d
  have hd := congrArg (fun p => MvPowerSeries.coeff d (PowerSeries.coeff d.degree p)) h
  simpa only [spatial_time_coeff,ite_true] using hd

theorem radial_constant (f : Series R) :
    PowerSeries.constantCoeff (radial f) = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
  apply MvPowerSeries.ext
  intro d
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,spatial_time_coeff]
  simp only [Finsupp.degree_eq_zero_iff,MvPowerSeries.coeff_C]
  split_ifs with hd
  · subst d
    rfl
  · rfl

/-- Multiplying the actual time derivative by t gives the actual Euler derivative. -/
theorem time_mul_derivative (f : Series R) :
    PowerSeries.X * PowerSeries.derivative (radial f) = radial (euler f) := by
  apply PowerSeries.ext
  intro r
  cases r with
  | zero =>
      rw [PowerSeries.coeff_zero_X_mul]
      apply MvPowerSeries.ext
      intro d
      rw [map_zero,spatial_time_coeff,coeff_euler]
      by_cases hd : d.degree = 0 <;> simp [hd]
  | succ r =>
      rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,time_coeff]
      rw [show MvPowerSeries.homogeneousComponent (r + 1) f * (r + 1) =
        (r + 1) • MvPowerSeries.homogeneousComponent (r + 1) f by
          simp [nsmul_eq_mul,mul_comm]]
      apply MvPowerSeries.ext
      intro d
      rw [map_nsmul,MvPowerSeries.coeff_homogeneousComponent,spatial_time_coeff,coeff_euler]
      by_cases hd : d.degree = r + 1 <;> simp [hd,nsmul_eq_mul,mul_comm]

/-- Formal chain rule for the actual substitution on the original coordinates. -/
theorem derivative_radial (f : Series R) :
    PowerSeries.derivative (radial f) =
      ∑ i : Index, PowerSeries.C (MvPowerSeries.X i) * radial (MvPowerSeries.pderiv i f) := by
  have h : PowerSeries.X * PowerSeries.derivative (radial f) =
      PowerSeries.X *
        (∑ i : Index, PowerSeries.C (MvPowerSeries.X i) * radial (MvPowerSeries.pderiv i f)) := by
    rw [time_mul_derivative,euler_apply,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,radial_X,coordinate]
    ring
  apply PowerSeries.ext
  intro r
  have hr := congrArg (PowerSeries.coeff (r + 1)) h
  simpa only [PowerSeries.coeff_succ_X_mul] using hr

end ProjectiveTwistorEinsteinGerms.FormalRadialization
