module

public import ProjectiveTwistorEinsteinGerms.Formal.SpatialDiagonal
public import ProjectiveTwistorEinsteinGerms.Formal.ParallelMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalParallelHomogeneity

open FixedTangent FormalNormalMetric FormalRadialization FormalParallelTransport
open FormalSpatialDiagonal
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem inverseSuccessor_spatial (n : ℕ) :
    FormalLinearODE.inverseSuccessor (Series R) n =
      MvPowerSeries.C (FormalLinearODE.inverseSuccessor R n) := by
  unfold FormalLinearODE.inverseSuccessor
  exact MvPowerSeries.algebraMap_apply

/-- Homogeneity of the ACTUAL initialized finite first-order recursion. -/
theorem coefficients_homogeneous (A : Index → Index → PowerSeries (Series R))
    (v : Index → Series R)
    (hA : ∀ (n : ℕ) (i j : Index),
      MvPowerSeries.IsHomogeneous (PowerSeries.coeff n (A i j)) (n + 1))
    (hv : ∀ i : Index, MvPowerSeries.IsHomogeneous (v i) 0)
    (n : ℕ) (i : Index) :
    MvPowerSeries.IsHomogeneous (FormalLinearODE.coefficients A v n i) n := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
      cases n with
      | zero =>
          rw [FormalLinearODE.coefficients_zero]
          exact hv i
      | succ n =>
          rw [FormalLinearODE.coefficients_step]
          apply homogeneous_neg
          rw [inverseSuccessor_spatial]
          have hc : MvPowerSeries.IsHomogeneous
              (FormalJacobi.convolution A (FormalLinearODE.coefficients A v) n i) (n + 1) := by
            unfold FormalJacobi.convolution
            apply homogeneous_sum
            intro j _
            apply homogeneous_sum
            intro k hk
            have hk' : k ≤ n := by
              have hlt := Finset.mem_range.mp hk
              omega
            have hm : MvPowerSeries.IsHomogeneous
                (PowerSeries.coeff k (A i j) * FormalLinearODE.coefficients A v (n - k) j)
                ((k + 1) + (n - k)) :=
              MvPowerSeries.IsHomogeneous.mul (hA k i j) (ih (n - k) (by omega) j)
            have hn : (k + 1) + (n - k) = n + 1 := by omega
            rw [hn] at hm
            exact @hm
          apply (homogeneous_iff_coeff_zero _ _).mpr
          intro d hd
          rw [MvPowerSeries.coeff_C_mul,MvPowerSeries.IsHomogeneous.coeff_eq_zero (@hc) hd,mul_zero]

theorem connection_coefficient_homogeneous (g : Metric R) (n : ℕ) (i k : Index) :
    MvPowerSeries.IsHomogeneous (PowerSeries.coeff n (connection g i k)) (n + 1) := by
  rw [connection_apply,map_sum]
  apply homogeneous_sum
  intro j _
  rw [PowerSeries.coeff_C_mul,time_coeff]
  have h : MvPowerSeries.IsHomogeneous
      (MvPowerSeries.X j * MvPowerSeries.homogeneousComponent n (christoffel g i j k)) (1 + n) :=
    MvPowerSeries.IsHomogeneous.mul (homogeneous_X j)
      (MvPowerSeries.isHomogeneous_homogeneousComponent (christoffel g i j k) n)
  rwa [Nat.add_comm 1 n] at h

theorem transport_isDiagonal (g : Metric R) (i j : Index) : IsDiagonal (transport g i j) := by
  intro n
  rw [transport_coeff]
  apply coefficients_homogeneous (connection g) (fun k => (1 : Metric R) k j)
    (connection_coefficient_homogeneous g)
  intro k
  apply (homogeneous_iff_coeff_zero _ _).mpr
  intro d hd
  classical
  have hd' : d ≠ 0 := by
    intro h
    apply hd
    rw [h]
    exact map_zero _
  by_cases hk : k = j
  · rw [Matrix.one_apply,ite_eq_left hk,MvPowerSeries.coeff_one,ite_eq_right hd']
  · rw [Matrix.one_apply,ite_eq_right hk,map_zero]

/-- The actual parallel frame reconstructed with one time coefficient per spatial index. -/
def spatialTransport (g : Metric R) : Metric R :=
  fun i j => reconstruct (transport g i j)

theorem radial_spatialTransport (g : Metric R) :
    (radial (R := R)).toRingHom.mapMatrix (spatialTransport g) = transport g := by
  funext i j
  exact radial_reconstruct (transport g i j) (transport_isDiagonal g i j)

theorem transport_fixed_spatial_coefficient_finite (g : Metric R) (i j : Index)
    (d : Index →₀ ℕ) :
    (fun n : ℕ => MvPowerSeries.coeff d (PowerSeries.coeff n (transport g i j))).HasFiniteSupport :=
  spatial_coefficients_finite (transport g i j) (transport_isDiagonal g i j) d

end ProjectiveTwistorEinsteinGerms.FormalParallelHomogeneity
