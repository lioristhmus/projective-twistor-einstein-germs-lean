module

public import ProjectiveTwistorEinsteinGerms.Formal.RadialParallel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalParallelVariation

open FixedTangent FormalNormalMetric FormalParallelTransport FormalParallelMetric
open FormalSpatialDiagonal FormalParallelHomogeneity FormalSpatialParallelFrame
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

omit [Algebra ℂ R] in
theorem derivative_one : derivative (1 : TimeMatrix R) = 0 := by
  funext i j
  change PowerSeries.derivative ((1 : TimeMatrix R) i j) = 0
  classical
  by_cases hij : i = j <;> simp [Matrix.one_apply,hij]

theorem reverse_initial (g : Metric R) :
    (PowerSeries.constantCoeff : PowerSeries (Series R) →+* Series R).mapMatrix
      (reverseTransport g) = 1 := by
  have h := congrArg
    (PowerSeries.constantCoeff : PowerSeries (Series R) →+* Series R).mapMatrix
    (reverse_mul_transport g)
  rw [map_mul,map_one,transport_initial,mul_one] at h
  exact h

/-- Evolution of the ACTUAL inverse frame, proved from its actual inverse identities. -/
theorem reverse_derivative (g : Metric R) :
    derivative (reverseTransport g) = reverseTransport g * connection g := by
  have he : derivative (reverseTransport g) * transport g +
      reverseTransport g * derivative (transport g) = 0 := by
    rw [← derivative_mul,reverse_mul_transport,derivative_one]
  have hq : derivative (reverseTransport g) * transport g =
      -(reverseTransport g * derivative (transport g)) := eq_neg_of_add_eq_zero_left he
  have hp : derivative (transport g) = -(connection g * transport g) :=
    eq_neg_of_add_eq_zero_left (transport_equation g)
  calc
    _ = derivative (reverseTransport g) * (transport g * reverseTransport g) := by
      rw [transport_mul_reverse,mul_one]
    _ = (derivative (reverseTransport g) * transport g) * reverseTransport g :=
      (Matrix.mul_assoc _ _ _).symm
    _ = (-(reverseTransport g * derivative (transport g))) * reverseTransport g :=
      congrArg (fun M : TimeMatrix R => M * reverseTransport g) hq
    _ = reverseTransport g * connection g := by
      rw [hp,Matrix.mul_neg,neg_neg,Matrix.mul_assoc,Matrix.mul_assoc,
        transport_mul_reverse,mul_one]

def reverseInitial (g : Metric R) (v : Index → R) : Index → PowerSeries (Series R) :=
  reverseTransport g *ᵥ (fun i => PowerSeries.C (MvPowerSeries.C (v i)))

theorem reverseInitial_initial (g : Metric R) (v : Index → R) (i : Index) :
    PowerSeries.coeff 0 (reverseInitial g v i) = MvPowerSeries.C (v i) := by
  change PowerSeries.coeff 0
    (∑ j : Index, reverseTransport g i j * PowerSeries.C (MvPowerSeries.C (v j))) = _
  rw [map_sum]
  calc
    _ = ∑ j : Index, (1 : Metric R) i j * MvPowerSeries.C (v j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,PowerSeries.constantCoeff_C]
      have h := congrArg (fun M : Metric R => M i j) (reverse_initial g)
      exact congrArg (fun z : Series R => z * MvPowerSeries.C (v j)) h
    _ = MvPowerSeries.C (v i) := congrFun (Matrix.one_mulVec (fun j => MvPowerSeries.C (v j))) i

/-- Actual coordinate-variation candidate in the parallel initial frame.
Its original curvature/Jacobi differential equation remains a separate theorem. -/
def jacobiField (g : Metric R) (v : Index → R) (i : Index) : PowerSeries (Series R) :=
  PowerSeries.X * reverseInitial g v i

theorem jacobi_initial (g : Metric R) (v : Index → R) (i : Index) :
    PowerSeries.coeff 0 (jacobiField g v i) = 0 :=
  PowerSeries.coeff_zero_X_mul _

theorem jacobi_derivative_initial (g : Metric R) (v : Index → R) (i : Index) :
    PowerSeries.coeff 0 (PowerSeries.derivative (jacobiField g v i)) =
      MvPowerSeries.C (v i) := by
  rw [PowerSeries.coeff_derivative]
  simp only [Nat.cast_zero,zero_add,mul_one]
  change PowerSeries.coeff (0 + 1) (PowerSeries.X * reverseInitial g v i) = _
  rw [PowerSeries.coeff_succ_X_mul,reverseInitial_initial]

theorem jacobi_coeff_succ (g : Metric R) (v : Index → R) (n : ℕ) (i : Index) :
    PowerSeries.coeff (n + 1) (jacobiField g v i) =
      ∑ j : Index, PowerSeries.coeff n (reverseTransport g i j) * MvPowerSeries.C (v j) := by
  change PowerSeries.coeff (n + 1) (PowerSeries.X *
    (∑ j : Index, reverseTransport g i j * PowerSeries.C (MvPowerSeries.C (v j)))) = _
  rw [PowerSeries.coeff_succ_X_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact PowerSeries.coeff_mul_C _ _ _

theorem jacobi_coeff_homogeneous (g : Metric R) (v : Index → R) (n : ℕ) (i : Index) :
    MvPowerSeries.IsHomogeneous (PowerSeries.coeff (n + 1) (jacobiField g v i)) n := by
  rw [jacobi_coeff_succ]
  apply homogeneous_sum
  intro j _
  apply (homogeneous_iff_coeff_zero _ _).mpr
  intro d hd
  rw [MvPowerSeries.coeff_mul_C,
    MvPowerSeries.IsHomogeneous.coeff_eq_zero (reverseTransport_isDiagonal g i j n) hd,zero_mul]

theorem jacobi_fixed_spatial_coefficient_finite (g : Metric R) (v : Index → R)
    (i : Index) (d : Index →₀ ℕ) :
    (fun n : ℕ => MvPowerSeries.coeff d (PowerSeries.coeff n (jacobiField g v i))).HasFiniteSupport := by
  apply (Set.finite_singleton (d.degree + 1)).subset
  intro n hn
  change n = d.degree + 1
  cases n with
  | zero =>
      exfalso
      apply hn
      change MvPowerSeries.coeff d (PowerSeries.coeff 0 (jacobiField g v i)) = 0
      rw [jacobi_initial,map_zero]
  | succ n =>
      by_contra h
      have hd : d.degree ≠ n := by omega
      exact hn (MvPowerSeries.IsHomogeneous.coeff_eq_zero (jacobi_coeff_homogeneous g v n i) hd)

/-- Shifted finite reconstruction; the extra time degree is retained. -/
def jacobiSpatial (g : Metric R) (v : Index → R) (i : Index) : Series R :=
  fun d => MvPowerSeries.coeff d (PowerSeries.coeff (d.degree + 1) (jacobiField g v i))

theorem jacobiSpatial_coeff (g : Metric R) (v : Index → R) (i : Index) (d : Index →₀ ℕ) :
    MvPowerSeries.coeff d (jacobiSpatial g v i) =
      MvPowerSeries.coeff d (PowerSeries.coeff (d.degree + 1) (jacobiField g v i)) := rfl

theorem jacobiSpatial_eq_actual_inverse (g : Metric R) (v : Index → R) :
    jacobiSpatial g v = spatialReverse g *ᵥ (fun i => MvPowerSeries.C (v i)) := by
  funext i
  apply MvPowerSeries.ext
  intro d
  change MvPowerSeries.coeff d (jacobiSpatial g v i) =
    MvPowerSeries.coeff d (∑ j : Index, spatialReverse g i j * MvPowerSeries.C (v j))
  rw [jacobiSpatial_coeff,jacobi_coeff_succ,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [MvPowerSeries.coeff_mul_C,MvPowerSeries.coeff_mul_C]
  have h : MvPowerSeries.coeff d (PowerSeries.coeff d.degree (reverseTransport g i j)) =
      MvPowerSeries.coeff d (spatialReverse g i j) := by
    rw [← reconstruct_coeff,reconstruct_reverseTransport]
  rw [h]

end ProjectiveTwistorEinsteinGerms.FormalParallelVariation
