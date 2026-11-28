module

public import ProjectiveTwistorEinsteinGerms.Formal.RadialCurvature
public import ProjectiveTwistorEinsteinGerms.Formal.ParallelVariation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalTimeRadialCurvature

open FixedTangent FormalNormalMetric FormalEuler FormalRadialization FormalMetricCurvature
open FormalRadialCurvature FormalParallelTransport FormalParallelMetric FormalRadialParallel
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Actual coordinate R(-,x)x along t*x, with the two velocities constant C(X). -/
def timeJacobiOperator (g : Metric R) : TimeMatrix R := fun i j =>
  ∑ b : Index, ∑ c : Index,
    radial (curvature g j b c i) * velocity b * velocity c

theorem radial_spatialConnection (g : Metric R) (i j : Index) :
    radial (spatialConnection g i j) = PowerSeries.X * connection g i j := by
  change radial (∑ b : Index, christoffel g i b j * MvPowerSeries.X b) =
    PowerSeries.X * (∑ b : Index, PowerSeries.C (MvPowerSeries.X b) * radial (christoffel g i b j))
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul,radial_X,coordinate]
  ring

theorem radial_coordinateJacobiOperator (g : Metric R) (i j : Index) :
    radial (coordinateJacobiOperator g i j) =
      PowerSeries.X * (PowerSeries.X * timeJacobiOperator g i j) := by
  change radial (∑ b : Index, ∑ c : Index,
    curvature g j b c i * MvPowerSeries.X b * MvPowerSeries.X c) =
      PowerSeries.X * (PowerSeries.X * (∑ b : Index, ∑ c : Index,
        radial (curvature g j b c i) * velocity b * velocity c))
  simp only [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [map_mul,map_mul,radial_X,radial_X,coordinate,coordinate]
  unfold velocity
  ring

theorem radial_spatialConnection_square (g : Metric R) (i j : Index) :
    radial ((spatialConnection g * spatialConnection g) i j) =
      PowerSeries.X * (PowerSeries.X * (connection g * connection g) i j) := by
  change radial (∑ m : Index, spatialConnection g i m * spatialConnection g m j) =
    PowerSeries.X * (PowerSeries.X * (∑ m : Index, connection g i m * connection g m j))
  simp only [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_mul,radial_spatialConnection,radial_spatialConnection]
  ring

theorem radial_euler_spatialConnection (g : Metric R) (i j : Index) :
    radial (euler (spatialConnection g i j)) =
      PowerSeries.X * connection g i j +
        PowerSeries.X * (PowerSeries.X * PowerSeries.derivative (connection g i j)) := by
  rw [← time_mul_derivative,radial_spatialConnection,Derivation.leibniz,PowerSeries.derivative_X]
  simp only [smul_eq_mul,mul_one]
  ring

/-- Actual geodesic radial curvature equation needed by the actual Jacobi field.
Cancellation is by coefficient shifts, not by a domain or time-unit assumption. -/
theorem geodesic_time_curvature_identity (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (i j : Index) :
    (connection g i j + connection g i j) + PowerSeries.X *
      (PowerSeries.derivative (connection g i j) +
        (connection g * connection g) i j + timeJacobiOperator g i j) = 0 := by
  have h := congrArg (radial (R := R)) (geodesic_curvature_identity g hg hGeo i j)
  simp only [map_add,map_zero,radial_coordinateJacobiOperator,radial_euler_spatialConnection,
    radial_spatialConnection,radial_spatialConnection_square] at h
  apply time_mul_zero_cancel
  calc
    _ = PowerSeries.X * (PowerSeries.X * timeJacobiOperator g i j) +
        (PowerSeries.X * connection g i j +
          PowerSeries.X * (PowerSeries.X * PowerSeries.derivative (connection g i j))) +
        PowerSeries.X * connection g i j +
        PowerSeries.X * (PowerSeries.X * (connection g * connection g) i j) := by ring
    _ = 0 := h

/-- Transport conjugation of the ACTUAL coordinate operator. Identification with
the source completed-C radial matrix is a separate, still open requirement. -/
def parallelJacobiOperator (g : Metric R) : TimeMatrix R :=
  reverseTransport g * timeJacobiOperator g * transport g

theorem parallelJacobi_transport (g : Metric R) :
    transport g * parallelJacobiOperator g = timeJacobiOperator g * transport g := by
  unfold parallelJacobiOperator
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,transport_mul_reverse,one_mul]

end ProjectiveTwistorEinsteinGerms.FormalTimeRadialCurvature
