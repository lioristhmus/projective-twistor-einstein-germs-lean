module

public import ProjectiveTwistorEinsteinGerms.Formal.ParallelHomogeneity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalSpatialParallelFrame

open FixedTangent FormalNormalMetric FormalRadialization FormalParallelTransport
open FormalParallelMetric FormalSpatialDiagonal FormalParallelHomogeneity

variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem spatialTransport_initial (g : Metric R) :
    (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix (spatialTransport g) = 1 := by
  funext i j
  change MvPowerSeries.constantCoeff (reconstruct (transport g i j)) =
    (1 : Matrix Index Index R) i j
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,reconstruct_coeff]
  change MvPowerSeries.coeff 0 (PowerSeries.coeff 0 (transport g i j)) = _
  have h := congrArg (fun M : Metric R => M i j) (transport_initial g)
  change PowerSeries.constantCoeff (transport g i j) = (1 : Metric R) i j at h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h]
  classical
  by_cases hij : i = j
  · simp only [Matrix.one_apply,ite_eq_left hij,MvPowerSeries.coeff_one,ite_true]
  · simp only [Matrix.one_apply,ite_eq_right hij,map_zero]

theorem spatialTransport_determinant_isUnit (g : Metric R) :
    IsUnit (spatialTransport g).det := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det,spatialTransport_initial,Matrix.det_one]
  exact isUnit_one

def spatialReverse (g : Metric R) : Metric R := (spatialTransport g)⁻¹

theorem spatialTransport_mul_reverse (g : Metric R) :
    spatialTransport g * spatialReverse g = 1 :=
  Matrix.mul_nonsing_inv _ (spatialTransport_determinant_isUnit g)

theorem spatialReverse_mul_transport (g : Metric R) :
    spatialReverse g * spatialTransport g = 1 :=
  Matrix.nonsing_inv_mul _ (spatialTransport_determinant_isUnit g)

/-- Genuine radialization identifies the actual spatial inverse with the actual time inverse. -/
theorem radial_spatialReverse (g : Metric R) :
    (radial (R := R)).toRingHom.mapMatrix (spatialReverse g) = reverseTransport g := by
  have hl : (radial (R := R)).toRingHom.mapMatrix (spatialReverse g) * transport g = 1 := by
    rw [← radial_spatialTransport g,← map_mul,spatialReverse_mul_transport,map_one]
  exact left_inv_eq_right_inv hl (transport_mul_reverse g)

theorem reverseTransport_isDiagonal (g : Metric R) (i j : Index) :
    IsDiagonal (reverseTransport g i j) := by
  have h := congrArg (fun M : TimeMatrix R => M i j) (radial_spatialReverse g)
  change radial (spatialReverse g i j) = reverseTransport g i j at h
  rw [← h]
  exact radial_isDiagonal _

theorem reconstruct_reverseTransport (g : Metric R) (i j : Index) :
    reconstruct (reverseTransport g i j) = spatialReverse g i j := by
  have h := congrArg (fun M : TimeMatrix R => M i j) (radial_spatialReverse g)
  change radial (spatialReverse g i j) = reverseTransport g i j at h
  rw [← h,reconstruct_radial]

theorem reverse_fixed_spatial_coefficient_finite (g : Metric R) (i j : Index)
    (d : Index →₀ ℕ) :
    (fun n : ℕ => MvPowerSeries.coeff d (PowerSeries.coeff n (reverseTransport g i j))).HasFiniteSupport :=
  spatial_coefficients_finite _ (reverseTransport_isDiagonal g i j) d

/-- The finite reconstructed frame preserves the SAME original spatial metric. -/
theorem spatialTransport_preserves_metric (g : Metric R) (hg : IsMarkedMetric g) :
    (spatialTransport g).transpose * g * spatialTransport g = eta := by
  have he : (radial (R := R)).toRingHom.mapMatrix (eta : Metric R) =
      (PowerSeries.C : Series R →+* PowerSeries (Series R)).mapMatrix (eta : Metric R) := by
    funext i j
    change radial (eta i j) = PowerSeries.C (eta i j)
    unfold eta
    exact radial_C _
  have hm : (radial (R := R)).toRingHom.mapMatrix
      ((spatialTransport g).transpose * g * spatialTransport g) =
        (radial (R := R)).toRingHom.mapMatrix (eta : Metric R) := by
    rw [map_mul,map_mul]
    change ((radial (R := R)).toRingHom.mapMatrix (spatialTransport g)).transpose *
      radialMetric g * (radial (R := R)).toRingHom.mapMatrix (spatialTransport g) = _
    rw [radial_spatialTransport,he]
    exact transport_preserves_metric g hg
  funext i j
  apply radial_injective
  exact congrArg (fun M : TimeMatrix R => M i j) hm

end ProjectiveTwistorEinsteinGerms.FormalSpatialParallelFrame
