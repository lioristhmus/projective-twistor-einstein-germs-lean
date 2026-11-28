module

public import ProjectiveTwistorEinsteinGerms.Formal.JacobiKernels
public import ProjectiveTwistorEinsteinGerms.Formal.CompletedOperatorKernels
public import ProjectiveTwistorEinsteinGerms.Formal.CompletedOperatorHomogeneity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalOriginalJacobiGauss

open FixedTangent Spinor FormalNormalMetric FormalParallelTransport FormalRadialParallel
open FormalRadialization FormalActualVariationGram FormalActualJacobiRecovery
open FormalOriginalCompletedCurvature FormalPrescribedMetric FormalCompletedOperatorHomogeneity
open FormalCompletedOperatorKernels FormalJacobiKernels
open scoped BigOperators Matrix

section Basis

variable {R : Type*} [CommRing R]

theorem constant_initialBasis (j k : Index) :
    MvPowerSeries.C (initialBasis (R := R) j k) = (1 : Metric R) k j :=
  congrArg (fun M : Metric R => M k j) (map_one (MvPowerSeries.C : R →+* Series R).mapMatrix)

theorem basis_decomposition (v : Index → Series R) (k : Index) :
    (∑ j : Index, v j * MvPowerSeries.C (initialBasis (R := R) j k)) = v k := by
  simp [constant_initialBasis,Matrix.one_apply]

theorem covector_basis_decomposition (v : Index → Series R) (j : Index) :
    (∑ i : Index, v i * MvPowerSeries.C (initialBasis (R := R) j i)) = v j := by
  simp [constant_initialBasis,Matrix.one_apply]

end Basis

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Linear combination of the SAME initialized basis solutions. -/
theorem series_basis_combination (K : TimeMatrix R) (v : Index → Series R) (i : Index) :
    (∑ j : Index, PowerSeries.C (v j) * FormalJacobi.series (fun a b : Index => K a b)
      (fun k => MvPowerSeries.C (initialBasis (R := R) j k)) i) =
    FormalJacobi.series (fun a b : Index => K a b) v i := by
  calc
    _ = ∑ j : Index, FormalJacobi.series (fun a b : Index => K a b)
        (fun k => v j * MvPowerSeries.C (initialBasis (R := R) j k)) i := by
      apply Finset.sum_congr rfl
      intro j _
      exact (series_constant_mul (fun a b : Index => K a b)
        (fun k => MvPowerSeries.C (initialBasis (R := R) j k)) (v j) i).symm
    _ = FormalJacobi.series (fun a b : Index => K a b)
        (fun k => ∑ j : Index, v j * MvPowerSeries.C (initialBasis (R := R) j k)) i :=
      (series_sum (fun a b : Index => K a b)
        (fun j k => v j * MvPowerSeries.C (initialBasis (R := R) j k)) i).symm
    _ = _ := by
      have hv : (fun k => ∑ j : Index, v j * MvPowerSeries.C (initialBasis (R := R) j k)) = v :=
        funext (basis_decomposition v)
      rw [hv]

omit [Algebra ℂ R] in
theorem radial_variable (i : Index) :
    radial (MvPowerSeries.X i : Series R) = PowerSeries.X * velocity i := by
  rw [radial_X]
  change velocity i * PowerSeries.X = PowerSeries.X * velocity i
  exact mul_comm _ _

theorem radial_fixedLinear (i : Index) :
    radial (fixedLinear (R := R) i) = PowerSeries.X * PowerSeries.C (fixedLinear i) := by
  calc
    _ = ∑ a : Index, PowerSeries.C (eta i a) * (PowerSeries.X * velocity a) := by
      unfold fixedLinear
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_mul]
      change radial (MvPowerSeries.C (metricOver R i a)) * radial (MvPowerSeries.X a) =
        PowerSeries.C (MvPowerSeries.C (metricOver R i a)) * (PowerSeries.X * velocity a)
      rw [radial_C,radial_variable]
    _ = PowerSeries.X * PowerSeries.C (fixedLinear i) := by
      unfold fixedLinear
      rw [map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_mul]
      change PowerSeries.C (eta i a) * (PowerSeries.X * velocity a) =
        PowerSeries.X * (PowerSeries.C (eta i a) * velocity a)
      ring

/-- SAME finite readout fixes the spatial radial vector; no time1 evaluation. -/
theorem completed_readout_right (U : FreeLists R) (Λ : R) (i : Index) :
    (∑ j : Index, recurrenceReadout (completedOperator U Λ) i j * MvPowerSeries.X j) =
      MvPowerSeries.X i := by
  apply (radial_injective (R := R))
  calc
    _ = ∑ j : Index, radial (recurrenceReadout (completedOperator U Λ) i j) *
        (PowerSeries.X * velocity j) := by
      simp only [map_sum,map_mul,radial_variable]
    _ = ∑ j : Index, velocity j * FormalJacobi.series (fun a b : Index => completedOperator U Λ a b)
        (fun k => MvPowerSeries.C (initialBasis (R := R) j k)) i := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = velocity j * (PowerSeries.X * radial (recurrenceReadout (completedOperator U Λ) i j)) := by ring
        _ = _ := congrArg (fun z => velocity j * z) (completed_readout_radial U Λ i j)
    _ = FormalJacobi.series (fun a b : Index => completedOperator U Λ a b)
        (fun k => MvPowerSeries.X k) i :=
      series_basis_combination (completedOperator U Λ) (fun k => MvPowerSeries.X k) i
    _ = PowerSeries.X * velocity i := right_kernel_series
      (fun a b : Index => completedOperator U Λ a b) (fun k => MvPowerSeries.X k)
      (completedOperator_right_kernel U Λ) i
    _ = _ := (radial_variable i).symm

/-- SAME finite readout preserves the original eta-lowered radial covector. -/
theorem completed_readout_left (U : FreeLists R) (Λ : R) (j : Index) :
    (∑ i : Index, fixedLinear i * recurrenceReadout (completedOperator U Λ) i j) = fixedLinear j := by
  apply (radial_injective (R := R))
  calc
    _ = ∑ i : Index, (PowerSeries.X * PowerSeries.C (fixedLinear i)) *
        radial (recurrenceReadout (completedOperator U Λ) i j) := by
      simp only [map_sum,map_mul,radial_fixedLinear]
    _ = ∑ i : Index, PowerSeries.C (fixedLinear i) *
        FormalJacobi.series (fun a b : Index => completedOperator U Λ a b)
          (fun k => MvPowerSeries.C (initialBasis (R := R) j k)) i := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = PowerSeries.C (fixedLinear i) *
            (PowerSeries.X * radial (recurrenceReadout (completedOperator U Λ) i j)) := by ring
        _ = _ := congrArg (fun z => PowerSeries.C (fixedLinear i) * z)
          (completed_readout_radial U Λ i j)
    _ = PowerSeries.X * PowerSeries.C
        (∑ i : Index, fixedLinear i * MvPowerSeries.C (initialBasis (R := R) j i)) :=
      left_kernel_series (fun a b : Index => completedOperator U Λ a b)
        (fun i => fixedLinear i) (completedOperator_left_kernel U Λ)
        (fun k => MvPowerSeries.C (initialBasis (R := R) j k))
    _ = PowerSeries.X * PowerSeries.C (fixedLinear j) :=
      congrArg (fun z : Series R => PowerSeries.X * PowerSeries.C z)
        (covector_basis_decomposition (fun i => fixedLinear (R := R) i) j)
    _ = _ := (radial_fixedLinear j).symm

/-- Literal Gauss identity for the SAME source-C candidate, without a metric witness. -/
theorem candidate_isGaussNormal (U : FreeLists R) (Λ : R) : GaussNormal (candidateMetric U Λ) := by
  let A : Metric R := recurrenceReadout (completedOperator U Λ)
  let x : Index → Series R := fun i => MvPowerSeries.X i
  let ell : Index → Series R := fun i => fixedLinear i
  have hx : A *ᵥ x = x := by
    funext i
    exact completed_readout_right U Λ i
  have he : tangentMatrix *ᵥ x = ell := by
    funext i
    rfl
  have hl : A.transpose *ᵥ ell = ell := by
    funext i
    change (∑ j : Index, A j i * fixedLinear j) = fixedLinear i
    calc
      _ = ∑ j : Index, fixedLinear j * A j i := by
        apply Finset.sum_congr rfl
        intro j _
        exact mul_comm _ _
      _ = _ := completed_readout_left U Λ i
  have hg : candidateMetric U Λ *ᵥ x = ell := by
    change (A.transpose * tangentMatrix * A) *ᵥ x = ell
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hx,he,hl]
  intro i
  exact congrFun hg i

/-- Actual geodesic-normal condition, using the already proved SAME candidate mark. -/
theorem candidate_isGeodesicNormal (U : FreeLists R) (Λ : R) :
    GeodesicNormal (candidateMetric U Λ) :=
  gauss_geodesic (candidateMetric U Λ) (candidate_isMarkedMetric U Λ).1 (candidate_isGaussNormal U Λ)

end ProjectiveTwistorEinsteinGerms.FormalOriginalJacobiGauss
