module

public import ProjectiveTwistorEinsteinGerms.Formal.MetricNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.OrderedCurvatureUniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalJacobiReadoutNaturality

open FixedTangent FormalNormalMetric FormalParallelTransport FormalRadialParallel
open FormalActualVariationGram FormalActualJacobiRecovery FormalMetricNaturality
open FormalOrderedTensorSlots FormalOrderedCovariantTaylor FormalParallelCurvatureJacobi
open FormalOrderedCurvatureUniqueness
open scoped BigOperators Matrix

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

abbrev mapTime (φ : R →ₐ[ℂ] S) : PowerSeries (Series R) →+* PowerSeries (Series S) :=
  PowerSeries.map (mapSeries φ)

abbrev mapTimeMatrix (φ : R →ₐ[ℂ] S) : TimeMatrix R →+* TimeMatrix S :=
  (mapTime φ).mapMatrix

theorem mapTimeMatrix_apply (φ : R →ₐ[ℂ] S) (K : TimeMatrix R) (i j : Index) :
    mapTimeMatrix φ K i j = mapTime φ (K i j) := rfl

theorem mapSeries_complex (φ : R →ₐ[ℂ] S) (c : ℂ) :
    mapSeries φ (algebraMap ℂ (Series R) c) = algebraMap ℂ (Series S) c := by
  rw [MvPowerSeries.algebraMap_apply,mapSeries_C,MvPowerSeries.algebraMap_apply,φ.commutes]

theorem mapTime_C (φ : R →ₐ[ℂ] S) (f : Series R) :
    mapTime φ (PowerSeries.C f) = PowerSeries.C (mapSeries φ f) :=
  PowerSeries.map_C (mapSeries φ) f

theorem map_initialBasis (φ : R →ₐ[ℂ] S) (j i : Index) :
    φ (initialBasis (R := R) j i) = initialBasis (R := S) j i := by
  have he := congrArg (fun M : Matrix Index Index S => M i j)
    (map_one φ.toRingHom.mapMatrix)
  exact he

theorem map_tangentMatrix (φ : R →ₐ[ℂ] S) :
    mapMetric φ (tangentMatrix (R := R)) = tangentMatrix (R := S) := by
  funext i j
  change mapSeries φ (MvPowerSeries.C (metricOver R i j)) = MvPowerSeries.C (metricOver S i j)
  rw [mapSeries_C]
  exact congrArg MvPowerSeries.C (φ.commutes (metric i j))

theorem map_etaTime (φ : R →ₐ[ℂ] S) :
    mapTimeMatrix φ (etaTime (R := R)) = etaTime (R := S) := by
  funext i j
  change mapTime φ (PowerSeries.C (MvPowerSeries.C (metricOver R i j))) =
    PowerSeries.C (MvPowerSeries.C (metricOver S i j))
  rw [mapTime_C]
  exact congrArg PowerSeries.C (congrArg (fun M : Metric S => M i j) (map_tangentMatrix φ))

theorem map_velocity (φ : R →ₐ[ℂ] S) (i : Index) :
    mapTime φ (velocity (R := R) i) = velocity (R := S) i := by
  change mapTime φ (PowerSeries.C (MvPowerSeries.X i)) = PowerSeries.C (MvPowerSeries.X i)
  rw [mapTime_C,mapSeries_X]

/-- The SAME finite shifted readout, not an evaluation of an infinite time series. -/
theorem map_recurrenceReadout (φ : R →ₐ[ℂ] S) (K : TimeMatrix R) :
    mapMetric φ (recurrenceReadout K) = recurrenceReadout (mapTimeMatrix φ K) := by
  funext i j
  apply MvPowerSeries.ext
  intro d
  change φ (MvPowerSeries.coeff d (recurrenceReadout K i j)) =
    MvPowerSeries.coeff d (recurrenceReadout (mapTimeMatrix φ K) i j)
  rw [recurrenceReadout_coeff,recurrenceReadout_coeff]
  change φ (MvPowerSeries.coeff d (PowerSeries.coeff (d.degree + 1)
      (FormalJacobi.series (fun a b : Index => K a b)
        (fun k => MvPowerSeries.C (initialBasis (R := R) j k)) i))) =
    MvPowerSeries.coeff d (PowerSeries.coeff (d.degree + 1)
      (FormalJacobi.series (fun a b : Index => mapTime φ (K a b))
        (fun k => MvPowerSeries.C (initialBasis (R := S) j k)) i))
  rw [FormalJacobi.series_coeff,FormalJacobi.series_coeff]
  have he := FormalJacobi.map_coefficients (mapSeries φ) (fun a b => K a b)
    (fun k => MvPowerSeries.C (initialBasis (R := R) j k)) (d.degree + 1) i
  have hv : (fun k => mapSeries φ (MvPowerSeries.C (initialBasis (R := R) j k))) =
      (fun k => MvPowerSeries.C (initialBasis (R := S) j k)) := by
    funext k
    rw [mapSeries_C,map_initialBasis]
  rw [hv] at he
  have hc := congrArg (MvPowerSeries.coeff d) he
  change φ (MvPowerSeries.coeff d (FormalJacobi.coefficients (fun a b : Index => K a b)
      (fun k => MvPowerSeries.C (initialBasis (R := R) j k)) (d.degree + 1) i)) =
    MvPowerSeries.coeff d (FormalJacobi.coefficients (fun a b : Index => mapTime φ (K a b))
      (fun k => MvPowerSeries.C (initialBasis (R := S) j k)) (d.degree + 1) i) at hc
  exact hc

theorem map_recurrenceGram (φ : R →ₐ[ℂ] S) (K : TimeMatrix R) :
    mapMetric φ (recurrenceGram K) = recurrenceGram (mapTimeMatrix φ K) := by
  have ht : mapMetric φ (recurrenceReadout K).transpose =
      (recurrenceReadout (mapTimeMatrix φ K)).transpose := by
    funext i j
    exact congrArg (fun M : Metric S => M j i) (map_recurrenceReadout φ K)
  unfold recurrenceGram
  rw [map_mul,map_mul,ht,map_tangentMatrix,map_recurrenceReadout]

/-- Original ordered C and its ONE r! denominator commute with complex coefficient maps. -/
theorem map_prescribedSeries (φ : R →ₐ[ℂ] S)
    (C : (r : ℕ) → (Slots r → Index) → R) (w : Fin 4 → Index) :
    mapTime φ (prescribedSeries C w) = prescribedSeries (fun r v => φ (C r v)) w := by
  apply PowerSeries.ext
  intro r
  change mapSeries φ (PowerSeries.coeff r (prescribedSeries C w)) =
    PowerSeries.coeff r (prescribedSeries (fun q v => φ (C q v)) w)
  rw [prescribedSeries_coeff,prescribedSeries_coeff]
  simp only [inverseFactorial,map_mul,map_sum,map_prod,mapSeries_C,mapSeries_X,mapSeries_complex]

theorem map_prescribedLower (φ : R →ₐ[ℂ] S)
    (C : (r : ℕ) → (Slots r → Index) → R) :
    mapTimeMatrix φ (prescribedLower C) = prescribedLower (fun r v => φ (C r v)) := by
  funext i j
  change mapTime φ (prescribedLower C i j) = prescribedLower (fun r v => φ (C r v)) i j
  simp only [prescribedLower,map_sum,map_mul,map_prescribedSeries,map_velocity]

theorem map_prescribedOperator (φ : R →ₐ[ℂ] S)
    (C : (r : ℕ) → (Slots r → Index) → R) :
    mapTimeMatrix φ (prescribedOperator C) = prescribedOperator (fun r v => φ (C r v)) := by
  unfold prescribedOperator
  rw [map_mul,map_etaTime,map_prescribedLower]

end ProjectiveTwistorEinsteinGerms.FormalJacobiReadoutNaturality
