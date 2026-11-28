module

public import ProjectiveTwistorEinsteinGerms.Formal.FiniteJacobiGram
public import ProjectiveTwistorEinsteinGerms.Formal.PrescribedMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalFiniteCurvatureComparison

open FixedTangent Spinor FormalNormalMetric FormalParallelTransport FormalRadialParallel
open FormalTimeRadialCurvature FormalParallelTensor FormalOrderedTensorSlots FormalOrderedCovariantJets
open FormalOrderedCovariantTaylor FormalFourSlotTransform FormalParallelCurvatureJacobi
open FormalOrderedCurvatureUniqueness FormalOriginalCompletedCurvature FormalActualJacobiRecovery
open FormalPrescribedMetric FormalFiniteJacobiGram
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The coefficient at order r needs ONLY the complete ordered origin jet at order r. -/
theorem pullback_coefficient_eq_prescribed (g : Metric R) (hGeo : GeodesicNormal g)
    (T : Tensor R 0) (C : (r : ℕ) → (Slots r → Index) → R) (r : ℕ)
    (hjet : ∀ v : Slots r → Index, MvPowerSeries.constantCoeff (jet g T r v) = C r v)
    (w : Fin 4 → Index) :
    PowerSeries.coeff r (pullback g T (initialAssignment w)) =
      PowerSeries.coeff r (prescribedSeries C w) := by
  rw [coeff_formula g hGeo,prescribedSeries_coeff]
  congr 1
  unfold jetContraction
  apply Finset.sum_congr rfl
  intro v _
  rw [hjet]

theorem lowerJacobi_coefficient_eq_prescribed (g : Metric R) (hGeo : GeodesicNormal g)
    (C : (r : ℕ) → (Slots r → Index) → R) (r : ℕ)
    (hjet : ∀ v : Slots r → Index,
      MvPowerSeries.constantCoeff (curvatureJet g r v) = C r v) (i j : Index) :
    PowerSeries.coeff r (lowerJacobi g i j) =
      PowerSeries.coeff r (prescribedLower C i j) := by
  simp only [lowerJacobi,prescribedLower,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  change PowerSeries.coeff r (parallelCurvature g j b c i *
      PowerSeries.C (MvPowerSeries.X b) * PowerSeries.C (MvPowerSeries.X c)) =
    PowerSeries.coeff r (prescribedSeries C (four j b c i) *
      PowerSeries.C (MvPowerSeries.X b) * PowerSeries.C (MvPowerSeries.X c))
  simp only [PowerSeries.coeff_mul_C]
  exact congrArg (fun z : Series R => z * MvPowerSeries.X b * MvPowerSeries.X c)
    (pullback_coefficient_eq_prescribed g hGeo (fullCurvature g) C r hjet (four j b c i))

theorem actualK_coefficient_eq_prescribed (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (C : (r : ℕ) → (Slots r → Index) → R) (r : ℕ)
    (hjet : ∀ v : Slots r → Index,
      MvPowerSeries.constantCoeff (curvatureJet g r v) = C r v) (i j : Index) :
    PowerSeries.coeff r (parallelJacobiOperator g i j) =
      PowerSeries.coeff r (prescribedOperator C i j) := by
  have h := congrArg (fun M : TimeMatrix R => PowerSeries.coeff r (M i j))
    (parallelJacobi_eq_raise g hg hGeo)
  apply h.trans
  change PowerSeries.coeff r (∑ q : Index, etaTime i q * lowerJacobi g q j) =
    PowerSeries.coeff r (∑ q : Index, etaTime i q * prescribedLower C q j)
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  change PowerSeries.coeff r (PowerSeries.C (MvPowerSeries.C (metricOver R i q)) *
      lowerJacobi g q j) =
    PowerSeries.coeff r (PowerSeries.C (MvPowerSeries.C (metricOver R i q)) *
      prescribedLower C q j)
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul]
  exact congrArg (fun z : Series R => MvPowerSeries.C (metricOver R i q) * z)
    (lowerJacobi_coefficient_eq_prescribed g hGeo C r hjet q j)

/-- A finite original completed-curvature prefix gives only the required actual K prefix. -/
theorem actualK_completed_prefix (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (U : FreeLists R) (Λ : R) (N : ℕ)
    (hC : ∀ r ≤ N, ∀ v : Slots r → Index,
      MvPowerSeries.constantCoeff (curvatureJet g r v) = completedC U Λ r v) :
    ∀ r ≤ N, ∀ i j, PowerSeries.coeff r (parallelJacobiOperator g i j) =
      PowerSeries.coeff r (completedOperator U Λ i j) := by
  intro r hr i j
  exact actualK_coefficient_eq_prescribed g hg hGeo (completedC U Λ) r (hC r hr) i j

/-- Finite-prefix witness comparison for the SAME candidate. No ALL hC,
candidate normality, candidate curvature realization or infinite witness is assumed. -/
theorem candidate_coefficient_eq_finite_realization (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (U : FreeLists R) (Λ : R) (N : ℕ)
    (hC : ∀ r ≤ N, ∀ v : Slots r → Index,
      MvPowerSeries.constantCoeff (curvatureJet g r v) = completedC U Λ r v)
    (d : Index →₀ ℕ) (hd : d.degree ≤ N) (i j : Index) :
    MvPowerSeries.coeff d (candidateMetric U Λ i j) = MvPowerSeries.coeff d (g i j) := by
  have hGram := recurrenceGram_prefix (parallelJacobiOperator g) (completedOperator U Λ) N
    (actualK_completed_prefix g hg hGeo U Λ N hC) d hd i j
  have hactual := congrArg (fun M : Metric R => MvPowerSeries.coeff d (M i j))
    (recurrenceGram_eq_metric g hg hGeo)
  exact hGram.symm.trans hactual

end ProjectiveTwistorEinsteinGerms.FormalFiniteCurvatureComparison
