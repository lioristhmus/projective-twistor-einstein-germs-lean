module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalPrescribedCurvatureExistence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCompletedRicci

open FixedTangent Spinor HighestCurvature FiniteCurvature TensorCurvature
open FormalNormalMetric FormalParallelTransport FormalParallelCurvatureJacobi
open FormalOrderedCovariantTaylor FormalOriginalCompletedCurvature
open FormalFourSlotTransform (four)
open scoped BigOperators

theorem original_candidate_ricci (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (D : Fin r → Index) (b c : Index) :
    (∑ a : Index, ∑ d : Index, metricInverse a d * candidateJet U Λ r D a b c d) =
      if r = 0 then Λ * FixedTangent.metric b c else 0 := by
  have hc := (ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion U Λ r).1 r le_rfl
  have ht := (nativeRicci_iff (candidateFamily U Λ r) Λ).mp hc.ricci D b c
  simpa only [candidateFamily, components_tensor, OrderZeroCurvature.ricci] using ht

/-- Literal original record polynomial trace; no relation between the two chiral inputs. -/
theorem polynomialCandidate_ricci (r : ℕ) (D : Fin r → Index) (b c : Index) :
    (∑ a : Index, ∑ d : Index,
      MvPolynomial.C (metricInverse a d) * polynomialCandidate r D a b c d) =
      if r = 0 then cosmologicalVariable * MvPolynomial.C (FixedTangent.metric b c) else 0 := by
  apply OriginalRecordPolynomialIdentities.recordEvaluation_ext
  intro U Λ
  have hC (z : ℂ) : recordEvaluation U Λ (MvPolynomial.C z) = z := by
    simp only [recordEvaluation, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  have hΛ : recordEvaluation U Λ cosmologicalVariable = Λ := by
    simp only [cosmologicalVariable, recordEvaluation, MvPolynomial.aeval_X, recordAssignment]
  have hV (a d : Index) : recordEvaluation U Λ (polynomialCandidate r D a b c d) =
      candidateJet U Λ r D a b c d :=
    congrArg (fun J : HighestCurvature.Jet r => J D a b c d) (evaluate_polynomialCandidate U Λ r)
  have ht := original_candidate_ricci U Λ r D b c
  by_cases hr : r = 0 <;>
    simpa only [hr, ite_true, ite_false, map_sum, map_mul, map_zero, hC, hΛ, hV] using ht

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The original native Einstein trace in EVERY ordered rank, over every complex algebra. -/
theorem completedC_ricci (U : FreeLists R) (Λ : R) (r : ℕ)
    (D : Fin r → Index) (b c : Index) :
    (∑ a : Index, ∑ d : Index, metricInverseOver R a d *
      completedC U Λ r (Sum.elim D (four a b c d))) =
      if r = 0 then Λ * metricOver R b c else 0 := by
  have hC (z : ℂ) : originalEvaluation U Λ (MvPolynomial.C z) = algebraMap ℂ R z := by
    simp only [originalEvaluation, MvPolynomial.aeval_C]
  have hΛ : originalEvaluation U Λ cosmologicalVariable = Λ := by
    simp only [cosmologicalVariable, originalEvaluation, MvPolynomial.aeval_X, originalAssignment]
  have he := congrArg (originalEvaluation U Λ) (polynomialCandidate_ricci r D b c)
  change (∑ a : Index, ∑ d : Index, algebraMap ℂ R (metricInverse a d) *
    originalEvaluation U Λ (polynomialCandidate r D a b c d)) =
      if r = 0 then Λ * algebraMap ℂ R (FixedTangent.metric b c) else 0
  by_cases hr : r = 0 <;>
    simpa only [hr, ite_true, ite_false, map_sum, map_mul, map_zero, hC, hΛ] using he

private theorem weighted_sum {ι τ υ S : Type*}
    [Fintype ι] [Fintype τ] [Fintype υ] [CommRing S]
    (A : ι → τ → S) (k : S) (B : υ → S) (F : ι → τ → υ → S) :
    (∑ i : ι, ∑ j : τ, A i j * (k * ∑ v : υ, B v * F i j v)) =
      k * ∑ v : υ, B v * (∑ i : ι, ∑ j : τ, A i j * F i j v) := by
  simp only [Finset.mul_sum]
  have hswap : (∑ i : ι, ∑ j : τ, ∑ v : υ, A i j * (k * (B v * F i j v))) =
      ∑ v : υ, ∑ i : ι, ∑ j : τ, A i j * (k * (B v * F i j v)) := by
    calc
      _ = ∑ i : ι, ∑ v : υ, ∑ j : τ, A i j * (k * (B v * F i j v)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Only the constant time coefficient survives the prescribed FULL Ricci trace.
The original inverse-factorial normalization is retained. -/
theorem prescribedSeries_ricci (U : FreeLists R) (Λ : R) (b c : Index) :
    (∑ a : Index, ∑ d : Index, etaTime a d *
      prescribedSeries (completedC U Λ) (four a b c d)) =
      PowerSeries.C (MvPowerSeries.C (Λ * metricOver R b c)) := by
  have hη (a d : Index) : etaTime (R := R) a d =
      PowerSeries.C (MvPowerSeries.C (metricInverseOver R a d)) := by
    rw [metricInverseOver_eq_metricOver]
    rfl
  simp_rw [hη]
  apply PowerSeries.ext
  intro r
  simp only [map_sum, PowerSeries.coeff_C_mul, prescribedSeries_coeff]
  rw [weighted_sum]
  have htrace (D : Fin r → Index) :
      (∑ a : Index, ∑ d : Index, (MvPowerSeries.C (metricInverseOver R a d) : Series R) *
        MvPowerSeries.C (completedC U Λ r (Sum.elim D (four a b c d)))) =
      MvPowerSeries.C (if r = 0 then Λ * metricOver R b c else 0) := by
    calc
      _ = MvPowerSeries.C (∑ a : Index, ∑ d : Index, metricInverseOver R a d *
          completedC U Λ r (Sum.elim D (four a b c d))) := by
        simp only [map_sum, map_mul]
      _ = _ := congrArg MvPowerSeries.C (completedC_ricci U Λ r D b c)
  simp_rw [htrace]
  cases r with
  | zero =>
      rw [FormalFourSlotTransform.sum_fin_functions_zero]
      simp [inverseFactorial]
  | succ r => simp

theorem parallelCurvature_ricci (g : Metric R) (hGeo : GeodesicNormal g)
    (U : FreeLists R) (Λ : R) (hC : HasCompletedCurvature g U Λ) (b c : Index) :
    (∑ a : Index, ∑ d : Index, etaTime a d * parallelCurvature g a b c d) =
      PowerSeries.C (MvPowerSeries.C (Λ * metricOver R b c)) := by
  have hS (a d : Index) : parallelCurvature g a b c d =
      prescribedSeries (completedC U Λ) (four a b c d) :=
    curvature_eq_prescribedSeries g hGeo (completedC U Λ) hC (four a b c d)
  simp_rw [hS]
  exact prescribedSeries_ricci U Λ b c

end ProjectiveTwistorEinsteinGerms.OriginalCompletedRicci
