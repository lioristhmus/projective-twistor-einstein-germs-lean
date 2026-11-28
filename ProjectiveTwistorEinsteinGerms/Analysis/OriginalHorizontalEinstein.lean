module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalFrameEinstein
public import ProjectiveTwistorEinsteinGerms.Formal.ParallelRicci

/-!
# The SAME actual horizontal metric is Einstein with the original Lambda

The accepted FULL curvature is contracted in its original first/fourth slots
using the actual ordinary inverse metric. No Einstein or Ricci witness is an
input. Ordered record and normal/uniform/final gates are not asserted here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalEinstein

open FixedTangent PlaneWaves FiniteCurvature CoordinateFields MetricFrameOperations
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField OriginalNativeCartanChart OriginalNativeCartanCoframe
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain
open OriginalHorizontalLeviCivita OriginalHorizontalCurvature OriginalHorizontalLambda
open OriginalHorizontalFrameEinstein OriginalFlowPolynomialEvaluation OriginalFiniteWords
open OriginalFiniteWordCancellation OriginalConstantBasisDataJacobiR1 OriginalEvaluatedCartanBracket
open scoped BigOperators

variable {A R M : ℝ} {X₀ : Record R}

private theorem sum_reorder {ι S : Type*} [Fintype ι] [AddCommMonoid S]
    (f : ι → ι → ι → ι → ι → S) :
    (∑ l, ∑ p, ∑ k, ∑ i, ∑ j, f l p k i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, f l p k i j := by
  calc
    _ = ∑ lp : ι × ι, ∑ kij : ι × ι × ι,
        f lp.1 lp.2 kij.1 kij.2.1 kij.2.2 := by simp only [Fintype.sum_prod_type]
    _ = ∑ kij : ι × ι × ι, ∑ lp : ι × ι,
        f lp.1 lp.2 kij.1 kij.2.1 kij.2.2 := Finset.sum_comm
    _ = ∑ k, ∑ ij : ι × ι, ∑ l, ∑ p, f l p k ij.1 ij.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ ij : ι × ι, ∑ k, ∑ l, ∑ p, f l p k ij.1 ij.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem pair_table_expansion (T : Index → Index → Matrix Index Index ℂ) (u v w z : Point) :
    pair metric z ((tableCurvature T u v).mulVec w) =
      ∑ i, ∑ j, ∑ k, ∑ l, (u i * v j * w k * z l) * (∑ p, metric l p * T i j p k) := by
  simp only [pair, Matrix.mulVec, dotProduct, tableCurvature, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_reorder]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem actual_curvature_expansion (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (r : ℝ) (hrC : r ≤ C.radius) (hD : MetricDomain C r)
    (x : Point) (hx : x ∈ Metric.ball 0 r) (a b c d : Index) :
    CoordinateFields.curvature (actualMetric C) (fun y => (actualMetric C y)⁻¹) x a b c d =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (thetaField C x i a * thetaField C x j b * thetaField C x k c * thetaField C x l d) *
          frameTensor (outputRadius C.plan) (sliceRecord C x) i j k l := by
  rw [actual_curvature_all_slots C hC r hrC hD x hx a b c d, pair_table_expansion]
  rfl

theorem inverse_metric_transport (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) :
    thetaField C x * (actualMetric C x)⁻¹ * (thetaField C x).transpose = metricInverse := by
  let T := thetaField C x
  let S := operatorMatrix (sliceInverse C x)
  have hTS : T * S = 1 := (operator_matrices_inverse C x h).1
  rw [← actualInverse_eq_ordinary C x h]
  change T * (S * metricInverse * S.transpose) * T.transpose = metricInverse
  calc
    _ = (T * S) * metricInverse * (T * S).transpose := by
      rw [Matrix.transpose_mul]
      noncomm_ring
    _ = _ := by rw [hTS]; simp

theorem actual_Ricci_Einstein (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (r : ℝ) (hrC : r ≤ C.radius) (hD : MetricDomain C r)
    (x : Point) (hx : x ∈ Metric.ball 0 r) (b c : Index) :
    WaveMetricGeometry.ricci (actualMetric C) (fun y => (actualMetric C y)⁻¹) x b c =
      evaluation R X₀ cosmologicalVariable * actualMetric C x b c := by
  have hxC := Metric.ball_subset_ball hrC hx
  have hLambda : scalarField (toFamily (outputRadius C.plan) (sliceRecord C x)) =
      evaluation R X₀ cosmologicalVariable :=
    (evaluation_Lambda (outputRadius C.plan) (sliceRecord C x)).symm.trans
      (sliceLambda_constant C x hxC)
  have htrace (j k : Index) :
      (∑ i, ∑ l, metricInverse i l *
        frameTensor (outputRadius C.plan) (sliceRecord C x) i j k l) =
      evaluation R X₀ cosmologicalVariable * metric j k := by
    have ht := frameTensor_ricci (outputRadius C.plan) (sliceRecord C x) j k
    rw [hLambda] at ht
    exact ht
  unfold WaveMetricGeometry.ricci
  simp_rw [actual_curvature_expansion C hC r hrC hD x hx]
  rw [FormalParallelRicci.contract_first_last (thetaField C x) (actualMetric C x)⁻¹
    metricInverse (inverse_metric_transport C x (hD.2.2 x hx).1)
    (frameTensor (outputRadius C.plan) (sliceRecord C x)) b c]
  simp_rw [htrace]
  rw [actualMetric_entry]
  simp only [pair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  change (thetaField C x j b * thetaField C x k c) *
    (evaluation R X₀ cosmologicalVariable * metric j k) =
      evaluation R X₀ cosmologicalVariable *
        (metric j k * thetaField C x j b * thetaField C x k c)
  ring

def HasEinstein (C : Chart A R M (fun i : Fin 10 => i) X₀) (r : ℝ) : Prop :=
  ∀ x ∈ Metric.ball (0 : Point) r, ∀ b c : Index,
    WaveMetricGeometry.ricci (actualMetric C) (fun y => (actualMetric C y)⁻¹) x b c =
      evaluation R X₀ cosmologicalVariable * actualMetric C x b c

/-- Source-only actual Einstein realization, retaining FULL curvature and the
SAME original constant. Entire ordered record and uniformity are later gates. -/
theorem exists_original_metric_Einstein (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ actualMetric C 0 = metric ∧
      actualInverse C 0 = metricInverse ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧ MetricDomain C r ∧
        HasLeviCivita C r ∧ HasOriginalCurvature C r ∧ HasEinstein C r := by
  obtain ⟨C,hC,hcoframe,hg,hi,r,hr,hrC,hD,hLC,hRfull⟩ :=
    exists_original_metric_curvature R M hR hM X₀ hX₀
  refine ⟨C,hC,hcoframe,hg,hi,r,hr,hrC,hD,hLC,hRfull,?_⟩
  intro x hx b c
  exact actual_Ricci_Einstein C hcoframe r hrC hD x hx b c

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalEinstein
