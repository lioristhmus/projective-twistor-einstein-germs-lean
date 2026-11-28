module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalCartanSlice
public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameOperations
public import ProjectiveTwistorEinsteinGerms.Curvature.CoordinateFields

/-!
# The actual marked holomorphic metric on the original horizontal four-slice

The metric is Theta.transpose * eta * Theta. Its explicit inverse uses the
actual restricted coframe inverse and etaInverse, with NO conjugation. All
matrices are the existing coordinate metric type. Bounds below use literal
finite entry arrays, never transpose invariance of a sup operator norm.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalCartanMetric

open FixedTangent PlaneWaves ActualGroupedAnalyticRecordSpace MetricFrameOperations CoordinateFields
open OriginalCartanTransport OriginalNativeCartanChart OriginalNativeCartanCoframe
open OriginalNativeCartanForms OriginalHorizontalCartanSlice
open scoped Topology BigOperators

def operatorMatrix (T : Point →L[ℂ] Point) : Matrix Index Index ℂ :=
  LinearMap.toMatrix' T.toLinearMap

theorem operatorMatrix_apply (T : Point →L[ℂ] Point) (a b : Index) :
    operatorMatrix T a b = T (Pi.single b (1 : ℂ)) a := rfl

theorem operatorMatrix_mul (T S : Point →L[ℂ] Point) :
    operatorMatrix (T * S) = operatorMatrix T * operatorMatrix S :=
  LinearMap.toMatrix'_comp T.toLinearMap S.toLinearMap

theorem operatorMatrix_one : operatorMatrix (1 : Point →L[ℂ] Point) = 1 :=
  LinearMap.toMatrix'_id

variable {A R M : ℝ} {X₀ : Record R}

def actualMetric (C : Chart A R M (fun i : Fin 10 => i) X₀) : MetricField := fun x =>
  (operatorMatrix (sliceTheta C x)).transpose * FixedTangent.metric * operatorMatrix (sliceTheta C x)

def actualInverse (C : Chart A R M (fun i : Fin 10 => i) X₀) : MetricField := fun x =>
  operatorMatrix (sliceInverse C x) * FixedTangent.metricInverse *
    (operatorMatrix (sliceInverse C x)).transpose

theorem actualMetric_entry (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (a b : Index) : actualMetric C x a b =
      pair FixedTangent.metric (sliceTheta C x (Pi.single a (1 : ℂ)))
        (sliceTheta C x (Pi.single b (1 : ℂ))) := by
  simp only [actualMetric, Matrix.mul_apply, Matrix.transpose_apply, operatorMatrix_apply,
    pair, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualInverse_entry (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (a b : Index) : actualInverse C x a b =
      pair FixedTangent.metricInverse
        (fun r => operatorMatrix (sliceInverse C x) a r)
        (fun s => operatorMatrix (sliceInverse C x) b s) := by
  simp only [actualInverse, Matrix.mul_apply, Matrix.transpose_apply, pair, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualMetric_symmetric (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (a b : Index) : actualMetric C x a b = actualMetric C x b a := by
  rw [actualMetric_entry, actualMetric_entry]
  exact pair_symm FixedTangent.metric FixedTangent.metric_symmetric _ _

theorem actualMetric_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    actualMetric C 0 = FixedTangent.metric := by
  simp [actualMetric, sliceTheta_mark, operatorMatrix_one]

theorem sliceInverse_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) : sliceInverse C 0 = 1 := by
  simp [sliceInverse, sliceTheta_mark]

theorem actualInverse_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    actualInverse C 0 = FixedTangent.metricInverse := by
  simp [actualInverse, sliceInverse_mark, operatorMatrix_one]

theorem operator_matrices_inverse (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) :
    operatorMatrix (sliceTheta C x) * operatorMatrix (sliceInverse C x) = 1 ∧
      operatorMatrix (sliceInverse C x) * operatorMatrix (sliceTheta C x) = 1 := by
  have hu := AnalyticMarkedOperatorInverse.isUnit_of_near_one (sliceTheta C x) h
  constructor
  · rw [← operatorMatrix_mul]
    change operatorMatrix (sliceTheta C x * Ring.inverse (sliceTheta C x)) = 1
    rw [Ring.mul_inverse_cancel _ hu, operatorMatrix_one]
  · rw [← operatorMatrix_mul]
    change operatorMatrix (Ring.inverse (sliceTheta C x) * sliceTheta C x) = 1
    rw [Ring.inverse_mul_cancel _ hu, operatorMatrix_one]

theorem actualMetric_mul_inverse (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) :
    actualMetric C x * actualInverse C x = 1 := by
  let T := operatorMatrix (sliceTheta C x)
  let S := operatorMatrix (sliceInverse C x)
  have hTS : T * S = 1 := (operator_matrices_inverse C x h).1
  have hST : S * T = 1 := (operator_matrices_inverse C x h).2
  have hη : FixedTangent.metric * FixedTangent.metricInverse = 1 := by
    rw [FixedTangent.metricInverse_eq_metric, FixedTangent.metric_mul_self]
  change (T.transpose * FixedTangent.metric * T) *
    (S * FixedTangent.metricInverse * S.transpose) = 1
  calc
    _ = T.transpose * FixedTangent.metric * (T * S) * FixedTangent.metricInverse * S.transpose := by
      noncomm_ring
    _ = T.transpose * (FixedTangent.metric * FixedTangent.metricInverse) * S.transpose := by
      rw [hTS]
      noncomm_ring
    _ = T.transpose * S.transpose := by rw [hη]; simp
    _ = 1 := by rw [← Matrix.transpose_mul, hST, Matrix.transpose_one]

theorem actualInverse_mul_metric (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) :
    actualInverse C x * actualMetric C x = 1 := by
  let T := operatorMatrix (sliceTheta C x)
  let S := operatorMatrix (sliceInverse C x)
  have hTS : T * S = 1 := (operator_matrices_inverse C x h).1
  have hST : S * T = 1 := (operator_matrices_inverse C x h).2
  have hη : FixedTangent.metricInverse * FixedTangent.metric = 1 := by
    rw [FixedTangent.metricInverse_eq_metric, FixedTangent.metric_mul_self]
  change (S * FixedTangent.metricInverse * S.transpose) *
    (T.transpose * FixedTangent.metric * T) = 1
  calc
    _ = S * FixedTangent.metricInverse * (S.transpose * T.transpose) * FixedTangent.metric * T := by
      noncomm_ring
    _ = S * (FixedTangent.metricInverse * FixedTangent.metric) * T := by
      rw [← Matrix.transpose_mul, hTS, Matrix.transpose_one]
      noncomm_ring
    _ = S * T := by rw [hη]; simp
    _ = 1 := hST

theorem actualMetric_det_ne_zero (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) :
    (actualMetric C x).det ≠ 0 :=
  (Matrix.isUnit_det_of_right_inverse (actualMetric_mul_inverse C x h)).ne_zero

theorem actualInverse_eq_ordinary (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) :
    actualInverse C x = (actualMetric C x)⁻¹ :=
  left_inv_eq_right_inv (actualInverse_mul_metric C x h)
    (Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_right_inverse (actualMetric_mul_inverse C x h)))

theorem analyticAt_operator_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E → Point →L[ℂ] Point} {x : E} (hT : AnalyticAt ℂ T x) (a b : Index) :
    AnalyticAt ℂ (fun y => operatorMatrix (T y) a b) x := by
  have hv := AnalyticAt.comp (f := T)
    ((ContinuousLinearMap.apply ℂ Point (Pi.single b (1 : ℂ))).analyticAt (T x)) hT
  exact AnalyticAt.comp (f := fun y => T y (Pi.single b (1 : ℂ)))
    ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt _) hv

theorem analyticAt_actualMetric_entry (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (a b : Index) :
    AnalyticAt ℂ (fun y => actualMetric C y a b) x := by
  have heq : (fun y => actualMetric C y a b) = fun y =>
      pair FixedTangent.metric (sliceTheta C y (Pi.single a (1 : ℂ)))
        (sliceTheta C y (Pi.single b (1 : ℂ))) := funext (fun y => actualMetric_entry C y a b)
  rw [heq]
  exact analyticAt_pair (fun _ _ => analyticAt_const)
    (fun i => analyticAt_operator_entry (analyticAt_sliceTheta C x hx) i a)
    (fun j => analyticAt_operator_entry (analyticAt_sliceTheta C x hx) j b)

theorem analyticAt_actualInverse_entry (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (a b : Index) :
    AnalyticAt ℂ (fun y => actualInverse C y a b) x := by
  have hi : AnalyticAt ℂ (sliceInverse C) x := by
    simpa only using! AnalyticMarkedOperatorInverse.analyticAt_inverse
      (analyticAt_sliceTheta C x hx) h
  have heq : (fun y => actualInverse C y a b) = fun y => pair FixedTangent.metricInverse
      (fun r => operatorMatrix (sliceInverse C y) a r)
      (fun s => operatorMatrix (sliceInverse C y) b s) := funext (fun y => actualInverse_entry C y a b)
  rw [heq]
  exact analyticAt_pair (fun _ _ => analyticAt_const)
    (fun r => analyticAt_operator_entry hi a r) (fun s => analyticAt_operator_entry hi b s)

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalCartanMetric
