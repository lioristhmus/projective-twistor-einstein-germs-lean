module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMatrixGaugeCurvature
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalLeviCivita

/-!
# Actual Levi-Civita curvature of the original horizontal slice

The first-order matrix intertwiner is derived from the constructed connection.
Its neighborhood identity, rather than a desired-curvature witness, supplies
the second-order curvature identity. Theta is an analytic coframe, not a
coordinate Jacobian.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalCurvature

open FixedTangent PlaneWaves CoordinateFields MetricFrameOperations
open ActualGroupedAnalyticRecordSpace OriginalNativeCartanChart OriginalNativeCartanCoframe
open OriginalNativeCartanForms OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric
open OriginalHorizontalMetricDomain OriginalHorizontalCartanPullback OriginalMetricPairCalculus
open OriginalHorizontalLeviCivita OriginalFlowPolynomialEvaluation OriginalFiniteWords
open OriginalFiniteWordCancellation OriginalConstantBasisDataJacobiR1 OriginalEvaluatedCartanBracket
open ActualMatrixGaugeCurvature Filter
open scoped Topology BigOperators

variable {A R M : ℝ} {X₀ : Record R}

def thetaField (C : Chart A R M (fun i : Fin 10 => i) X₀) : Field :=
  fun x => operatorMatrix (sliceTheta C x)

def gammaField (C : Chart A R M (fun i : Fin 10 => i) X₀) (a : Index) : Field :=
  fun x => Matrix.of (fun p c =>
    connection (actualMetric C) (fun y => (actualMetric C y)⁻¹) x a c p)

def omegaField (C : Chart A R M (fun i : Fin 10 => i) X₀) (a : Index) : Field :=
  fun x => sliceOmegaMatrix C x (Pi.single a (1 : ℂ))

theorem operatorMatrix_add (T S : Point →L[ℂ] Point) :
    operatorMatrix (T + S) = operatorMatrix T + operatorMatrix S := by
  ext p c
  rfl

theorem operatorMatrix_matrixCLM (B : Matrix Index Index ℂ) :
    operatorMatrix (matrixCLM B) = B := LinearMap.toMatrix'_toLin' B

theorem theta_partial (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (a : Index) :
    matrixPartial a (thetaField C) x =
      operatorMatrix (fderiv ℂ (sliceTheta C) x (Pi.single a (1 : ℂ))) := by
  ext p c
  exact coordPartial_clm
    ((ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).comp
      (ContinuousLinearMap.apply ℂ Point (Pi.single c (1 : ℂ))))
    (sliceTheta C) x (analyticAt_sliceTheta C x hx) a

theorem omega_partial (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (a b : Index) :
    matrixPartial a (omegaField C b) x =
      Matrix.of ((fderiv ℂ (sliceOmega C) x (Pi.single a (1 : ℂ)))
        (Pi.single b (1 : ℂ))) := by
  ext p c
  exact coordPartial_clm
    ((ContinuousLinearMap.proj c : Point →L[ℂ] ℂ).comp
      ((ContinuousLinearMap.proj p : MatrixValues →L[ℂ] Point).comp
        (ContinuousLinearMap.apply ℂ MatrixValues (Pi.single b (1 : ℂ)))))
    (sliceOmega C) x (analyticAt_sliceOmega C x hx) a

def candidateOperator (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (a : Index) : Point →L[ℂ] Point :=
  sliceInverse C x * (fderiv ℂ (sliceTheta C) x (Pi.single a (1 : ℂ)) +
    matrixCLM (omegaField C a x) * sliceTheta C x)

theorem candidateOperator_apply (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (a : Index) (v : Point) :
    candidateOperator C x a v = candidate C x (Pi.single a (1 : ℂ)) v := rfl

theorem candidateOperator_matrix (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (a : Index) :
    operatorMatrix (candidateOperator C x a) = gammaField C a x := by
  ext p c
  exact coordinateConnection_actual C hC x hx h a c p

theorem first_order (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (a : Index) :
    matrixPartial a (thetaField C) x =
      thetaField C x * gammaField C a x - omegaField C a x * thetaField C x := by
  have he : sliceTheta C x * candidateOperator C x a =
      fderiv ℂ (sliceTheta C) x (Pi.single a (1 : ℂ)) +
        matrixCLM (omegaField C a x) * sliceTheta C x := by
    apply ContinuousLinearMap.ext
    intro v
    exact candidate_theta C x h (Pi.single a (1 : ℂ)) v
  have hm := congrArg operatorMatrix he
  rw [operatorMatrix_mul, candidateOperator_matrix C hC x hx h a,
    operatorMatrix_add, operatorMatrix_mul, operatorMatrix_matrixCLM,
    ← theta_partial C x hx a] at hm
  change matrixPartial a (thetaField C) x = _
  exact eq_sub_of_add_eq hm.symm

theorem first_order_germ (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (r : ℝ) (hrC : r ≤ C.radius) (hD : MetricDomain C r)
    (x : Point) (hx : x ∈ Metric.ball 0 r) (a : Index) :
    matrixPartial a (thetaField C) =ᶠ[nhds x]
      (fun y => thetaField C y * gammaField C a y - omegaField C a y * thetaField C y) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  exact first_order C hC y (Metric.ball_subset_ball hrC hy) (hD.2.2 y hy).1 a

theorem theta_analytic (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) : AnalyticEntries (thetaField C) x := by
  intro p c
  exact analyticAt_operator_entry (analyticAt_sliceTheta C x hx) p c

theorem omega_analytic (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (a : Index) :
    AnalyticEntries (omegaField C a) x := by
  intro p c
  have ha : AnalyticAt ℂ (fun y => sliceOmega C y (Pi.single a (1 : ℂ))) x := by
    simpa only [Function.comp_apply] using! AnalyticAt.comp (f := sliceOmega C)
      ((ContinuousLinearMap.apply ℂ MatrixValues (Pi.single a (1 : ℂ))).analyticAt
        (sliceOmega C x)) (analyticAt_sliceOmega C x hx)
  exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp ha) p)) c

theorem gamma_analytic (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (a : Index) :
    AnalyticEntries (gammaField C a) x := by
  intro p c
  exact ActualMetricCovariantSlotCommutator.analyticAt_connection (actualMetric C) x
    (fun i j => analyticAt_actualMetric_entry C x hx i j)
    (actualMetric_det_ne_zero C x h) a c p

def raisedMatrix (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (a b : Index) : Matrix Index Index ℂ :=
  Matrix.of (fun p c => raisedCurvature (actualMetric C)
    (fun y => (actualMetric C y)⁻¹) x a b c p)

theorem gamma_curvature (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (a b : Index) :
    ActualMatrixGaugeCurvature.curvature (gammaField C) x a b = raisedMatrix C x a b := by
  ext p c
  let K := connection (actualMetric C) (fun y => (actualMetric C y)⁻¹)
  change (coordPartial a (fun y => K y b c p) x -
      coordPartial b (fun y => K y a c p) x) +
    ((∑ n : Index, K x a n p * K x b c n) - ∑ n : Index, K x b n p * K x a c n) = _
  rw [← Finset.sum_sub_distrib]
  rfl

theorem omega_curvature (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (a b : Index) :
    ActualMatrixGaugeCurvature.curvature (omegaField C) x a b =
      tableCurvature (evaluatedCurvature (evaluation (outputRadius C.plan) (sliceRecord C x)))
        (sliceTheta C x (Pi.single a (1 : ℂ))) (sliceTheta C x (Pi.single b (1 : ℂ))) := by
  have he := slice_curvature C hC x hx (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ))
  rw [dForm_eq (sliceOmega C) x _ _ (analyticAt_sliceOmega C x hx)] at he
  rw [ActualMatrixGaugeCurvature.curvature, omega_partial C x hx a b,
    omega_partial C x hx b a]
  exact he

/-- Actual raised LC curvature, not an assumed curvature realization. -/
theorem actual_curvature_conjugate (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (r : ℝ) (hrC : r ≤ C.radius) (hD : MetricDomain C r)
    (x : Point) (hx : x ∈ Metric.ball 0 r) (a b : Index) :
    raisedMatrix C x a b = operatorMatrix (sliceInverse C x) *
      tableCurvature (evaluatedCurvature (evaluation (outputRadius C.plan) (sliceRecord C x)))
        (sliceTheta C x (Pi.single a (1 : ℂ))) (sliceTheta C x (Pi.single b (1 : ℂ))) *
      thetaField C x := by
  have hxC := Metric.ball_subset_ball hrC hx
  have hs := (hD.2.2 x hx).1
  have he := curvature_conjugate (thetaField C) (gammaField C) (omegaField C)
    (operatorMatrix (sliceInverse C x)) x (operator_matrices_inverse C x hs).2
    (theta_analytic C x hxC) (gamma_analytic C x hxC hs) (omega_analytic C x hxC)
    (first_order_germ C hC r hrC hD x hx) a b
  rw [gamma_curvature C x a b, omega_curvature C hC x hxC a b] at he
  exact he

theorem operatorMatrix_mulVec (T : Point →L[ℂ] Point) (v : Point) :
    (operatorMatrix T).mulVec v = T v := LinearMap.toMatrix'_mulVec T.toLinearMap v

theorem slice_inverse_cancel (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (v : Point) :
    sliceTheta C x (sliceInverse C x v) = v := by
  have hu := AnalyticMarkedOperatorInverse.isUnit_of_near_one (sliceTheta C x) h
  exact congrArg (fun T : Point →L[ℂ] Point => T v) (Ring.mul_inverse_cancel _ hu)

/-- Every one of the four curvature arguments is transported by the actual
coframe. The last/output index is lowered by the SAME actual metric. -/
theorem actual_curvature_all_slots (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (r : ℝ) (hrC : r ≤ C.radius) (hD : MetricDomain C r)
    (x : Point) (hx : x ∈ Metric.ball 0 r) (a b c d : Index) :
    CoordinateFields.curvature (actualMetric C) (fun y => (actualMetric C y)⁻¹) x a b c d =
      pair FixedTangent.metric (sliceTheta C x (Pi.single d (1 : ℂ)))
        ((tableCurvature (evaluatedCurvature
          (evaluation (outputRadius C.plan) (sliceRecord C x)))
          (sliceTheta C x (Pi.single a (1 : ℂ)))
          (sliceTheta C x (Pi.single b (1 : ℂ)))).mulVec
          (sliceTheta C x (Pi.single c (1 : ℂ)))) := by
  have he := congrArg (fun B : Matrix Index Index ℂ => B.mulVec (Pi.single c (1 : ℂ)))
    (actual_curvature_conjugate C hC r hrC hD x hx a b)
  simp only [← Matrix.mulVec_mulVec, thetaField, operatorMatrix_mulVec] at he
  calc
    _ = pair (actualMetric C x) (Pi.single d (1 : ℂ))
        ((raisedMatrix C x a b).mulVec (Pi.single c (1 : ℂ))) := by
      rw [pair_single_left, Matrix.mulVec_single_one]
      rfl
    _ = _ := by
      rw [metric_pair, he, slice_inverse_cancel C x (hD.2.2 x hx).1]

def HasOriginalCurvature (C : Chart A R M (fun i : Fin 10 => i) X₀) (r : ℝ) : Prop :=
  ∀ x ∈ Metric.ball (0 : Point) r, ∀ a b c d : Index,
    CoordinateFields.curvature (actualMetric C) (fun y => (actualMetric C y)⁻¹) x a b c d =
      pair FixedTangent.metric (sliceTheta C x (Pi.single d (1 : ℂ)))
        ((tableCurvature (evaluatedCurvature
          (evaluation (outputRadius C.plan) (sliceRecord C x)))
          (sliceTheta C x (Pi.single a (1 : ℂ)))
          (sliceTheta C x (Pi.single b (1 : ℂ)))).mulVec
          (sliceTheta C x (Pi.single c (1 : ℂ))))

/-- Source-only existence through actual FULL curvature. Einstein with the
same original Lambda, ordered free record, and family uniformity remain gates. -/
theorem exists_original_metric_curvature (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ actualMetric C 0 = FixedTangent.metric ∧
      actualInverse C 0 = FixedTangent.metricInverse ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧ MetricDomain C r ∧
        HasLeviCivita C r ∧ HasOriginalCurvature C r := by
  obtain ⟨C,hC,hcoframe,hg,hi,r,hr,hrC,hD,hLC⟩ :=
    exists_original_metric_LeviCivita R M hR hM X₀ hX₀
  refine ⟨C,hC,hcoframe,hg,hi,r,hr,hrC,hD,hLC,?_⟩
  intro x hx a b c d
  exact actual_curvature_all_slots C hcoframe r hrC hD x hx a b c d

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalCurvature
