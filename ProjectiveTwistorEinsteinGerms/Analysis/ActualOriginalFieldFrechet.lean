module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOutputDerivativeBounds
public import ProjectiveTwistorEinsteinGerms.Analysis.BanachSeriesDerivative

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalFieldFrechet

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualAnalyticQSeries ActualRecordNonlinearMajorantSum
open ActualRecordOriginalField ActualQSeriesOriginalIdentification ActualQSeriesLipschitz
open ActualOriginalFieldUniformTail ActualOriginalFieldLocalNormal ActualOriginalFiniteFieldAnalytic
open ActualOutputDerivativeBounds BanachSeriesDerivative
open scoped BigOperators ENNReal Topology

def outputDerivative (s R : ℝ) (r : ℕ) (p : Record R × EuclideanSpace ℂ Index) :
    (Record R × EuclideanSpace ℂ Index) →L[ℂ] Record s :=
  fderiv ℂ (fun q : Record R × EuclideanSpace ℂ Index => QOutputPiece s R q.1 q.2 r) p

def QSeriesDerivative (s R : ℝ) (p : Record R × EuclideanSpace ℂ Index) :
    (Record R × EuclideanSpace ℂ Index) →L[ℂ] Record s := ∑' r, outputDerivative s R r p

theorem outputDerivative_summable (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : p ∈ strictDomain s R) :
    Summable (fun r => outputDerivative s R r p) := by
  obtain ⟨ε,hε,g,hg,_hg0,hball⟩ := local_output_derivative_majorant s R hs hR hsR p hp
  apply summable_local_derivatives (outputDerivative s R) p
  exact ⟨ε,hε,g,hg,fun q hq r => ((hball q hq).2 r).2⟩

/-- Actual joint complex Frechet derivative of the EXISTING infinite Q
field on the FULL original strict theta domain. -/
theorem QSeries_hasFDerivAt (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : p ∈ strictDomain s R) :
    HasFDerivAt (fun q : Record R × EuclideanSpace ℂ Index => QSeries s R q.1 q.2)
      (QSeriesDerivative s R p) p := by
  have hsum : Summable (fun r => QOutputPiece s R p.1 p.2 r) := by
    simpa only [QOutputPiece,encoded] using
      (lp.hasSum_single (p := 1) (by norm_num) (QSeries s R p.1 p.2)).summable
  obtain ⟨ε,hε,g,hg,_hg0,hball⟩ := local_output_derivative_majorant s R hs hR hsR p hp
  have h := hasFDerivAt_tsum_local
    (fun r (q : Record R × EuclideanSpace ℂ Index) => QOutputPiece s R q.1 q.2 r)
    (outputDerivative s R) p hsum ⟨ε,hε,g,hg,fun q hq r => (hball q hq).2 r⟩
  have he : (fun q : Record R × EuclideanSpace ℂ Index => ∑' r, QOutputPiece s R q.1 q.2 r) =
      (fun q : Record R × EuclideanSpace ℂ Index => QSeries s R q.1 q.2) :=
    funext (fun q => (QSeries_eq_tsum_output s R q.1 q.2).symm)
  rw [he] at h
  exact h

theorem QSeries_fderiv_eq (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : p ∈ strictDomain s R) :
    fderiv ℂ (fun q : Record R × EuclideanSpace ℂ Index => QSeries s R q.1 q.2) p =
      QSeriesDerivative s R p := (QSeries_hasFDerivAt s R hs hR hsR p hp).fderiv

/-- Holomorphy here means joint COMPLEX Frechet differentiability on the
open domain,not merely along one-dimensional complex curves. -/
theorem QSeries_differentiableOn (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R) :
    DifferentiableOn ℂ (fun q : Record R × EuclideanSpace ℂ Index => QSeries s R q.1 q.2)
      (strictDomain s R) := by
  intro p hp
  exact (QSeries_hasFDerivAt s R hs hR hsR p hp).differentiableAt.differentiableWithinAt

theorem QSeries_joint_parameter_bound (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (M A : ℝ) (htM : theta groupedB s M < 1) (p q : Record R × EuclideanSpace ℂ Index)
    (hp : p ∈ parameterBall R M A) (hq : q ∈ parameterBall R M A) :
    ‖QSeries s R p.1 p.2-QSeries s R q.1 q.2‖ ≤ jointLipschitzCost s R M A*‖p-q‖ := by
  have hM : 0 ≤ M := (norm_nonneg p.1).trans hp.1
  have hA : 0 ≤ A := (norm_nonneg p.2).trans hp.2
  have hD := original_derivativeBudget_nonneg s R M hs.le hsR hM htM
  have hN := nonlinearBudget_nonneg s R M hs.le hsR hM htM
  calc
    _ ≤ ActualRecordDerivativeMajorantSum.derivativeBudget groupedA groupedB s R M*A*‖p.1-q.1‖+
        nonlinearBudget groupedA groupedB s R M*‖p.2-q.2‖ :=
      QSeries_joint_Lipschitz s R hs.le hR hsR p.1 q.1 M A hp.1 hq.1 p.2 q.2 hp.2 htM
    _ ≤ ActualRecordDerivativeMajorantSum.derivativeBudget groupedA groupedB s R M*A*‖p-q‖+
        nonlinearBudget groupedA groupedB s R M*‖p-q‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (p-q)) (mul_nonneg hD hA))
        (mul_le_mul_of_nonneg_left (norm_snd_le (p-q)) hN)
    _ = _ := by unfold jointLipschitzCost; ring

/-- After construction of the derivative,the original local Lipschitz
budget is an ACTUAL operator-norm bound for that derivative. -/
theorem QSeriesDerivative_norm_bound (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (M A : ℝ) (htM : theta groupedB s M < 1) (p : Record R × EuclideanSpace ℂ Index)
    (hX : ‖p.1‖ < M) (ha : ‖p.2‖ < A) :
    ‖QSeriesDerivative s R p‖ ≤ jointLipschitzCost s R M A := by
  have hp : p ∈ parameterBall R M A := ⟨hX.le,ha.le⟩
  have hd : p ∈ strictDomain s R := (theta_mono_mass s ‖p.1‖ M hX.le).trans_lt htM
  apply (QSeries_hasFDerivAt s R hs hR hsR p hd).le_of_lip'
    (jointLipschitzCost_nonneg s R M A hs.le hsR ((norm_nonneg p.1).trans hX.le)
      ((norm_nonneg p.2).trans ha.le) htM)
  filter_upwards [parameterBall_mem_nhds R M A p hX ha] with q hq
  exact QSeries_joint_parameter_bound s R hs hR hsR M A htM q p hq hp

/-- The differentiable Banach field is exactly the original QPoint field,
with exact original weighted full-Hermitian norm,not a replacement field. -/
theorem originalField_Frechet_lift (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : p ∈ strictDomain s R) :
    toFamily s (QSeries s R p.1 p.2) = originalField R p.1 p.2 ∧
      familyNorm s (originalField R p.1 p.2) = ‖QSeries s R p.1 p.2‖ ∧
      HasFDerivAt (fun q : Record R × EuclideanSpace ℂ Index => QSeries s R q.1 q.2)
        (QSeriesDerivative s R p) p := by
  refine ⟨QSeries_originalField s R hs hR hsR p.1 p.2 hp,?_,
    QSeries_hasFDerivAt s R hs hR hsR p hp⟩
  rw [norm_eq_original s hs,QSeries_originalField s R hs hR hsR p.1 p.2 hp]

end ProjectiveTwistorEinsteinGerms.ActualOriginalFieldFrechet
end
