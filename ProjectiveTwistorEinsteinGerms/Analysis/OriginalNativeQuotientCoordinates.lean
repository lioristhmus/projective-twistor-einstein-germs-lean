module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeHorizontalMetricPullback

/-!
The quotient coordinates are the ORIGINAL horizontal decoder of the genuine
inverse of the actual six-map chart. Both inverse identities are differentiated.
The lemmas here do not replace the original-input existence endpoint.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeQuotientCoordinates

open FixedTangent PlaneWaves MetricFrameOperations ActualGroupedAnalyticRecordSpace
open OriginalCartanTransport OriginalNativeCartanChart OriginalNativeCartanForms
open OriginalNativeVerticalBasicness OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric
open OriginalNativeHorizontalMetricPullback
open scoped Topology

def quotientMap (e : OpenPartialHomeomorph Column Column) (y : Column) : Point :=
  thetaProjection (e.symm y)

theorem quotient_analyticAt (e : OpenPartialHomeomorph Column Column) (y : Column)
    (hI : AnalyticAt ℂ e.symm y) : AnalyticAt ℂ (quotientMap e) y :=
  (thetaProjection.analyticAt (e.symm y)).comp (f := e.symm) hI

theorem quotient_fderiv (e : OpenPartialHomeomorph Column Column) (y : Column)
    (hI : DifferentiableAt ℂ e.symm y) :
    fderiv ℂ (quotientMap e) y = thetaProjection.comp (fderiv ℂ e.symm y) :=
  (thetaProjection.hasFDerivAt.comp (f := e.symm) y hI.hasFDerivAt).fderiv

theorem quotient_on_chart (e : OpenPartialHomeomorph Column Column) (x : Column)
    (hx : x ∈ e.source) : quotientMap e (e x) = thetaProjection x := by
  unfold quotientMap
  rw [e.left_inv hx]

/-- The actual two-sided differential inverse, not a supplied inverse witness. -/
theorem inverse_differentials (e : OpenPartialHomeomorph Column Column) (y : Column)
    (hy : y ∈ e.target) (hE : DifferentiableAt ℂ e (e.symm y))
    (hI : DifferentiableAt ℂ e.symm y) :
    (fderiv ℂ e (e.symm y)).comp (fderiv ℂ e.symm y) = 1 ∧
      (fderiv ℂ e.symm y).comp (fderiv ℂ e (e.symm y)) = 1 := by
  have hRight : (fun z => e (e.symm z)) =ᶠ[nhds y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  have hR := hE.hasFDerivAt.comp (f := e.symm) y hI.hasFDerivAt
  have hId := (hasFDerivAt_id (𝕜 := ℂ) y).congr_of_eventuallyEq hRight
  have hx : e.symm y ∈ e.source := e.map_target hy
  have hLeft : (fun z => e.symm (e z)) =ᶠ[nhds (e.symm y)] id := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact e.left_inv hz
  have hI' : DifferentiableAt ℂ e.symm (e (e.symm y)) := by
    rw [e.right_inv hy]
    exact hI
  have hL := hI'.hasFDerivAt.comp (f := e) (e.symm y) hE.hasFDerivAt
  have hId' := (hasFDerivAt_id (𝕜 := ℂ) (e.symm y)).congr_of_eventuallyEq hLeft
  refine ⟨hR.unique hId, ?_⟩
  have h := hL.unique hId'
  rw [e.right_inv hy] at h
  exact h

theorem quotient_fderiv_surjective (e : OpenPartialHomeomorph Column Column) (y : Column)
    (hy : y ∈ e.target) (hE : DifferentiableAt ℂ e (e.symm y))
    (hI : DifferentiableAt ℂ e.symm y) : Function.Surjective (fderiv ℂ (quotientMap e) y) := by
  have hLeft := (inverse_differentials e y hy hE hI).2
  intro w
  refine ⟨fderiv ℂ e (e.symm y) (embedding w), ?_⟩
  rw [quotient_fderiv e y hI, ContinuousLinearMap.comp_apply]
  have he := congrArg (fun L : Column →L[ℂ] Column => L (embedding w)) hLeft
  change fderiv ℂ e.symm y (fderiv ℂ e (e.symm y) (embedding w)) = embedding w at he
  rw [he, thetaProjection_embedding]

variable {A R M : ℝ} {X₀ : Record R}

theorem metric_descent_at (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (e : OpenPartialHomeomorph Column Column) (y : Column) (hy : y ∈ e.target)
    (hE : DifferentiableAt ℂ e (e.symm y)) (hI : DifferentiableAt ℂ e.symm y)
    (hPull : ∀ a b : Column, nativeMetric C (e (e.symm y))
      (fderiv ℂ e (e.symm y) a) (fderiv ℂ e (e.symm y) b) =
        pair (actualMetric C (thetaProjection (e.symm y))) (thetaProjection a) (thetaProjection b))
    (u v : Column) : nativeMetric C y u v =
      pair (actualMetric C (quotientMap e y))
        (fderiv ℂ (quotientMap e) y u) (fderiv ℂ (quotientMap e) y v) := by
  have hRight := (inverse_differentials e y hy hE hI).1
  have hD (w : Column) : fderiv ℂ e (e.symm y) (fderiv ℂ e.symm y w) = w :=
    congrArg (fun L : Column →L[ℂ] Column => L w) hRight
  have h := hPull (fderiv ℂ e.symm y u) (fderiv ℂ e.symm y v)
  rw [e.right_inv hy, hD u, hD v] at h
  simpa only [quotientMap, quotient_fderiv e y hI, ContinuousLinearMap.comp_apply] using h

end ProjectiveTwistorEinsteinGerms.OriginalNativeQuotientCoordinates
