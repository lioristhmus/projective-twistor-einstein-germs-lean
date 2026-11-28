module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedCoefficientAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFieldLocalNormal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalFiniteFieldAnalytic

open FixedTangent Spinor OriginalOrderedTensorInputs
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds NormalizedQGroupedPaperExpansion
open ActualGroupedAnalyticRecordSpace ActualAnalyticQSeries ActualRecordOriginalField
open ActualQSeriesOriginalIdentification ActualOriginalFieldUniformTail ActualOriginalFieldLocalNormal
open ActualRecordNonlinearMajorantSum ActualGroupedCoefficientAnalytic
open scoped BigOperators ENNReal Topology

theorem paperSupport_zero : paperSupport 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have h := paperSupport_orders 0 v hv
  omega

theorem originalField_zero (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) :
    originalField R X a 0 = 0 := by
  rw [← originalField_finite_expansion,paperSupport_zero,Finset.sum_empty]

/-- Every ORIGINAL output component is jointly analytic on the actual
Banach input and tangent space;all ordered words/native spins are retained. -/
theorem original_fiber_analyticAt (R : ℝ) (r : ℕ) (p : Record R × EuclideanSpace ℂ Index) :
    AnalyticAt ℂ (fun q : Record R × EuclideanSpace ℂ Index =>
      fiberEquiv r (originalField R q.1 q.2 r)) p := by
  classical
  cases r with
  | zero =>
      have he : (fun q : Record R × EuclideanSpace ℂ Index =>
          fiberEquiv 0 (originalField R q.1 q.2 0)) = fun _ => 0 := by
        funext q
        rw [originalField_zero,map_zero]
      rw [he]
      exact analyticAt_const
  | succ r =>
      have he : (fun q : Record R × EuclideanSpace ℂ Index =>
          fiberEquiv (r+1) (originalField R q.1 q.2 (r+1))) =
          (fun q => ∑ v ∈ paperSupport (r+1), fiberEquiv (r+1)
            (groupedCoefficient (fun i : Fin v.length => v.get i) (r+1) q.2
              (fun i => toFamily R q.1 (v.get i)))) := by
        funext q
        rw [← originalField_finite_expansion,map_sum]
      rw [he]
      apply Finset.analyticAt_fun_sum
      intro v hv
      have h := paperSupport_orders (r+1) v hv
      exact actual_coefficient_analyticAt (fun i : Fin v.length => v.get i) r h.1 h.2 R p

theorem original_output_analyticAt (s R : ℝ) (r : ℕ) (p : Record R × EuclideanSpace ℂ Index) :
    AnalyticAt ℂ (fun q : Record R × EuclideanSpace ℂ Index =>
      lp.single 1 r ((weight s r : ℂ) • fiberEquiv r (originalField R q.1 q.2 r))) p := by
  let L : Fiber r →L[ℂ] Record s :=
    (lp.singleContinuousLinearMap ℂ Fiber 1 r).comp
      ((weight s r : ℂ) • ContinuousLinearMap.id ℂ (Fiber r))
  have h := AnalyticAt.comp
    (f := fun q : Record R × EuclideanSpace ℂ Index => fiberEquiv r (originalField R q.1 q.2 r))
    (g := fun v : Fiber r => L v)
    (L.analyticAt (fiberEquiv r (originalField R p.1 p.2 r)))
    (original_fiber_analyticAt R r p)
  exact h

def strictDomain (s R : ℝ) : Set (Record R × EuclideanSpace ℂ Index) :=
  {p | theta groupedB s ‖p.1‖ < 1}

theorem strictDomain_isOpen (s R : ℝ) : IsOpen (strictDomain s R) := by
  exact isOpen_lt
    (show Continuous (fun p : Record R × EuclideanSpace ℂ Index => theta groupedB s ‖p.1‖) by
      unfold theta
      fun_prop) continuous_const

theorem QOutputPiece_analyticAt (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) (hp : p ∈ strictDomain s R) (r : ℕ) :
    AnalyticAt ℂ (fun q : Record R × EuclideanSpace ℂ Index => QOutputPiece s R q.1 q.2 r) p := by
  apply (original_output_analyticAt s R r p).congr
  filter_upwards [(strictDomain_isOpen s R).mem_nhds hp] with q hq
  exact (QOutputPiece_original s R hs.le hR hsR q.1 q.2 hq r).symm

/-- Actual finite original polynomial approximants are jointly analytic on
the full manuscript strict domain,with no additional representation data. -/
theorem QApprox_analyticAt (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (N : ℕ) (p : Record R × EuclideanSpace ℂ Index) (hp : p ∈ strictDomain s R) :
    AnalyticAt ℂ (fun q : Record R × EuclideanSpace ℂ Index => QApprox s R q.1 q.2 N) p := by
  classical
  change AnalyticAt ℂ (fun q : Record R × EuclideanSpace ℂ Index =>
    ∑ r ∈ Finset.range N, QOutputPiece s R q.1 q.2 r) p
  apply Finset.analyticAt_fun_sum
  intro r _hr
  exact QOutputPiece_analyticAt s R hs hR hsR p hp r

theorem QApprox_analyticOnNhd (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R) (N : ℕ) :
    AnalyticOnNhd ℂ (fun q : Record R × EuclideanSpace ℂ Index => QApprox s R q.1 q.2 N)
      (strictDomain s R) := fun p hp => QApprox_analyticAt s R hs hR hsR N p hp

/-- Local uniform convergence of the actual analytic finite approximants
gives actual joint continuity of the existing infinite original field. -/
theorem QSeries_continuousOn (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R) :
    ContinuousOn (fun q : Record R × EuclideanSpace ℂ Index => QSeries s R q.1 q.2)
      (strictDomain s R) := by
  exact (QApprox_tendstoLocallyUniformlyOn s R hs hR hsR).continuousOn
    (Filter.Frequently.of_forall (fun N => (QApprox_analyticOnNhd s R hs hR hsR N).continuousOn))

end ProjectiveTwistorEinsteinGerms.ActualOriginalFiniteFieldAnalytic
end
