module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalMetricPairCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

/-!
# The constructed slice connection is the actual Levi-Civita connection

Gamma=ThetaInverse*(DTheta+omega*Theta) is an actual computed connection
correction on constant tangent vectors. A varying field additionally needs
its own derivative. No connection, compatibility or Jacobian witness is input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalLeviCivita

open FixedTangent PlaneWaves FiniteCurvature SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace CoordinateFields MetricFrameOperations
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanForms
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain
open OriginalHorizontalCartanPullback OriginalMetricPairCalculus
open scoped Topology BigOperators

variable {A R M : ℝ} {X₀ : Record R}

/-- The actual connection correction; the plus sign is the original convention. -/
def candidate (C : Chart A R M (fun i : Fin 10 => i) X₀) (x u v : Point) : Point :=
  sliceInverse C x ((fderiv ℂ (sliceTheta C) x u) v +
    (sliceOmegaMatrix C x u).mulVec (sliceTheta C x v))

theorem candidate_theta (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (u v : Point) :
    sliceTheta C x (candidate C x u v) = (fderiv ℂ (sliceTheta C) x u) v +
      (sliceOmegaMatrix C x u).mulVec (sliceTheta C x v) := by
  have hu := AnalyticMarkedOperatorInverse.isUnit_of_near_one (sliceTheta C x) h
  exact congrArg (fun T : Point →L[ℂ] Point => T ((fderiv ℂ (sliceTheta C) x u) v +
    (sliceOmegaMatrix C x u).mulVec (sliceTheta C x v))) (Ring.mul_inverse_cancel _ hu)

/-- Symmetry follows from actual torsion zero, not from a Jacobian assumption. -/
theorem candidate_symmetric (C : Chart A R M (fun i : Fin 10 => i) X₀) (hC : HasCoframe C)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (u v : Point) :
    candidate C x u v = candidate C x v u := by
  have ht := slice_torsion C hC x hx u v
  rw [dForm_eq (sliceTheta C) x u v (analyticAt_sliceTheta C x hx)] at ht
  have harg : (fderiv ℂ (sliceTheta C) x u) v +
      (sliceOmegaMatrix C x u).mulVec (sliceTheta C x v) =
      (fderiv ℂ (sliceTheta C) x v) u +
        (sliceOmegaMatrix C x v).mulVec (sliceTheta C x u) := by
    apply sub_eq_zero.mp
    calc
      _ = ((fderiv ℂ (sliceTheta C) x u) v - (fderiv ℂ (sliceTheta C) x v) u) +
          ((sliceOmegaMatrix C x u).mulVec (sliceTheta C x v) -
            (sliceOmegaMatrix C x v).mulVec (sliceTheta C x u)) := by abel
      _ = 0 := ht
  exact congrArg (sliceInverse C x) harg

theorem candidate_metric_compatible (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (u v w : Point) :
    pair (actualMetric C x) (candidate C x u v) w +
      pair (actualMetric C x) v (candidate C x u w) =
        fderiv ℂ (fun y => pair (actualMetric C y) v w) x u := by
  have hs := etaSkew_pair (sliceOmegaMatrix C x u) (sliceOmegaMatrix_etaSkew C x u)
    (sliceTheta C x v) (sliceTheta C x w)
  rw [metric_pair, metric_pair, candidate_theta C x h u v, candidate_theta C x h u w,
    pair_add_left, pair_add_right, metric_pair_derivative C x hx u v w]
  linear_combination hs

def coordinateConnection (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Point)
    (a b m : Index) : ℂ := candidate C x (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) m

theorem coordinate_metric_compatible (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (a b c : Index) :
    (∑ m : Index, actualMetric C x c m * coordinateConnection C x a b m) +
      (∑ m : Index, actualMetric C x b m * coordinateConnection C x a c m) =
        metricFirst (actualMetric C) x a b c := by
  have heq : (fun y => pair (actualMetric C y) (Pi.single b (1 : ℂ)) (Pi.single c (1 : ℂ))) =
      fun y => actualMetric C y b c := funext (fun y => pair_single_single _ b c)
  have hp := ActualSpinTaylor.coordPartial_eq_fderiv (fun y => actualMetric C y b c) x
    (analyticAt_actualMetric_entry C x hx b c).differentiableAt a
  calc
    _ = pair (actualMetric C x) (candidate C x (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)))
        (Pi.single c (1 : ℂ)) +
      pair (actualMetric C x) (Pi.single b (1 : ℂ))
        (candidate C x (Pi.single a (1 : ℂ)) (Pi.single c (1 : ℂ))) := by
      rw [pair_single_right, pair_single_left]
      apply congrArg₂ (fun z w : ℂ => z + w)
      · apply Finset.sum_congr rfl
        intro m _
        rw [actualMetric_symmetric C x c m]
        rfl
      · rfl
    _ = fderiv ℂ (fun y => pair (actualMetric C y) (Pi.single b (1 : ℂ)) (Pi.single c (1 : ℂ)))
        x (Pi.single a (1 : ℂ)) :=
      candidate_metric_compatible C x hx h (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) (Pi.single c (1 : ℂ))
    _ = metricFirst (actualMetric C) x a b c := by
      rw [heq]
      exact hp.symm

/-- Equality with the SAME ordinary coordinate Christoffel connection. All
torsion/compatibility/nondegeneracy inputs are derived from the actual objects. -/
theorem coordinateConnection_actual (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (a b m : Index) :
    coordinateConnection C x a b m =
      connection (actualMetric C) (fun y => (actualMetric C y)⁻¹) x a b m := by
  apply ActualNonlinearMetricPullback.actual_connection_unique (actualMetric C) x
    (actualMetric_det_ne_zero C x h) (coordinateConnection C x)
  · intro i j n
    exact congrFun (candidate_symmetric C hC x hx (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ))) n
  · intro i j k
    exact coordinate_metric_compatible C x hx h i j k

/-- The proved identity holds as a germ, so later curvature derivatives may
differentiate the actual connection without a pointwise-only substitution. -/
theorem connection_germ (C : Chart A R M (fun i : Fin 10 => i) X₀) (hC : HasCoframe C)
    (r : ℝ) (hrC : r ≤ C.radius) (hD : MetricDomain C r) (x : Point)
    (hx : x ∈ Metric.ball 0 r) (a b m : Index) :
    (fun y => coordinateConnection C y a b m) =ᶠ[nhds x]
      (fun y => connection (actualMetric C) (fun z => (actualMetric C z)⁻¹) y a b m) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  exact coordinateConnection_actual C hC y (Metric.ball_subset_ball hrC hy) (hD.2.2 y hy).1 a b m

def HasLeviCivita (C : Chart A R M (fun i : Fin 10 => i) X₀) (r : ℝ) : Prop :=
  ∀ x ∈ Metric.ball (0 : Point) r, ∀ a b m : Index, coordinateConnection C x a b m =
    connection (actualMetric C) (fun y => (actualMetric C y)⁻¹) x a b m

/-- Source-only actual slice metric and its actual Levi-Civita connection.
FULL curvature/Einstein/ordered record and uniformity remain later gates. -/
theorem exists_original_metric_LeviCivita (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ actualMetric C 0 = FixedTangent.metric ∧
      actualInverse C 0 = FixedTangent.metricInverse ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧ MetricDomain C r ∧ HasLeviCivita C r := by
  obtain ⟨C,hC,hcoframe,hg,hi,r,hr,hrC,hD⟩ := exists_original_marked_metric R M hR hM X₀ hX₀
  refine ⟨C,hC,hcoframe,hg,hi,r,hr,hrC,hD,?_⟩
  intro x hx a b m
  exact coordinateConnection_actual C hcoframe x (Metric.ball_subset_ball hrC hx) (hD.2.2 x hx).1 a b m

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalLeviCivita
