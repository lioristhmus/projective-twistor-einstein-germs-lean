module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualLCTransformation

/-!
The coordinate acceleration law follows from an actual pullback metric germ.
It is a prerequisite for marked-isometry rigidity, not that rigidity theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualIsometryGeodesicLaw

open FixedTangent PlaneWaves CoordinateFields ActualNonlinearMetricPullback
open ActualCoordinateCalculus ActualMetricCovariantSlotCommutator Filter
open scoped BigOperators Topology

theorem connection_eq_of_metric_germ (g h : MetricField) (x : Point)
    (he : g =ᶠ[𝓝 x] h) (a b p : Index) :
    connection g (ordinaryMetricInverse g) x a b p =
      connection h (ordinaryMetricInverse h) x a b p := by
  have hf : metricFirst g x = metricFirst h x := by
    funext i j k
    exact coordPartial_congr (he.mono (fun y hy => congrFun (congrFun hy j) k)) i
  simp only [connection, ordinaryMetricInverse, hf, he.self_of_nhds]

theorem isometry_coordinate_law (F : Point → Point) (g h : MetricField) (x : Point)
    (hF : AnalyticAt ℂ F x)
    (hh : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (F x))
    (hs : ∀ᶠ y in 𝓝 (F x), ∀ p q, h y p q = h y q p)
    (hd : (g x).det ≠ 0) (he : g =ᶠ[𝓝 x] pullback F h) (a p b : Index) :
    (∑ m : Index, jacobian F x p m *
      connection g (ordinaryMetricInverse g) x a b m) =
      coordPartial a (fun y => jacobian F y p b) x +
        ∑ r : Index, ∑ q : Index,
          connection h (ordinaryMetricInverse h) (F x) q r p *
            jacobian F x q a * jacobian F x r b := by
  have hd' : (pullback F h x).det ≠ 0 := by rw [← he.self_of_nhds]; exact hd
  calc
    _ = ∑ m : Index, jacobian F x p m *
        connection (pullback F h) (ordinaryMetricInverse (pullback F h)) x a b m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [connection_eq_of_metric_germ g (pullback F h) x he]
    _ = _ := by
      unfold ordinaryMetricInverse
      exact ActualLCTransformation.LC_coordinate_formula F h x hF hh hs hd' a p b

/-- The actual Christoffel quadratic form, with the ordinary metric inverse. -/
def connectionAcceleration (g : MetricField) (x v : Point) : Point := fun p =>
  ∑ a : Index, ∑ b : Index,
    connection g (ordinaryMetricInverse g) x a b p * v a * v b

/-- The contraction of the actual derivatives of the Frechet Jacobian. -/
def coordinateHessian (F : Point → Point) (x v : Point) : Point := fun p =>
  ∑ a : Index, ∑ b : Index,
    coordPartial a (fun y => jacobian F y p b) x * v a * v b

theorem contraction_source (J : Matrix Index Index ℂ)
    (A : Index → Index → Index → ℂ) (v : Point) (p : Index) :
    (∑ a : Index, ∑ b : Index, (∑ m : Index, J p m * A a b m) * v a * v b) =
      ∑ m : Index, J p m * (∑ a : Index, ∑ b : Index, A a b m * v a * v b) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem contraction_target (J : Matrix Index Index ℂ)
    (A : Index → Index → ℂ) (v : Point) :
    (∑ a : Index, ∑ b : Index,
      (∑ r : Index, ∑ q : Index, A q r * J q a * J r b) * v a * v b) =
      ∑ r : Index, ∑ q : Index, A q r * (J.mulVec v) q * (J.mulVec v) r := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext r
    arg 2
    ext q
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
    arg 2
    ext r
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- An actual metric isometry satisfies the contracted LC transformation law.
No geodesic-preservation hypothesis is supplied. -/
theorem isometry_acceleration_law (F : Point → Point) (g h : MetricField) (x v : Point)
    (hF : AnalyticAt ℂ F x)
    (hh : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (F x))
    (hs : ∀ᶠ y in 𝓝 (F x), ∀ p q, h y p q = h y q p)
    (hd : (g x).det ≠ 0) (he : g =ᶠ[𝓝 x] pullback F h) :
    (jacobian F x).mulVec (connectionAcceleration g x v) =
      coordinateHessian F x v +
        connectionAcceleration h (F x) ((jacobian F x).mulVec v) := by
  funext p
  have hc := congrArg (fun A : Index → Index → ℂ =>
      ∑ a : Index, ∑ b : Index, A a b * v a * v b)
    (funext (fun a => funext (fun b =>
      isometry_coordinate_law F g h x hF hh hs hd he a p b)))
  simp only [add_mul, Finset.sum_add_distrib] at hc
  rw [contraction_source, contraction_target] at hc
  change (∑ m : Index, jacobian F x p m * connectionAcceleration g x v m) = _
  conv at hc =>
    rhs
    arg 2
    rw [Finset.sum_comm]
  exact hc

end ProjectiveTwistorEinsteinGerms.ActualIsometryGeodesicLaw
