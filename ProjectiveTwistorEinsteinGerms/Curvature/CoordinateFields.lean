module

public import ProjectiveTwistorEinsteinGerms.Analysis.PlaneWaves

/-!
# Coordinate connection curvature of actual metric fields

All first and second arrays below are actual coordinate-line derivatives.
The inverse identity is required only locally at the point. The final bridge
is conditional on ordinary differentiability of these actual fields; it does
not assume an Einstein witness or manufacture an inverse field.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CoordinateFields

open FixedTangent PlaneWaves CoordinateCurvature
open scoped BigOperators Topology
open Filter

abbrev MetricField := Point → Matrix Index Index ℂ

def metricFirst (g : MetricField) (x : Point) : First :=
  fun i b c => coordPartial i (fun y => g y b c) x

def metricSecond (g : MetricField) (x : Point) : Second :=
  fun i j b c => coordPartial i (fun y => metricFirst g y j b c) x

abbrev LineDifferentiable (i : Index) (f : Point → ℂ) (x : Point) : Prop :=
  DifferentiableAt ℂ (fun t : ℂ => f (shift x i t)) 0

def connection (g inverse : MetricField) (x : Point) (b c m : Index) : ℂ :=
  ((inverse x).mulVec (fun n => lowerConnection (metricFirst g x) b c n)) m

def raisedCurvature (g inverse : MetricField) (x : Point) (a b c m : Index) : ℂ :=
  coordPartial a (fun y => connection g inverse y b c m) x -
    coordPartial b (fun y => connection g inverse y a c m) x +
      ∑ n, (connection g inverse x a n m * connection g inverse x b c n -
        connection g inverse x b n m * connection g inverse x a c n)

def curvature (g inverse : MetricField) (x : Point) (a b c d : Index) : ℂ :=
  ∑ m, g x d m * raisedCurvature g inverse x a b c m

theorem shift_zero (x : Point) (i : Index) : shift x i 0 = x := by
  funext j
  simp [shift]

theorem continuous_shift (x : Point) (i : Index) : Continuous (shift x i) := by
  apply continuous_pi
  intro j
  change Continuous (fun t : ℂ => x j + if j = i then t else 0)
  by_cases h : j = i
  · simp only [h, ite_true]
    exact continuous_const.add continuous_id
  · simp only [h]
    exact continuous_const.add continuous_const

theorem lower_connection (g inverse : MetricField) (x : Point)
    (hi : g x * inverse x = 1) (b c d : Index) :
    (∑ m, g x d m * connection g inverse x b c m) =
      lowerConnection (metricFirst g x) b c d := by
  change ((g x).mulVec ((inverse x).mulVec
    (fun n => lowerConnection (metricFirst g x) b c n))) d = _
  rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]

theorem hasDerivAt_lower (g : MetricField) (x : Point)
    (hfirst : ∀ i j b c, LineDifferentiable i (fun y => metricFirst g y j b c) x)
    (i b c d : Index) :
    HasDerivAt (fun t : ℂ => lowerConnection (metricFirst g (shift x i t)) b c d)
      (derivativeLowerConnection (metricSecond g x) i b c d) 0 := by
  have he := (((hfirst i b c d).hasDerivAt.fun_add (hfirst i c b d).hasDerivAt).fun_sub
    (hfirst i d b c).hasDerivAt).div_const 2
  simpa only [lowerConnection, derivativeLowerConnection, metricSecond, coordPartial] using he

theorem lineDifferentiable_connection (g inverse : MetricField) (x : Point)
    (hfirst : ∀ i j b c, LineDifferentiable i (fun y => metricFirst g y j b c) x)
    (hinverse : ∀ i m n, LineDifferentiable i (fun y => inverse y m n) x)
    (i b c m : Index) : LineDifferentiable i (fun y => connection g inverse y b c m) x := by
  unfold LineDifferentiable connection Matrix.mulVec dotProduct
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun n _ =>
    (hinverse i m n).hasDerivAt.fun_mul (hasDerivAt_lower g x hfirst i b c n))).differentiableAt

theorem lower_derivative (g inverse : MetricField) (x : Point)
    (hi : ∀ᶠ y in 𝓝 x, g y * inverse y = 1)
    (hg : ∀ i b c, LineDifferentiable i (fun y => g y b c) x)
    (hfirst : ∀ i j b c, LineDifferentiable i (fun y => metricFirst g y j b c) x)
    (hinverse : ∀ i m n, LineDifferentiable i (fun y => inverse y m n) x)
    (i b c d : Index) :
    (∑ m, g x d m * coordPartial i (fun y => connection g inverse y b c m) x) =
      derivativeLowerConnection (metricSecond g x) i b c d -
        ∑ m, metricFirst g x i d m * connection g inverse x b c m := by
  have ht : ContinuousAt (shift x i) 0 := (continuous_shift x i).continuousAt
  have ht' : Tendsto (shift x i) (𝓝 0) (𝓝 x) := by
    simpa only [shift_zero] using ht.tendsto
  have hl : (fun t : ℂ => ∑ m, g (shift x i t) d m *
      connection g inverse (shift x i t) b c m) =ᶠ[𝓝 0]
      (fun t => lowerConnection (metricFirst g (shift x i t)) b c d) :=
    (ht'.eventually hi).mono (fun t h => lower_connection g inverse (shift x i t) h b c d)
  have hp := HasDerivAt.fun_sum (u := Finset.univ) (fun m _ =>
    (hg i d m).hasDerivAt.fun_mul
      (lineDifferentiable_connection g inverse x hfirst hinverse i b c m).hasDerivAt)
  have hd := (hp.congr_of_eventuallyEq hl.symm).deriv
  have hlow := (hasDerivAt_lower g x hfirst i b c d).deriv
  have hsum := hd.symm.trans hlow
  simp only [shift_zero] at hsum
  change (∑ m, (metricFirst g x i d m * connection g inverse x b c m +
    g x d m * coordPartial i (fun y => connection g inverse y b c m) x)) =
      derivativeLowerConnection (metricSecond g x) i b c d at hsum
  rw [Finset.sum_add_distrib] at hsum
  linear_combination hsum

theorem lower_connection_product (g inverse : MetricField) (x : Point)
    (hi : g x * inverse x = 1) (a b c d : Index) :
    (∑ m, g x d m * ∑ n, connection g inverse x a n m * connection g inverse x b c n) =
      ∑ n, lowerConnection (metricFirst g x) a n d * connection g inverse x b c n := by
  calc
    _ = ∑ n, (∑ m, g x d m * connection g inverse x a n m) *
        connection g inverse x b c n := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = _ := by simp only [lower_connection g inverse x hi]

theorem connection_contraction (g inverse : MetricField) (x : Point)
    (u : Index → ℂ) (b c : Index) :
    (∑ m, u m * connection g inverse x b c m) =
      ∑ m, ∑ n, inverse x m n * u m * lowerConnection (metricFirst g x) b c n := by
  simp only [connection, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem jet_expression_as_connection_sums (g inverse : MetricField) (x : Point)
    (a b c d : Index) :
    fromLoweredConnection (inverse x) (metricFirst g x) (metricSecond g x) a b c d =
      derivativeLowerConnection (metricSecond g x) a b c d -
      derivativeLowerConnection (metricSecond g x) b a c d +
        ((∑ m, (lowerConnection (metricFirst g x) a m d - metricFirst g x a d m) *
          connection g inverse x b c m) -
         ∑ m, (lowerConnection (metricFirst g x) b m d - metricFirst g x b d m) *
          connection g inverse x a c m) := by
  rw [connection_contraction, connection_contraction]
  unfold fromLoweredConnection
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc]

/-- The genuine coordinate definition, with actual derivatives and last-slot
lowering, equals the previously verified connection-jet expression. -/
theorem curvature_eq_fromLoweredConnection (g inverse : MetricField) (x : Point)
    (hi : ∀ᶠ y in 𝓝 x, g y * inverse y = 1)
    (hg : ∀ i b c, LineDifferentiable i (fun y => g y b c) x)
    (hfirst : ∀ i j b c, LineDifferentiable i (fun y => metricFirst g y j b c) x)
    (hinverse : ∀ i m n, LineDifferentiable i (fun y => inverse y m n) x)
    (a b c d : Index) :
    curvature g inverse x a b c d =
      fromLoweredConnection (inverse x) (metricFirst g x) (metricSecond g x) a b c d := by
  have hix : g x * inverse x = 1 := hi.self_of_nhds
  unfold curvature raisedCurvature
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [lower_derivative g inverse x hi hg hfirst hinverse a b c d,
    lower_derivative g inverse x hi hg hfirst hinverse b a c d,
    lower_connection_product g inverse x hix a b c d,
    lower_connection_product g inverse x hix b a c d,
    jet_expression_as_connection_sums]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

end ProjectiveTwistorEinsteinGerms.CoordinateFields
