module

public import ProjectiveTwistorEinsteinGerms.Formal.TensorTimeDerivative
public import ProjectiveTwistorEinsteinGerms.Formal.RadialParallel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalParallelTensor

open FixedTangent FormalNormalMetric FormalRadialization FormalParallelTransport
open FormalRadialParallel FormalFiniteCovariantTensor FormalTensorTimeDerivative
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Covariant-component matrix: output-row/input-column P is transposed here. -/
def componentFrame (g : Metric R) : Index → Index → PowerSeries (Series R) :=
  fun i j => transport g j i

/-- The covariant insertion kernel has lower input before upper output. -/
def timeConnection (g : Metric R) : Index → Index → PowerSeries (Series R) :=
  fun lower upper => connection g upper lower

theorem componentFrame_derivative (g : Metric R) (i j : Index) :
    PowerSeries.derivative (componentFrame g i j) =
      parallelFrameDerivative (timeConnection g) (componentFrame g) i j := by
  have hp := congrArg (fun M : TimeMatrix R => M j i) (transport_equation g)
  change PowerSeries.derivative (transport g j i) +
    (∑ m : Index, connection g j m * transport g m i) = 0 at hp
  change PowerSeries.derivative (transport g j i) =
    -(∑ m : Index, connection g j m * transport g m i)
  exact eq_neg_of_add_eq_zero_left hp

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The SAME actual Levi-Civita connection acts on EVERY existing slot. -/
def covariantDerivative (g : Metric R) (T : (σ → Index) → Series R)
    (a : Index) (v : σ → Index) : Series R :=
  MvPowerSeries.pderiv a (T v) -
    connectionAction (fun lower upper => christoffel g upper a lower) T v

/-- A fresh OUTERMOST derivative slot, retaining all older derivative/curvature slots. -/
def covariantStep (g : Metric R) (T : (σ → Index) → Series R)
    (w : (Unit ⊕ σ) → Index) : Series R :=
  covariantDerivative g T (w (Sum.inl ())) (fun s => w (Sum.inr s))

/-- Pullback by the actual constructed original parallel initial frame. -/
def pullback (g : Metric R) (T : (σ → Index) → Series R)
    (v : σ → Index) : PowerSeries (Series R) :=
  transform (componentFrame g) (fun w => radial (T w)) v

theorem timeConnection_action (g : Metric R) (T : (σ → Index) → Series R)
    (v : σ → Index) :
    connectionAction (timeConnection g) (fun w => radial (T w)) v =
      ∑ a : Index, velocity a *
        radial (connectionAction (fun lower upper => christoffel g upper a lower) T v) := by
  calc
    _ = ∑ s : σ, ∑ m : Index, ∑ a : Index,
        velocity a * (radial (christoffel g m a (v s)) *
          radial (T (Function.update v s m))) := by
      simp only [connectionAction,timeConnection,connection_apply,velocity,
        Finset.sum_mul,mul_assoc]
    _ = ∑ s : σ, ∑ a : Index, ∑ m : Index,
        velocity a * (radial (christoffel g m a (v s)) *
          radial (T (Function.update v s m))) := by
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_comm
    _ = ∑ a : Index, ∑ s : σ, ∑ m : Index,
        velocity a * (radial (christoffel g m a (v s)) *
          radial (T (Function.update v s m))) := Finset.sum_comm
    _ = _ := by
      simp only [connectionAction,map_sum,map_mul,Finset.mul_sum]

theorem radial_covariantDerivative (g : Metric R) (T : (σ → Index) → Series R)
    (v : σ → Index) :
    PowerSeries.derivative (radial (T v)) -
      connectionAction (timeConnection g) (fun w => radial (T w)) v =
        ∑ a : Index, velocity a * radial (covariantDerivative g T a v) := by
  rw [derivative_radial,timeConnection_action]
  simp only [covariantDerivative,map_sub,mul_sub,Finset.sum_sub_distrib,velocity]

/-- Old-slot differentiation, with the actual P equation supplied by construction. -/
theorem pullback_derivative_old_slots (g : Metric R) (T : (σ → Index) → Series R)
    (v : σ → Index) :
    PowerSeries.derivative (pullback g T v) =
      ∑ a : Index, velocity a * pullback g (covariantDerivative g T a) v := by
  unfold pullback
  rw [derivative_transform_parallel (timeConnection g) (componentFrame g)
    (fun w => radial (T w)) (componentFrame_derivative g) v]
  simp_rw [radial_covariantDerivative g T]
  unfold transform
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- The new derivative slot is transformed by the SAME actual P. -/
theorem pullback_step (g : Metric R) (T : (σ → Index) → Series R)
    (a : Index) (v : σ → Index) :
    pullback g (covariantStep g T) (Sum.elim (fun _ : Unit => a) v) =
      ∑ b : Index, transport g b a * pullback g (covariantDerivative g T b) v := by
  unfold pullback
  rw [transform_prepend]
  rfl

/-- Actual full-slot parallel differentiation. The actual geodesic condition
supplies P*C(X)=C(X), so the NEW derivative slot is also in the initial frame. -/
theorem pullback_derivative (g : Metric R) (hGeo : GeodesicNormal g)
    (T : (σ → Index) → Series R) (v : σ → Index) :
    PowerSeries.derivative (pullback g T v) =
      ∑ a : Index, velocity a *
        pullback g (covariantStep g T) (Sum.elim (fun _ : Unit => a) v) := by
  rw [pullback_derivative_old_slots]
  symm
  calc
    _ = ∑ a : Index, ∑ b : Index, (transport g b a * velocity a) *
        pullback g (covariantDerivative g T b) v := by
      simp_rw [pullback_step]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ b : Index, (∑ a : Index, transport g b a * velocity a) *
        pullback g (covariantDerivative g T b) v := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      have hv := congrFun (transport_fixes_velocity g hGeo) b
      change (∑ a : Index, transport g b a * velocity a) = velocity b at hv
      rw [hv]

theorem pullback_initial (g : Metric R) (T : (σ → Index) → Series R)
    (v : σ → Index) :
    PowerSeries.constantCoeff (pullback g T v) =
      MvPowerSeries.C (MvPowerSeries.constantCoeff (T v)) := by
  calc
    _ = transform (fun i j : Index => if i = j then (1 : Series R) else 0)
        (fun w => MvPowerSeries.C (MvPowerSeries.constantCoeff (T w))) v := by
      unfold pullback transform componentFrame
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [map_mul,map_prod,radial_constant]
      congr 1
      apply Finset.prod_congr rfl
      intro s _
      have hp := congrArg (fun M : Metric R => M (w s) (v s)) (transport_initial g)
      change PowerSeries.constantCoeff (transport g (w s) (v s)) =
        (1 : Metric R) (w s) (v s) at hp
      rw [hp]
      simp only [Matrix.one_apply,eq_comm]
    _ = _ := transform_identity _ _

end ProjectiveTwistorEinsteinGerms.FormalParallelTensor
