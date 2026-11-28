module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualTensorCoordinateNaturality

/-!
# Actual arbitrary-coframe full-slot tensor transport

Only the generic finite-slot algebra and genuine line derivative APIs are used.
M is an arbitrary entrywise analytic coframe field, with its actual first-order
connection intertwiner supplied in the application. No coordinate Jacobian or
desired next-rank tensor is assumed by this calculus wrapper.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualCoframeTensorTransport

open FixedTangent PlaneWaves CoordinateFields FormalFiniteCovariantTensor
open ActualTensorCoordinateNaturality
open scoped BigOperators

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def transformField (M : Point → Index → Point) (T : Point → (σ → Index) → ℂ)
    (x : Point) (v : σ → Index) : ℂ := transform (M x) (T x) v

theorem transform_analytic (M : Point → Index → Point) (T : Point → (σ → Index) → ℂ)
    (x : Point) (hM : ∀ i p, AnalyticAt ℂ (fun y => M y i p) x)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) x) (v : σ → Index) :
    AnalyticAt ℂ (fun y => transformField M T y v) x := by
  unfold transformField transform
  apply Finset.analyticAt_fun_sum
  intro w _
  exact (Finset.analyticAt_fun_prod Finset.univ (fun s _ => hM (v s) (w s))).fun_mul (hT w)

theorem transform_derivative (M : Point → Index → Point) (T : Point → (σ → Index) → ℂ)
    (x : Point) (hM : ∀ i p, AnalyticAt ℂ (fun y => M y i p) x)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) x) (a : Index) (v : σ → Index) :
    coordPartial a (fun y => transformField M T y v) x =
      transform (M x) (fun w => coordPartial a (fun y => T y w) x) v +
        frameDerivative (M x) (fun i p => coordPartial a (fun y => M y i p) x) (T x) v := by
  have hd := hasDerivAt_transform (fun t => M (shift x a t)) (fun t => T (shift x a t))
    (fun i p => coordPartial a (fun y => M y i p) x)
    (fun w => coordPartial a (fun y => T y w) x)
    (fun i p => line_hasDerivAt (fun y => M y i p) x (hM i p) a)
    (fun w => line_hasDerivAt (fun y => T y w) x (hT w) a) v
  simpa only [transformField, coordPartial, shift_zero] using hd.deriv

theorem covariant_transform_derivative
    (M : Point → Index → Point) (T : Point → (σ → Index) → ℂ)
    (x : Point) (hM : ∀ i p, AnalyticAt ℂ (fun y => M y i p) x)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) x) (a : Index)
    (O G : Index → Point)
    (hfirst : ∀ i p, coordPartial a (fun y => M y i p) x =
      (∑ m : Index, G i m * M x m p) - ∑ m : Index, O m p * M x i m)
    (v : σ → Index) :
    coordPartial a (fun y => transformField M T y v) x -
        connectionAction G (transform (M x) (T x)) v =
      transform (M x)
        ((fun w => coordPartial a (fun y => T y w) x) - connectionAction O (T x)) v := by
  rw [transform_derivative M T x hM hT a v]
  exact covariant_transform (M x) (fun i p => coordPartial a (fun y => M y i p) x)
    O G (T x) (fun w => coordPartial a (fun y => T y w) x) hfirst v

end ProjectiveTwistorEinsteinGerms.ActualCoframeTensorTransport
