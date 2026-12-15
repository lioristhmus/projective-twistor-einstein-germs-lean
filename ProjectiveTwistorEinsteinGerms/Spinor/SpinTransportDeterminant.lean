module

public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Determinant preservation of an existing two-spinor parallel transport

This is a conditional bridge for an existing entrywise differentiable
transport on an actual open connected complex time domain. It constructs
neither the transport nor its joint analytic parameter dependence. The
equation is the upper-spinor parallel equation U' = -A U; no inverse of U
is assumed in the determinant derivative.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SpinTransportDeterminant

open FixedTangent SpinConnectionAlgebra
open scoped BigOperators

theorem hasDerivAt_det_of_parallel (U : ℂ → SpinMatrix) (A : SpinMatrix) (z : ℂ)
    (hU : ∀ a b, HasDerivAt (fun t => U t a b) (-((A * U z) a b)) z) :
    HasDerivAt (fun t => (U t).det) (-(∑ a, A a a) * (U z).det) z := by
  have hd := ((hU 0 0).fun_mul (hU 1 1)).fun_sub ((hU 0 1).fun_mul (hU 1 0))
  have he :
      (-((A * U z) 0 0) * U z 1 1 + U z 0 0 * -((A * U z) 1 1)) -
        (-((A * U z) 0 1) * U z 1 0 + U z 0 1 * -((A * U z) 1 0)) =
        -(∑ a, A a a) * (U z).det := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  simpa only [Matrix.det_fin_two] using hd.congr_deriv he

theorem hasDerivAt_det_zero_of_parallel (U : ℂ → SpinMatrix) (A : SpinMatrix) (z : ℂ)
    (hA : TraceFree A)
    (hU : ∀ a b, HasDerivAt (fun t => U t a b) (-((A * U z) a b)) z) :
    HasDerivAt (fun t => (U t).det) 0 z := by
  have ht : (∑ a, A a a) = 0 := hA
  simpa only [ht, neg_zero, zero_mul] using hasDerivAt_det_of_parallel U A z hU

theorem det_eq_initial_of_parallel (U A : ℂ → SpinMatrix) (D : Set ℂ)
    (hD : IsOpen D) (hconn : IsPreconnected D)
    (hA : ∀ z ∈ D, TraceFree (A z))
    (hU : ∀ z ∈ D, ∀ a b,
      HasDerivAt (fun t => U t a b) (-((A z * U z) a b)) z)
    (z₀ z : ℂ) (hz₀ : z₀ ∈ D) (hz : z ∈ D) : (U z).det = (U z₀).det := by
  have hd (w : ℂ) (hw : w ∈ D) : HasDerivAt (fun t => (U t).det) 0 w :=
    hasDerivAt_det_zero_of_parallel U (A w) w (hA w hw) (hU w hw)
  exact hD.is_const_of_deriv_eq_zero hconn
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz hz₀

theorem det_eq_one_of_parallel (U A : ℂ → SpinMatrix) (D : Set ℂ)
    (hD : IsOpen D) (hconn : IsPreconnected D)
    (hA : ∀ z ∈ D, TraceFree (A z))
    (hU : ∀ z ∈ D, ∀ a b,
      HasDerivAt (fun t => U t a b) (-((A z * U z) a b)) z)
    (z₀ : ℂ) (hz₀ : z₀ ∈ D) (hinit : U z₀ = 1)
    (z : ℂ) (hz : z ∈ D) : (U z).det = 1 := by
  rw [det_eq_initial_of_parallel U A D hD hconn hA hU z₀ z hz₀ hz, hinit,
    Matrix.det_one]

theorem det_eq_one_of_initial_det_one (U A : ℂ → SpinMatrix) (D : Set ℂ)
    (hD : IsOpen D) (hconn : IsPreconnected D)
    (hA : ∀ z ∈ D, TraceFree (A z))
    (hU : ∀ z ∈ D, ∀ a b,
      HasDerivAt (fun t => U t a b) (-((A z * U z) a b)) z)
    (z₀ : ℂ) (hz₀ : z₀ ∈ D) (hinit : (U z₀).det = 1)
    (z : ℂ) (hz : z ∈ D) : (U z).det = 1 :=
  (det_eq_initial_of_parallel U A D hD hconn hA hU z₀ z hz₀ hz).trans hinit

end ProjectiveTwistorEinsteinGerms.SpinTransportDeterminant
