module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Real-analytic marked Lorentzian Einstein four-germs (Proposition 8.4, Block RB)

Independent real-analytic definitions on `ℝ⁴` without any reference to complexification
or antiholomorphic involutions. The Lorentzian signature at the marked origin is
`(+,-,-,-)`, represented by `minkowskiMatrix = diag(1, -1, -1, -1)`, matching the
manuscript's §2 signature and curvature conventions (`R(a,b) = [∇_a, ∇_b] - ∇_{[a,b]}`,
`Ric(b,c) = tr(a ↦ R(a,b)c)`, `Ric = Λ g`) and `PhysicalFrame.frame_gram`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped BigOperators Topology Matrix

/-- Real four-dimensional marked coordinate space `ℝ⁴`. -/
abbrev RealPoint := Fin 4 → ℝ

/-- A real metric field on `ℝ⁴`, valued in real `4 × 4` matrices. -/
abbrev RealMetricField := RealPoint → Matrix (Fin 4) (Fin 4) ℝ

/-- The fixed Lorentzian tangent form `diag(1, -1, -1, -1)` of signature `(+,-,-,-)`. -/
def minkowskiMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then (if i = 0 then 1 else -1) else 0

/-- Coordinate shift along the `i`-th real coordinate axis. -/
def realShift (u : RealPoint) (i : Fin 4) (t : ℝ) : RealPoint :=
  fun j => u j + if j = i then t else 0

/-- Real coordinate partial derivative `∂_i f(u)`. -/
def realPartial (i : Fin 4) (f : RealPoint → ℝ) (u : RealPoint) : ℝ :=
  deriv (fun t : ℝ => f (realShift u i t)) 0

/-- First coordinate derivatives `∂_i g_{bc}(u)` of a real metric field. -/
def realMetricFirst (gR : RealMetricField) (u : RealPoint) (i b c : Fin 4) : ℝ :=
  realPartial i (fun v => gR v b c) u

/-- Lowered Levi-Civita connection coefficients `Γ_{bc,d}` of a real metric field. -/
def realLowerConnection (gR : RealMetricField) (u : RealPoint) (b c d : Fin 4) : ℝ :=
  (realMetricFirst gR u b c d + realMetricFirst gR u c b d - realMetricFirst gR u d b c) / 2

/-- Ordinary matrix inverse of a real metric field. -/
def realInverse (gR : RealMetricField) (u : RealPoint) : Matrix (Fin 4) (Fin 4) ℝ :=
  @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gR u)

/-- Raised Levi-Civita connection coefficients `Γ^m_{bc}` of a real metric field. -/
def realConnection (gR : RealMetricField) (u : RealPoint) (b c m : Fin 4) : ℝ :=
  ((realInverse gR u).mulVec (fun n => realLowerConnection gR u b c n)) m

/-- Raised Riemann curvature `R^m_{abc}` in the manuscript's curvature convention. -/
def realRaisedCurvature (gR : RealMetricField) (u : RealPoint) (a b c m : Fin 4) : ℝ :=
  realPartial a (fun v => realConnection gR v b c m) u -
    realPartial b (fun v => realConnection gR v a c m) u +
      ∑ n : Fin 4, (realConnection gR u a n m * realConnection gR u b c n -
        realConnection gR u b n m * realConnection gR u a c n)

/-- Lowered Riemann curvature `R_{abcd} = g_{dm} R^m_{abc}` (last-slot lowering). -/
def realCurvature (gR : RealMetricField) (u : RealPoint) (a b c d : Fin 4) : ℝ :=
  ∑ m : Fin 4, gR u d m * realRaisedCurvature gR u a b c m

/-- Real Ricci tensor `Ric_{bc} = g^{ad} R_{abcd}` matching `WaveMetricGeometry.ricci`. -/
def realRicci (gR : RealMetricField) (u : RealPoint) (b c : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ d : Fin 4, realInverse gR u a d * realCurvature gR u a b c d

/-- `gR` is a marked real-analytic Lorentzian Einstein four-germ with cosmological
constant `Λ : ℝ` (including `Λ = 0`) and signature `(+,-,-,-)` at the marked origin. -/
def IsMarkedRealLorentzEinsteinGerm (Λ : ℝ) (gR : RealMetricField) : Prop :=
  (∀ i j, AnalyticAt ℝ (fun u => gR u i j) 0) ∧
  (∀ᶠ u in 𝓝 (0 : RealPoint), ∀ i j, gR u i j = gR u j i) ∧
  gR 0 = minkowskiMatrix ∧
  (∀ᶠ u in 𝓝 (0 : RealPoint), ∀ b c, realRicci gR u b c = Λ * gR u b c)

/-- Real Jacobian matrix of a coordinate map on `ℝ⁴`. -/
def realJacobian (F : RealPoint → RealPoint) (u : RealPoint) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F u).toLinearMap

/-- Pullback of a real metric field along a coordinate map on `ℝ⁴`. -/
def realPullback (F : RealPoint → RealPoint) (hR : RealMetricField) : RealMetricField :=
  fun u => (realJacobian F u)ᵀ * hR (F u) * realJacobian F u

/-- `F` is a real-analytic fixed-mark isometry from `gR` to `hR`. -/
def IsRealFixedMarkIsometryVia (F : RealPoint → RealPoint)
    (gR hR : RealMetricField) : Prop :=
  AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧
    HasFDerivAt F (ContinuousLinearMap.id ℝ RealPoint) 0 ∧
    realPullback F hR =ᶠ[𝓝 (0 : RealPoint)] gR

/-- Fixed-mark real-analytic isometry between real Lorentzian metric germs. -/
def RealFixedMarkIsometric (gR hR : RealMetricField) : Prop :=
  ∃ F : RealPoint → RealPoint, IsRealFixedMarkIsometryVia F gR hR

end ProjectiveTwistorEinsteinGerms.Cards
