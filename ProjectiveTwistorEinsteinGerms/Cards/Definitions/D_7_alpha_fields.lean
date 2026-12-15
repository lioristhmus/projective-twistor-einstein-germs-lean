module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMatrixGaugeCurvature

/-!
# Projective alpha vector fields, spin connection, and physical 1-form (Lemma 7.2, Appendix E.2/E.6)

For a metric field `g` with an orthonormal frame `E : Point → Matrix Index Index ℂ`
(`(E x)ᵀ g(x) E(x) = η`), this file defines:
* coordinate splittings `alphaU`/`alphaV` (`u^A = x^{A 0'}`, `v^A = x^{A 1'}`),
  free/transverse projections `alphaFree`/`alphaTrans`, and chart sections `alphaSection`;
* standard `ℙ¹` spinor lifts `alphaPiLow` (`π_{A'}` = `(1, ζ)` north, `(ξ, 1)` south)
  and `alphaPiUp` (`π^{A'} = ε^{A'B'} π_{B'}` = `(-ζ, 1)` north, `(-1, ξ)` south);
* the Levi-Civita frame connection `frameConnMatrix g E x m`, its unprimed/primed `sl₂`
  components `unprimedSpinConn` / `primedSpinConn`, and the primed spin curvature `primedCurvature`;
* the physical 1-form `alphaThetaForm` (`π_{A'} Dπ^{A'}`), horizontal lift `alphaHorizLift`,
  horizontal alpha vector fields `alphaField` (`L_A = π^{A'} ∇_{AA'}`), their normalized
  commuting form `alphaFieldNorm` (`E_A` with `dv^B(E_A) = δ^B_A` north, `du^B(E_A) = δ^B_A` south),
  and the relative tautological line connection `alphaRelConn`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix

/-- The `u^A = x^{A 0'}` coordinate block of `x : Point`. -/
def alphaU (x : Point) : Fin 2 → ℂ := fun A => x (A, 0)

/-- The `v^A = x^{A 1'}` coordinate block of `x : Point`. -/
def alphaV (x : Point) : Fin 2 → ℂ := fun A => x (A, 1)

/-- Reassemble `x : Point` from `(u, v) : (Fin 2 → ℂ) × (Fin 2 → ℂ)`. -/
def alphaMkPoint (u v : Fin 2 → ℂ) : Point :=
  fun p => if p.2 = 0 then u p.1 else v p.1

/-- Free leaf coordinates: `v` in the north chart (`false`), `u` in the south chart (`true`). -/
def alphaFree (a : Bool) (x : Point) : Fin 2 → ℂ :=
  if a then alphaU x else alphaV x

/-- Transverse coordinates: `u` in the north chart (`false`), `v` in the south chart (`true`). -/
def alphaTrans (a : Bool) (x : Point) : Fin 2 → ℂ :=
  if a then alphaV x else alphaU x

/-- Local transversal section `V_a → Point × ℂ` (`v = 0` north, `u = 0` south). -/
def alphaSection (a : Bool) (z : Fin 3 → ℂ) : Point × ℂ :=
  if a then (alphaMkPoint 0 ![z 0, z 1], z 2) else (alphaMkPoint ![z 0, z 1] 0, z 2)

/-- Transverse-plus-angle projection `Point × ℂ → Fin 3 → ℂ`. -/
def alphaProj (a : Bool) (p : Point × ℂ) : Fin 3 → ℂ :=
  ![alphaTrans a p.1 0, alphaTrans a p.1 1, p.2]

/-- Lowered projective spinor `π_{A'}` in standard `ℙ¹` chart `a` (`(1, ζ)` north, `(ξ, 1)` south). -/
def alphaPiLow (a : Bool) (ζ : ℂ) (A' : SpinIndex) : ℂ :=
  if a then (if A' = 0 then ζ else 1) else (if A' = 0 then 1 else ζ)

/-- Raised projective spinor `π^{A'} = ε^{A'B'} π_{B'}` (`(-ζ, 1)` north, `(-1, ξ)` south). -/
def alphaPiUp (a : Bool) (ζ : ℂ) (A' : SpinIndex) : ℂ :=
  ∑ B' : SpinIndex, epsilonUpper A' B' * alphaPiLow a ζ B'

/-- Coordinate Christoffel matrix `Γ_m` with output row `r` and input column `c`. -/
def coordConnMatrix (g : MetricField) (x : Point) (m : Index) : Matrix Index Index ℂ :=
  Matrix.of (fun r c =>
    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m c r)

/-- Levi-Civita connection 1-form in an arbitrary orthonormal frame `E`:
`ω_m = E⁻¹ (∂_m E + Γ_m E)`. -/
def frameConnMatrix (g : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (m : Index) : Matrix Index Index ℂ :=
  (E x)⁻¹ * (ActualMatrixGaugeCurvature.matrixPartial m E x + coordConnMatrix g x m * E x)

/-- Unprimed `sl₂` spin connection `A_m = alpha(ω_m)`. -/
def unprimedSpinConn (g : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (m : Index) : Matrix SpinIndex SpinIndex ℂ :=
  SpinConnectionAlgebra.alpha (frameConnMatrix g E x m)

/-- Primed `sl₂` spin connection `B_m = beta(ω_m)`. -/
def primedSpinConn (g : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (m : Index) : Matrix SpinIndex SpinIndex ℂ :=
  SpinConnectionAlgebra.beta (frameConnMatrix g E x m)

/-- Unprimed spin connection contracted with a tangent vector `v : Point`. -/
def unprimedSpinConnDir (g : MetricField) (E : Point → Matrix Index Index ℂ) (x v : Point) :
    Matrix SpinIndex SpinIndex ℂ :=
  ∑ m : Index, v m • unprimedSpinConn g E x m

/-- Primed spin connection contracted with a tangent vector `v : Point`. -/
def primedSpinConnDir (g : MetricField) (E : Point → Matrix Index Index ℂ) (x v : Point) :
    Matrix SpinIndex SpinIndex ℂ :=
  ∑ m : Index, v m • primedSpinConn g E x m

/-- Primed spin curvature 2-form in coordinate basis `(m, n)`. -/
def primedCurvCoord (g : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (m n : Index) : Matrix SpinIndex SpinIndex ℂ :=
  Matrix.of (fun p q =>
      coordPartial m (fun y => primedSpinConn g E y n p q) x -
      coordPartial n (fun y => primedSpinConn g E y m p q) x) +
    (primedSpinConn g E x m * primedSpinConn g E x n -
      primedSpinConn g E x n * primedSpinConn g E x m)

/-- Primed spin curvature 2-form evaluated on tangent vectors `u, v : Point`. -/
def primedCurvature (g : MetricField) (E : Point → Matrix Index Index ℂ) (x u v : Point) :
    Matrix SpinIndex SpinIndex ℂ :=
  ∑ m : Index, ∑ n : Index, (u m * v n) • primedCurvCoord g E x m n

/-- Quadratic contraction `π_{A'} B^{A'}_{B'} π^{B'}` on `ℙ¹` chart `a`. -/
def alphaSpinQuad (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) : ℂ :=
  ∑ A' : SpinIndex, ∑ B' : SpinIndex, alphaPiLow a ζ A' * B A' B' * alphaPiUp a ζ B'

/-- Physical weighted 1-form `ϑ = π_{A'} Dπ^{A'}` in chart `a` on `Point × ℂ`. -/
def alphaThetaForm (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (p : Point × ℂ) (dw : Point × ℂ) : ℂ :=
  (if a then dw.2 else -dw.2) + alphaSpinQuad (primedSpinConnDir g E p.1 dw.1) a p.2

/-- Horizontal lift of a spacetime tangent vector `v` at `p = (x, ζ)` in chart `a`. -/
def alphaHorizLift (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (p : Point × ℂ) (v : Point) : Point × ℂ :=
  (v, (if a then -1 else 1) * alphaSpinQuad (primedSpinConnDir g E p.1 v) a p.2)

/-- Spacetime component `X_A = π^{A'} E_{A A'}` of the `A`-th alpha field. -/
def alphaSpaceVec (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex)
    (p : Point × ℂ) : Point :=
  (E p.1).mulVec (fun idx => if idx.1 = A then alphaPiUp a p.2 idx.2 else 0)

/-- Horizontal alpha vector field `L_A = π^{A'} ∇_{AA'}` on `Point × ℂ` in chart `a`. -/
def alphaField (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (p : Point × ℂ) : Point × ℂ :=
  alphaHorizLift g E a p (alphaSpaceVec E a A p)

/-- The `2 × 2` free-coordinate minor `d(free^B)(L_A)` of the alpha fields in chart `a`. -/
def alphaFreeMinor (E : Point → Matrix Index Index ℂ) (a : Bool)
    (p : Point × ℂ) : Matrix SpinIndex SpinIndex ℂ :=
  fun B A => alphaFree a (alphaSpaceVec E a A p) B

/-- Normalized commuting alpha fields `E_A` satisfying `d(free^B)(E_A) = δ^B_A`. -/
def alphaFieldNorm (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (p : Point × ℂ) : Point × ℂ :=
  ∑ C : SpinIndex, ((alphaFreeMinor E a p)⁻¹ C A) • alphaField g E a C p

/-- The scalar proportionality factor `α(B)` in `Dπ^{A'} = α(B) π^{A'}` along a horizontal step. -/
def alphaLineAlpha (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) : ℂ :=
  if a then B 0 0 - B 0 1 * ζ else B 1 1 - B 1 0 * ζ

/-- Relative tautological line connection 1-form components `α(E_A)` along the normalized alpha fields. -/
def alphaRelConn (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (p : Point × ℂ) : ℂ :=
  alphaLineAlpha (primedSpinConnDir g E p.1 (alphaFieldNorm g E a A p).1) a p.2

end ProjectiveTwistorEinsteinGerms.Cards
