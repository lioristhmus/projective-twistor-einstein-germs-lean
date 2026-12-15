module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMatrixGaugeCurvature
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.VectorField

/-!
# Appendix E.1: Curved negative massless fields, projective alpha fields, and relative `L^{-6}` complex

For a metric field `g` with an orthonormal frame `E : Point → Matrix Index Index ℂ`
(`(E x)ᵀ g(x) E(x) = η`), this file defines:
* coordinate splittings `e1AlphaU`/`e1AlphaV`, free/transverse projections `e1AlphaFree`/`e1AlphaTrans`,
  and local transversal sections `e1AlphaSection`;
* standard `ℙ¹` spinor lifts `e1AlphaPiLow` (`π_{A'}` = `(1, ζ)` north, `(ξ, 1)` south) and
  `e1AlphaPiUp` (`π^{A'} = ε^{A'B'} π_{B'}` = `(-ζ, 1)` north, `(-1, ξ)` south);
* the Levi-Civita frame connection `e1FrameConnMatrix`, primed `sl₂` spin connection `e1PrimedSpinConn`,
  horizontal alpha fields `e1AlphaField` (`L_A = π^{A'} ∇_{AA'}`), normalized commuting alpha fields
  `e1AlphaFieldNorm` (`E_A` with `d(free^B)(E_A) = δ^B_A`), and relative tautological line connection
  `e1AlphaRelConn` (`α(E_A)` in `Dπ^{A'} = α π^{A'}`);
* the curved negative massless spin-2 field equation `IsNegMasslessOn` (`∇^{AA'} ψ_{A'B'C'D'} = 0`),
  the five-term lift `e1FiveTermLift` (`h(x, ζ) = ∑_{j=0}^4 ψ_j(x) ζ^{-j-1}`, manuscript eq. L3592),
  the relative `L^w` differentials `e1RelDerivL` / `e1RelDerivE` / `e1RelDiff1E`, and the explicit
  §E.1 complete-fiber splitting `e1SplitNorthL` / `e1SplitSouthL` / `e1SplitNorm`.

All definitions are purely descriptive and definitionally aligned with `D_7_alpha_fields` and
`D_e_1_fiber_contour`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix

/-- The `u^A = x^{A 0'}` coordinate block of `x : Point`. -/
def e1AlphaU (x : Point) : Fin 2 → ℂ := fun A => x (A, 0)

/-- The `v^A = x^{A 1'}` coordinate block of `x : Point`. -/
def e1AlphaV (x : Point) : Fin 2 → ℂ := fun A => x (A, 1)

/-- Reassemble `x : Point` from `(u, v) : (Fin 2 → ℂ) × (Fin 2 → ℂ)`. -/
def e1AlphaMkPoint (u v : Fin 2 → ℂ) : Point :=
  fun p => if p.2 = 0 then u p.1 else v p.1

/-- Free leaf coordinates: `v` in the north chart (`false`), `u` in the south chart (`true`). -/
def e1AlphaFree (a : Bool) (x : Point) : Fin 2 → ℂ :=
  if a then e1AlphaU x else e1AlphaV x

/-- Transverse coordinates: `u` in the north chart (`false`), `v` in the south chart (`true`). -/
def e1AlphaTrans (a : Bool) (x : Point) : Fin 2 → ℂ :=
  if a then e1AlphaV x else e1AlphaU x

/-- Local transversal section `V_a → Point × ℂ` (`v = 0` north, `u = 0` south). -/
def e1AlphaSection (a : Bool) (z : Fin 3 → ℂ) : Point × ℂ :=
  if a then (e1AlphaMkPoint 0 ![z 0, z 1], z 2) else (e1AlphaMkPoint ![z 0, z 1] 0, z 2)

/-- Lowered projective spinor `π_{A'}` in standard `ℙ¹` chart `a` (`(1, ζ)` north, `(ξ, 1)` south). -/
def e1AlphaPiLow (a : Bool) (ζ : ℂ) (A' : SpinIndex) : ℂ :=
  if a then (if A' = 0 then ζ else 1) else (if A' = 0 then 1 else ζ)

/-- Raised projective spinor `π^{A'} = ε^{A'B'} π_{B'}` (`(-ζ, 1)` north, `(-1, ξ)` south). -/
def e1AlphaPiUp (a : Bool) (ζ : ℂ) (A' : SpinIndex) : ℂ :=
  ∑ B' : SpinIndex, epsilonUpper A' B' * e1AlphaPiLow a ζ B'

/-- Coordinate Christoffel matrix `Γ_m` with output row `r` and input column `c`. -/
def e1CoordConnMatrix (g : MetricField) (x : Point) (m : Index) : Matrix Index Index ℂ :=
  Matrix.of (fun r c =>
    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x m c r)

/-- Levi-Civita connection 1-form in an orthonormal frame `E`: `ω_m = E⁻¹ (∂_m E + Γ_m E)`. -/
def e1FrameConnMatrix (g : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (m : Index) : Matrix Index Index ℂ :=
  (E x)⁻¹ * (ActualMatrixGaugeCurvature.matrixPartial m E x + e1CoordConnMatrix g x m * E x)

/-- Primed `sl₂` spin connection `B_m = beta(ω_m)`. -/
def e1PrimedSpinConn (g : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (m : Index) : Matrix SpinIndex SpinIndex ℂ :=
  SpinConnectionAlgebra.beta (e1FrameConnMatrix g E x m)

/-- Primed spin connection contracted with a tangent vector `v : Point`. -/
def e1PrimedSpinConnDir (g : MetricField) (E : Point → Matrix Index Index ℂ) (x v : Point) :
    Matrix SpinIndex SpinIndex ℂ :=
  ∑ m : Index, v m • e1PrimedSpinConn g E x m

/-- Quadratic contraction `π_{A'} B^{A'}_{B'} π^{B'}` on `ℙ¹` chart `a`. -/
def e1AlphaSpinQuad (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) : ℂ :=
  ∑ A' : SpinIndex, ∑ B' : SpinIndex, e1AlphaPiLow a ζ A' * B A' B' * e1AlphaPiUp a ζ B'

/-- Scalar proportionality factor `α(B)` in `Dπ^{A'} = α(B) π^{A'}` along a horizontal step. -/
def e1AlphaLineAlpha (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) : ℂ :=
  if a then B 0 0 - B 0 1 * ζ else B 1 1 - B 1 0 * ζ

/-- Horizontal lift of a spacetime tangent vector `v` at `p = (x, ζ)` in chart `a`. -/
def e1AlphaHorizLift (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (p : Point × ℂ) (v : Point) : Point × ℂ :=
  (v, (if a then -1 else 1) * e1AlphaSpinQuad (e1PrimedSpinConnDir g E p.1 v) a p.2)

/-- Frame basis vector `E_{A A'}(x)` (column `(A, A')` of `E x`). -/
def e1FrameVec (E : Point → Matrix Index Index ℂ) (x : Point) (A A' : SpinIndex) : Point :=
  (E x).mulVec (Pi.single (A, A') (1 : ℂ))

/-- Spacetime component `X_A = π^{A'} E_{A A'}` of the `A`-th alpha field. -/
def e1AlphaSpaceVec (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex)
    (p : Point × ℂ) : Point :=
  (E p.1).mulVec (fun idx => if idx.1 = A then e1AlphaPiUp a p.2 idx.2 else 0)

/-- Horizontal alpha vector field `L_A = π^{A'} ∇_{AA'}` on `Point × ℂ` in chart `a`. -/
def e1AlphaField (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (p : Point × ℂ) : Point × ℂ :=
  e1AlphaHorizLift g E a p (e1AlphaSpaceVec E a A p)

/-- The `2 × 2` free-coordinate minor `d(free^B)(L_A)` of the alpha fields in chart `a`. -/
def e1AlphaFreeMinor (E : Point → Matrix Index Index ℂ) (a : Bool)
    (p : Point × ℂ) : Matrix SpinIndex SpinIndex ℂ :=
  fun B A => e1AlphaFree a (e1AlphaSpaceVec E a A p) B

/-- Normalized commuting alpha fields `E_A` satisfying `d(free^B)(E_A) = δ^B_A`. -/
def e1AlphaFieldNorm (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (p : Point × ℂ) : Point × ℂ :=
  ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) • e1AlphaField g E a C p

/-- Relative tautological line connection 1-form components `α(E_A)` along the normalized fields. -/
def e1AlphaRelConn (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (p : Point × ℂ) : ℂ :=
  e1AlphaLineAlpha (e1PrimedSpinConnDir g E p.1 (e1AlphaFieldNorm g E a A p).1) a p.2

/-- Complete symmetry of a 4-index primed spinor field `ψ_{A'B'C'D'}` on `S`. -/
def IsSymmSpin4 (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (S : Set Point) : Prop :=
  ∀ x ∈ S, ∀ (B : Fin 4 → SpinIndex) (σ : Equiv.Perm (Fin 4)), ψ x (B ∘ σ) = ψ x B

/-- Covariant derivative `(∇_{AA'} ψ)_{B₀B₁B₂B₃}(x)` of a primed 4-spinor field in frame `E`. -/
def e1FrameCovDeriv (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (x : Point) (A A' : SpinIndex)
    (B : Fin 4 → SpinIndex) : ℂ :=
  let v := e1FrameVec E x A A'
  let Bm := e1PrimedSpinConnDir g E x v
  fderiv ℂ (fun y => ψ y B) x v -
    ∑ k : Fin 4, ∑ C' : SpinIndex, Bm C' (B k) * ψ x (Function.update B k C')

/-- Negative-chirality massless field divergence `∇_{A1'} ψ_{0'B} - ∇_{A0'} ψ_{1'B}`
(equivalently `ε^{E'A'} ∇_{AE'} ψ_{A'B'C'D'}`). -/
def e1MasslessDiv (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (x : Point) (A : SpinIndex)
    (B : Fin 3 → SpinIndex) : ℂ :=
  e1FrameCovDeriv g E ψ x A 1 (Matrix.vecCons 0 B) -
    e1FrameCovDeriv g E ψ x A 0 (Matrix.vecCons 1 B)

/-- `ψ` is an analytic symmetric negative-chirality spin-2 massless field on `ball 0 ρ`
with respect to the curved background `(g, E)`. -/
def IsNegMasslessOn (g : MetricField) (E : Point → Matrix Index Index ℂ) (ρ : ℝ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) : Prop :=
  0 < ρ ∧
  (∀ B, AnalyticOnNhd ℂ (fun x => ψ x B) (Metric.ball (0 : Point) ρ)) ∧
  IsSymmSpin4 ψ (Metric.ball (0 : Point) ρ) ∧
  ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ (A : SpinIndex) (B : Fin 3 → SpinIndex),
    e1MasslessDiv g E ψ x A B = 0

/-- The `j`-th symmetric tensor component `ψ_j(x)` (with `j` indices equal to `1'` and `4 - j`
equal to `0'`), matching manuscript eq. `eq:gg-penrose-five-term-lift` (L3592). -/
def e1FieldComp (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (j : Fin 5) (x : Point) : ℂ :=
  ψ x (fun i : Fin 4 => if (i : ℕ) < (j : ℕ) then 1 else 0)

/-- The five-term fiber lift `h(x, ζ) = ∑_{j=0}^4 ψ_j(x) ζ^{-j-1}` (manuscript L3592). -/
def e1FiveTermLift (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (p : Point × ℂ) : ℂ :=
  ∑ j : Fin 5, e1FieldComp ψ j p.1 * p.2 ^ (-((j : ℕ) : ℤ) - 1)

/-- Fiber residue integral `(2πi)⁻¹ ∮_{|ζ|=1} π_{B₀} π_{B₁} π_{B₂} π_{B₃} F(x, ζ) dζ`
(definitionally identical to `e1FiberContour`). -/
def e1Spin4Contour (F : Point × ℂ → ℂ) (x : Point) (B : Fin 4 → SpinIndex) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    circleIntegral (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * F (x, ζ)) 0 1

/-- Relative `L^w` covariant derivative `D_{L_A} f = L_A(f) - w · α(L_A) · f` along the
unnormalized alpha field `L_A` (for `L^{-6}`, `w = -6` gives `L_A(f) + 6 α(L_A) f`). -/
def e1RelDerivL (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (w : ℤ) (f : Point × ℂ → ℂ) (p : Point × ℂ) : ℂ :=
  fderiv ℂ f p (e1AlphaField g E a A p) -
    (w : ℂ) * e1AlphaLineAlpha (e1PrimedSpinConnDir g E p.1 (e1AlphaSpaceVec E a A p)) a p.2 * f p

/-- Relative `L^w` covariant derivative `D_{E_A} f = E_A(f) - w · α(E_A) · f` along the
normalized commuting alpha field `E_A`. -/
def e1RelDerivE (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (A : SpinIndex) (w : ℤ) (f : Point × ℂ → ℂ) (p : Point × ℂ) : ℂ :=
  fderiv ℂ f p (e1AlphaFieldNorm g E a A p) - (w : ℂ) * e1AlphaRelConn g E a A p * f p

/-- Relative exterior derivative `d_α k (E_0, E_1) = D_{E_0}(k_1) - D_{E_1}(k_0)` of an
`L^w`-valued relative 1-form `k` along the commuting normalized fields `(E_0, E_1)`. -/
def e1RelDiff1E (g : MetricField) (E : Point → Matrix Index Index ℂ) (a : Bool)
    (w : ℤ) (k : SpinIndex → Point × ℂ → ℂ) (p : Point × ℂ) : ℂ :=
  e1RelDerivE g E a 0 w (k 1) p - e1RelDerivE g E a 1 w (k 0) p

/-- Explicit §E.1 north 1-form splitting `k_N(L_A^N)(x, ζ)` (degree-1 polynomial in `ζ`). -/
def e1SplitNorthL (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (A : SpinIndex) (p : Point × ℂ) : ℂ :=
  let B0 := e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 A 0)
  let B1 := e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 A 1)
  let d0 := e1FrameCovDeriv g E ψ p.1 A 0 (fun _ => 0)
  let psi0 := e1FieldComp ψ 0 p.1
  (d0 + 5 * B1 1 0 * psi0) - 5 * B0 1 0 * psi0 * p.2

/-- Explicit §E.1 south 1-form splitting `k_S(L_A^S)(x, ξ)` (degree-1 polynomial in `ξ`). -/
def e1SplitSouthL (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (A : SpinIndex) (p : Point × ℂ) : ℂ :=
  let B0 := e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 A 0)
  let B1 := e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 A 1)
  let d4 := e1FrameCovDeriv g E ψ p.1 A 1 (fun _ => 1)
  let psi4 := e1FieldComp ψ 4 p.1
  (d4 + 5 * B0 0 1 * psi4) - 5 * B1 0 1 * psi4 * p.2

/-- Coordinate-normalized relative 1-form `k_a(E_A)(p)` contracted with the commuting fields
`E_A` (manuscript L3688). -/
def e1SplitNorm (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (a : Bool) (A : SpinIndex) (p : Point × ℂ) : ℂ :=
  ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) *
    (if a then e1SplitSouthL g E ψ C p else e1SplitNorthL g E ψ C p)

/-- Geometric parent hypothesis from Lemma 7.2 / §E.2: on `B_{R₀} × D_4`, the free-coordinate
minor is invertible, the normalized alpha fields `(E_0, E_1)` are analytic and commute
(`[E_0, E_1] = 0`), and the relative tautological line connection `α` is analytic and closed
(`E_0(α_1) = E_1(α_0)`). -/
def HasFlatCommutingAlpha (g : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ : ℝ) : Prop :=
  0 < R₀ ∧
  ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ Metric.ball (0 : Point) R₀ → p.2 ∈ Metric.ball (0 : ℂ) 4 →
    (e1AlphaFreeMinor E a p).det ≠ 0 ∧
    (∀ A : SpinIndex, AnalyticAt ℂ (e1AlphaFieldNorm g E a A) p ∧
      e1AlphaFree a (e1AlphaFieldNorm g E a A p).1 = Pi.single A 1) ∧
    VectorField.lieBracket ℂ (e1AlphaFieldNorm g E a 0) (e1AlphaFieldNorm g E a 1) p = 0 ∧
    (∀ A : SpinIndex, AnalyticAt ℂ (e1AlphaRelConn g E a A) p) ∧
    fderiv ℂ (e1AlphaRelConn g E a 1) p (e1AlphaFieldNorm g E a 0 p) =
      fderiv ℂ (e1AlphaRelConn g E a 0) p (e1AlphaFieldNorm g E a 1 p)

end ProjectiveTwistorEinsteinGerms.Cards
