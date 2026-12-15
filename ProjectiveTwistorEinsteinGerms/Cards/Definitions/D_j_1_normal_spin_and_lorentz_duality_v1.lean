module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_normal_prolongation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_real_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra
public import Mathlib.Analysis.Complex.Exponential

/-!
# Appendix J Shared Definitions: Pre-Admission Normal Spin Transport/Defect, Flat Scale Modes,
and Typed Lorentz Antilinear Duality (`D_j_1_normal_spin_and_lorentz_duality_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) providing the shared
algebraic, differential, and finite-jet definitions for Appendix J.1 (Proposition J.1), J.4
(Proposition J.5), and J.6 (Proposition J.7) of Theorem 9.12
(the v1.1 manuscript, L5020–5108, L5236–5266, L5322–5365):

1. **J.1 pre-admission rank-4 normal spin connection, exterior square, conformal splitting, and
   exact normal-tractor defect (L5064–5107)**:
   - `j1SymplecticJ`, `j1Adj2`, `j1Block4`, `j1Vec4`, `j1PointToMat`, `j1MatToPoint`,
     `j1SpinMetricPair`, `j1Pfaffian4`;
   - `j1SpinConnBlock`, `j1FullSpinConn`, `j1ExteriorSquareMap`, `j1ExteriorConnAction`;
   - `j1ConfMetric`, `j1ConfUpsilon`, `j1ConfSplitting`, `j1LowerMu`;
   - `j1TraceFreeHessSchouten`, `j1RaisedDefect`, `j1DefectCovDiv`, `j1NormalTractorDefect`.
2. **J.5 flat-space quadratic scale modes and six flat tractor initial values (L5240–5266)**:
   - `j5FlatQuad`, `j5FlatScaleMode`, `j5FlatSharp`, `j5FlatTractorInit`, `j5FlatHess0`.
3. **J.7 typed Lorentz antilinear duality, point planes, infinity forms, finite jet conjugation,
   and full-spin action (L5326–5366)**:
   - `j7HermitianH`, `j7HermitianHOver`, `j7AntilinearDual`, `j7AntilinearDualComp`;
   - `j7PointPlane`, `j7PointPlaneAnn`;
   - `j7InfinityCov`, `j7InfinityContra`;
   - `j7JetConj`, `j7JetMatConj`, `j7JetMatConjTranspose`;
   - `j7FullSpinMatrix`, `j7SpinFactorOver`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped BigOperators Matrix

/-! ### Part 1: J.1 Pre-Admission Normal Spin Connection, Conformal Splitting, and Defect -/

/-- Canonical `2 × 2` symplectic alternating matrix `J = [[0, 1], [-1, 0]]` over any ring `R`. -/
def j1SymplecticJ {R : Type*} [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -1, 0]

/-- Explicit `2 × 2` adjugate `adj(M) = [[d, -b], [-c, a]]`, avoiding any determinant division. -/
def j1Adj2 {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

/-- Assemble four `2 × 2` blocks `[[A, B], [C, D]]` into a `4 × 4` matrix over `R`. -/
def j1Block4 {R : Type*} (A B C D : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  !![A 0 0, A 0 1, B 0 0, B 0 1;
     A 1 0, A 1 1, B 1 0, B 1 1;
     C 0 0, C 0 1, D 0 0, D 0 1;
     C 1 0, C 1 1, D 1 0, D 1 1]

/-- Assemble two `2`-component spinors `(u, v)` into a `4`-component local-twistor vector. -/
def j1Vec4 {R : Type*} (u v : Fin 2 → R) : Fin 4 → R :=
  ![u 0, u 1, v 0, v 1]

/-- Convert a spacetime tangent vector `v : Point` to its `2 × 2` spinor soldering matrix. -/
def j1PointToMat (v : Point) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => v (a, b)

/-- Convert a `2 × 2` spinor soldering matrix back to a spacetime tangent vector in `Point`. -/
def j1MatToPoint (M : Matrix (Fin 2) (Fin 2) ℂ) : Point :=
  fun p => M p.1 p.2

/-- Symmetric spinor inner product `tr(A * adj(B)) = g(A, B)` matching `FixedTangent.metric`. -/
def j1SpinMetricPair {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) : R :=
  (A * j1Adj2 B).trace

/-- Standard Pfaffian `k₀₁ k₂₃ - k₀₂ k₁₃ + k₀₃ k₁₂` of a `4 × 4` skew-symmetric matrix. -/
def j1Pfaffian4 {R : Type*} [CommRing R] (K : Matrix (Fin 4) (Fin 4) R) : R :=
  K 0 1 * K 2 3 - K 0 2 * K 1 3 + K 0 3 * K 1 2

/-- Pre-admission rank-4 normal spin connection off-diagonal block
`Ω_v = [[0, i θ_v], [i adj(P^♯(v)), 0]]` for arbitrary Schouten endomorphism image `P_v_sharp`
before Einstein admission (reduces to `c θ_v` when `P = c g`, manuscript L5075). -/
def j1SpinConnBlock (P_v_sharp : Matrix (Fin 2) (Fin 2) ℂ)
    (θ_v : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  j1Block4 0 (Complex.I • θ_v) (Complex.I • j1Adj2 P_v_sharp) 0

/-- Full pre-admission rank-4 normal spin connection `diag(U, -Vᵀ) + Ω_v` including the trace-free
Levi-Civita spin connection factors `(U, V)`. -/
def j1FullSpinConn (U V P_v_sharp θ_v : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  j1Block4 U 0 0 (-V.transpose) + j1SpinConnBlock P_v_sharp θ_v

/-- Exterior-square identification `ℱ(σ, μ, ρ) = [[ρ J, -i J μ], [-i μᵀ J, σ J]]` from standard
tractors to covariant alternating `2`-forms on rank-4 local twistors (manuscript L4860, L5075). -/
def j1ExteriorSquareMap (σ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (ρ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  j1Block4 (ρ • j1SymplecticJ) ((-Complex.I) • (j1SymplecticJ * μ))
    ((-Complex.I) • (μ.transpose * j1SymplecticJ)) (σ • j1SymplecticJ)

/-- Algebraic covariant connection action `-Ωᵀ K - K Ω` on covariant `2`-forms `K`. -/
def j1ExteriorConnAction (Ω K : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  -(Ω.transpose * K) - K * Ω

/-- Conformal rescaling `ĝ = e^{2ω} g` in exponential notation (manuscript L5064). -/
def j1ConfMetric (g : MetricField) (ω : Point → ℂ) : MetricField :=
  normalRescaledMetric g (fun x => Complex.exp (ω x))

/-- Raised logarithmic derivative `Υ^♯ = ∇_g ω` associated to `ĝ = e^{2ω} g` (manuscript L5064). -/
def j1ConfUpsilon (g : MetricField) (ω : Point → ℂ) (x : Point) : Point :=
  normalGradient g ω x

/-- Conformal tractor splitting transformation `(σ, μ, ρ) ↦ (σ̂, μ̂, ρ̂)` under `ĝ = e^{2ω} g`
in the tangent middle-slot convention (manuscript L5067–5070). -/
def j1ConfSplitting (g : MetricField) (ω : Point → ℂ) (x : Point) (s : Fin 6 → ℂ) : Fin 6 → ℂ :=
  normalTractorScaleChange g (fun y => Complex.exp (ω y)) x s

/-- Covariant (lowered) middle slot `μ_a = g_{ab} μ^b` of a tractor vector `s : Fin 6 → ℂ`. -/
def j1LowerMu (gmat : Matrix Index Index ℂ) (s : Fin 6 → ℂ) : Point :=
  gmat.mulVec (trMu s)

/-- Pre-admission trace-free Hessian-Schouten defect tensor `E_{ab} = (∇_a ∇_b σ + P_{ab} σ)_0`
(manuscript Proposition J.1, L5084). -/
def j1TraceFreeHessSchouten (g : MetricField) (σ : Point → ℂ) (x : Point) (a b : Index) : ℂ :=
  normalTraceFreeHessianSchouten g σ x a b

/-- Raised middle slot `W^m_a = g^{mb} E_{ab}` of the pre-admission tractor defect `D_a I`. -/
def j1RaisedDefect (g : MetricField) (σ : Point → ℂ) (x : Point) (a m : Index) : ℂ :=
  ∑ b : Index, (g x)⁻¹ m b * j1TraceFreeHessSchouten g σ x a b

/-- Covariant divergence `∇_m W^m_a = ∇^b E_{ab}` of the pre-admission defect tensor
(manuscript Proposition J.1, L5088, L5100). -/
def j1DefectCovDiv (g : MetricField) (σ : Point → ℂ) (x : Point) (a : Index) : ℂ :=
  ∑ m : Index,
    (coordPartial m (fun y => j1RaisedDefect g σ y a m) x +
      (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * j1RaisedDefect g σ x a n) -
      (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * j1RaisedDefect g σ x n m))

/-- Pre-admission normal-tractor defect `D_v (L σ)` in direction `v` (manuscript L5088). -/
def j1NormalTractorDefect (g : MetricField) (σ : Point → ℂ) (x v : Point) : Fin 6 → ℂ :=
  normalTractorD g (normalProlongationI g σ) x v

/-! ### Part 2: J.5 Flat-Space Quadratic Scale Modes and Six Flat Tractor Initial Values -/

/-- Flat Minkowski quadratic form `q(x) = η(x, x)` on `MPt` (with `Δ_η q = 8`). -/
def j5FlatQuad (x : MPt) : ℂ :=
  metricPair FixedTangent.metric x x

/-- Six-parameter flat scale mode `f(x) = a + b(x) + γ η(x, x)` spanning `ker Hess_0`
(manuscript Proposition J.5, L5265). -/
def j5FlatScaleMode (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) (x : MPt) : ℂ :=
  a + b x + γ * j5FlatQuad x

/-- Raised flat gradient `b^♯ = η⁻¹ b` of a continuous linear form `b : MPt →L[ℂ] ℂ`. -/
def j5FlatSharp (b : MPt →L[ℂ] ℂ) : MPt :=
  FixedTangent.metricInverse.mulVec (fun i => b (Pi.single i 1))

/-- Flat tractor initial value map `(a, b, γ) ↦ (a, b^♯, -2 γ)` at `x = 0`
(manuscript Proposition J.5, L5265). -/
def j5FlatTractorInit (a : ℂ) (b : MPt →L[ℂ] ℂ) (γ : ℂ) : Fin 6 → ℂ :=
  trVec a (j5FlatSharp b) (-2 * γ)

/-- Flat trace-free Hessian `Hess_0 f` with respect to the constant flat metric `FixedTangent.metric`. -/
def j5FlatHess0 (f : MPt → ℂ) (x : MPt) (a b : Index) : ℂ :=
  normalTraceFreeHessianSchouten (fun _ => FixedTangent.metric) f x a b

/-! ### Part 3: J.7 Typed Lorentz Antilinear Duality, Point Planes, Infinity Forms, and Jets -/

/-- Hermitian local-twistor duality matrix `H_LT = [[0, 1_2], [1_2, 0]]` over `ℂ`
(manuscript Proposition J.7, L5339). -/
def j7HermitianH : Matrix (Fin 4) (Fin 4) ℂ :=
  j1Block4 0 1 1 0

/-- General ring version of `H_LT = [[0, 1_2], [1_2, 0]]` over any commutative ring `R`
(including `JetAlgebra M`). -/
def j7HermitianHOver (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  j1Block4 0 1 1 0

/-- Typed antilinear local-twistor duality `J_LT(Z) = Z^† H_LT` mapping vectors to covectors
(manuscript Proposition J.7, L5339). -/
def j7AntilinearDual (Z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun i => ∑ j : Fin 4, star (Z j) * j7HermitianH j i

/-- Companion antilinear duality `J_LT^*(W) = H_LT⁻¹ W^†` from covectors back to vectors
(satisfying `J_LT^* ∘ J_LT = id` in compatible normalized spin frames). -/
def j7AntilinearDualComp (W : Fin 4 → ℂ) : Fin 4 → ℂ :=
  j7HermitianH.mulVec (fun j => star (W j))

/-- Point plane `U_X = {(i X π, π) : π ∈ ℂ²}` in a marked spin splitting
(manuscript Proposition J.7, L5355). -/
def j7PointPlane (X : Matrix (Fin 2) (Fin 2) ℂ) : Set (Fin 4 → ℂ) :=
  {Z | ∃ π : Fin 2 → ℂ, Z = j1Vec4 ((Complex.I • X).mulVec π) π}

/-- Explicit annihilator `Ann(U_X) = {(κ, -i κ X) : κ ∈ (ℂ²)*}` of the point plane `U_X`
(manuscript Proposition J.7, L5356). -/
def j7PointPlaneAnn (X : Matrix (Fin 2) (Fin 2) ℂ) : Set (Fin 4 → ℂ) :=
  {W | ∃ κ : Fin 2 → ℂ, W = j1Vec4 κ (Matrix.vecMul κ ((-Complex.I) • X))}

/-- Covariant infinity alternating form `I_cov(c) = diag(-c J_2, J_2)` over any ring `R`
(valid for all `c`, including `c = 0`, manuscript L5147 & L5362). -/
def j7InfinityCov {R : Type*} [CommRing R] (c : R) : Matrix (Fin 4) (Fin 4) R :=
  j1Block4 ((-c) • j1SymplecticJ) 0 0 j1SymplecticJ

/-- Contravariant volume-dual infinity form `I_contra(c) = diag(J_2, -c J_2)` over any ring `R`
(valid for all `c`, including `c = 0`, manuscript L5148 & L5363). -/
def j7InfinityContra {R : Type*} [CommRing R] (c : R) : Matrix (Fin 4) (Fin 4) R :=
  j1Block4 j1SymplecticJ 0 0 ((-c) • j1SymplecticJ)

/-- Coefficientwise antilinear conjugation `j^M f(ε) ↦ j^M conj(f(conj ε))` on the finite jet ring
`JetAlgebra M = ℂ[ε] / (ε^{M+1})`, without forcing `ε` real. -/
def j7JetConj (M : ℕ) (a : JetAlgebra M) : JetAlgebra M :=
  AdjoinRoot.mk (vanishingPolynomial M)
    (Polynomial.map (starRingEnd ℂ) (coefficientPolynomial M a))

/-- Entrywise finite-jet antilinear conjugation on square matrices over `JetAlgebra M`. -/
def j7JetMatConj {n : Type*} (M : ℕ) (A : Matrix n n (JetAlgebra M)) :
    Matrix n n (JetAlgebra M) :=
  fun i j => j7JetConj M (A i j)

/-- Conjugate-transpose on square matrices over `JetAlgebra M` using `j7JetConj M`. -/
def j7JetMatConjTranspose {n : Type*} (M : ℕ) (A : Matrix n n (JetAlgebra M)) :
    Matrix n n (JetAlgebra M) :=
  fun i j => j7JetConj M (A j i)

/-- Full-spin rank-4 local-twistor action `L(A, B) = diag(A, (B⁻¹)ᵀ)` on `(ω^A, π_{A'})`,
retaining `L(-1, -1) = -1_4 ≠ 1_4`. -/
def j7FullSpinMatrix (g : FullSpinGroup.Spin) : Matrix (Fin 4) (Fin 4) ℂ :=
  j1Block4 g.1.val 0 0 ((g.2⁻¹ : FullSpinGroup.Factor).val.transpose)

/-- Division-free ring version `diag(A, adj(B)ᵀ)` of the full-spin rank-4 action over any
commutative ring `R` (matching `diag(A, B⁻ᵀ)` whenever `det B = 1`). -/
def j7SpinFactorOver (R : Type*) [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  j1Block4 A 0 0 (j1Adj2 B).transpose

end ProjectiveTwistorEinsteinGerms.Cards

end
