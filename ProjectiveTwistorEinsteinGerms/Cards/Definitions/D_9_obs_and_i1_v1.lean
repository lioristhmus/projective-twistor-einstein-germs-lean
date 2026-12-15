module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_derived_dual_class
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_affine_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_projective_calibration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_spaces
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

/-!
# Definitions for Propositions 9.2, 9.3, 9.5 and Lemma I.1 (`D_9_obs_and_i1_v1`)

Pure definition card (zero proof terms; zero `T_*`, `C_*`, or `S_*` imports) providing the
objects needed by:
1. Proposition 9.2 (manuscript L1765–1831): the opposite-chirality vacuum two-wave family
   `g = 2 du dv - 2 dx dy + t f(u) dx^2 + s q(x) dv^2` over any commutative `ℂ`-algebra `R`
   (including `ℂ` and `ℂ[t, s]/(t^2, s^2)`), its inverse, Christoffels, curvature, Ricci,
   scalar curvature, Schouten tensor, covariant derivative, single-wave null coframes,
   chiral spinor readouts, and explicit mixed repair `H = (3/2) u^2 v x^2`.
2. Proposition 9.3 (manuscript L1847–1877): symmetric Darboux contact-jet isotropy Lie
   algebras (`α = dz + ω(v, dv)/2`, `sp_4(ℂ)`, `Sp_4(ℂ)`, horizontal modules `z^a Sym^d H^*`,
   exact contact bracket and finite-order jet truncation), holomorphic `ℂ^*` representations
   with Chern classes on `Q = ℙ^1 × ℙ^1`, and flat whole-neighborhood optical sections
   `Hess_0 σ = 0` with small translation and weight-one conformal dilation invariance.
3. Proposition 9.5 (manuscript L1902–1920): fixed cotangent projection `pr`-projectibility
   for `p9PosChart` and the displayed negative contact-lift witness `G = e^4 / r`.
4. Lemma I.1 (manuscript L4801–4826): pre-admission trial defect `r_{ij}`, adapted D.9
   defect `(G_i ∘ Φ_{ij})^{-1} r_{ij}`, and calibrated affine reduction predicate built on
   `D_5_7_affine_cauchy` and `D_5_7_projective_calibration`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent
open scoped BigOperators

/-! ### Part 1: Proposition 9.2 — Opposite-chirality two-wave trial and mixed repair -/

/-- Coordinate index `u = (0, 0)` in `η = 2 du dv - 2 dx dy`. -/
def p92U : FixedTangent.Index := (0, 0)

/-- Coordinate index `v = (1, 1)` in `η = 2 du dv - 2 dx dy`. -/
def p92V : FixedTangent.Index := (1, 1)

/-- Coordinate index `x = (0, 1)` in `η = 2 du dv - 2 dx dy`. -/
def p92X : FixedTangent.Index := (0, 1)

/-- Coordinate index `y = (1, 0)` in `η = 2 du dv - 2 dx dy`. -/
def p92Y : FixedTangent.Index := (1, 0)

/-- Triangular ordering `(x, v, u, y)` of the four null coordinates. -/
def p92Order : Fin 4 → FixedTangent.Index := ![p92X, p92V, p92U, p92Y]

/-- The ideal `(t^2, s^2)` in `ℂ[t, s]`. -/
def p92DualIdeal : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2}

/-- The truncated bivariate algebra `A = ℂ[t, s]/(t^2, s^2)`. -/
abbrev P92DualRing : Type := MvPolynomial (Fin 2) ℂ ⧸ p92DualIdeal

/-- Generator `t` in `ℂ[t, s]/(t^2, s^2)`. -/
def p92T : P92DualRing := Ideal.Quotient.mk p92DualIdeal (MvPolynomial.X 0)

/-- Generator `s` in `ℂ[t, s]/(t^2, s^2)`. -/
def p92S : P92DualRing := Ideal.Quotient.mk p92DualIdeal (MvPolynomial.X 1)

/-- Polynomials in the four flat null coordinates with coefficients in `R`. -/
abbrev P92Poly (R : Type) [CommRing R] := MvPolynomial FixedTangent.Index R

/-- Symmetric covariant or contravariant 4x4 polynomial tensor over `R`. -/
abbrev P92Metric (R : Type) [CommRing R] :=
  Matrix FixedTangent.Index FixedTangent.Index (P92Poly R)

/-- Lift a complex coordinate polynomial to `P92Poly R`. -/
def p92LiftPoly (R : Type) [CommRing R] [Algebra ℂ R] (p : D5Poly) : P92Poly R :=
  MvPolynomial.map (algebraMap ℂ R) p

/-- Lift a complex polynomial two-tensor to `P92Metric R`. -/
def p92LiftTensor (R : Type) [CommRing R] [Algebra ℂ R] (h : D5Tensor) : P92Metric R :=
  fun a b => p92LiftPoly R (h a b)

/-- Constant `1 / 2` in `P92Poly R`. -/
def p92Half (R : Type) [CommRing R] [Algebra ℂ R] : P92Poly R :=
  MvPolynomial.C (algebraMap ℂ R (1 / 2 : ℂ))

/-- Evaluate a univariate polynomial `f` at coordinate `i` inside `P92Poly R`. -/
def p92EvalCoord (R : Type) [CommRing R] [Algebra ℂ R]
    (i : FixedTangent.Index) (f : Polynomial ℂ) : P92Poly R :=
  p92LiftPoly R (Polynomial.aeval (MvPolynomial.X i : D5Poly) f)

/-- Flat metric `η = 2 du dv - 2 dx dy` over `P92Poly R`. -/
def p92FlatMetric (R : Type) [CommRing R] [Algebra ℂ R] : P92Metric R :=
  fun a b => MvPolynomial.C (FixedTangent.metricOver R a b)

/-- Elementary symmetric tensor `e_i ⊗ e_i` over `P92Poly R`. -/
def p92DiagTensor (R : Type) [CommRing R] (i : FixedTangent.Index) : P92Metric R :=
  fun a b => if a = i ∧ b = i then 1 else 0

/-- Two-wave metric `g = η + t f(u) dx^2 + s q(x) dv^2` (`eq:gg-two-wave-trial`). -/
def p92TwoWaveMetric (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) : P92Metric R :=
  p92FlatMetric R +
    (MvPolynomial.C t * p92EvalCoord R p92U f) • p92DiagTensor R p92X +
    (MvPolynomial.C s * p92EvalCoord R p92X q) • p92DiagTensor R p92V

/-- Exact inverse of the two-wave metric: `g^{uv} = 1`, `g^{xy} = -1`, `g^{uu} = -s q`,
`g^{yy} = -t f`. -/
def p92TwoWaveInv (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) : P92Metric R :=
  p92FlatMetric R -
    (MvPolynomial.C s * p92EvalCoord R p92X q) • p92DiagTensor R p92U -
    (MvPolynomial.C t * p92EvalCoord R p92U f) • p92DiagTensor R p92Y

/-- Two-wave metric with an added `H dx^2` perturbation (`g + H dx^2`). -/
def p92RepairedMetric (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) : P92Metric R :=
  p92TwoWaveMetric R t s f q + H • p92DiagTensor R p92X

/-- Exact inverse of `g + H dx^2`: subtracts `H` from `g^{yy}`. -/
def p92RepairedInv (R : Type) [CommRing R] [Algebra ℂ R] (t s : R)
    (f q : Polynomial ℂ) (H : P92Poly R) : P92Metric R :=
  p92TwoWaveInv R t s f q - H • p92DiagTensor R p92Y

/-- Lowered Levi-Civita symbols `Γ_{d, bc} = (1/2)(∂_b g_{cd} + ∂_c g_{bd} - ∂_d g_{bc})`. -/
def p92LowerGamma {R : Type} [CommRing R] [Algebra ℂ R] (g : P92Metric R)
    (b c d : FixedTangent.Index) : P92Poly R :=
  p92Half R * (MvPolynomial.pderiv b (g c d) + MvPolynomial.pderiv c (g b d) -
    MvPolynomial.pderiv d (g b c))

/-- Christoffel symbols `Γ^m_{bc} = g^{md} Γ_{d, bc}`. -/
def p92Gamma {R : Type} [CommRing R] [Algebra ℂ R] (g gInv : P92Metric R)
    (m b c : FixedTangent.Index) : P92Poly R :=
  ∑ d, gInv m d * p92LowerGamma g b c d

/-- Connection matrix `(M_b)^i_j = Γ^{p92Order i}_{b, p92Order j}` in order `(x, v, u, y)`. -/
def p92ConnMat {R : Type} [CommRing R] [Algebra ℂ R] (g gInv : P92Metric R)
    (b : FixedTangent.Index) : Matrix (Fin 4) (Fin 4) (P92Poly R) :=
  fun i j => p92Gamma g gInv (p92Order i) b (p92Order j)

/-- Raised Riemann curvature `R^m_{abc}` (last-slot convention matching `CoordinateFields`). -/
def p92RaisedCurv {R : Type} [CommRing R] [Algebra ℂ R] (g gInv : P92Metric R)
    (a b c m : FixedTangent.Index) : P92Poly R :=
  MvPolynomial.pderiv a (p92Gamma g gInv m b c) -
    MvPolynomial.pderiv b (p92Gamma g gInv m a c) +
    ∑ n, (p92Gamma g gInv m a n * p92Gamma g gInv n b c -
      p92Gamma g gInv m b n * p92Gamma g gInv n a c)

/-- Lowered Riemann curvature `R_{abcd} = g_{dm} R^m_{abc}`. -/
def p92Curv {R : Type} [CommRing R] [Algebra ℂ R] (g gInv : P92Metric R)
    (a b c d : FixedTangent.Index) : P92Poly R :=
  ∑ m, g d m * p92RaisedCurv g gInv a b c m

/-- Exact Ricci tensor `Ric_{bc} = g^{ad} R_{abcd}`. -/
def p92Ricci {R : Type} [CommRing R] [Algebra ℂ R] (g gInv : P92Metric R) : P92Metric R :=
  fun b c => ∑ a, ∑ d, gInv a d * p92Curv g gInv a b c d

/-- Exact scalar curvature `Scal = g^{bc} Ric_{bc}`. -/
def p92Scalar {R : Type} [CommRing R] [Algebra ℂ R] (g gInv : P92Metric R) : P92Poly R :=
  ∑ b, ∑ c, gInv b c * p92Ricci g gInv b c

/-- Exact Schouten tensor `P_{bc} = (1/2)(Ric_{bc} - (1/6) Scal g_{bc})`. -/
def p92Schouten {R : Type} [CommRing R] [Algebra ℂ R] (g gInv : P92Metric R) : P92Metric R :=
  fun b c =>
    p92Half R * (p92Ricci g gInv b c -
      MvPolynomial.C (algebraMap ℂ R (1 / 6 : ℂ)) * p92Scalar g gInv * g b c)

/-- Trace-free Schouten tensor `P^∘_{bc} = P_{bc} - (1/4)(g^{pq} P_{pq}) g_{bc}`. -/
def p92SchoutenTF {R : Type} [CommRing R] [Algebra ℂ R] (g gInv : P92Metric R) : P92Metric R :=
  fun b c =>
    p92Schouten g gInv b c -
      MvPolynomial.C (algebraMap ℂ R (1 / 4 : ℂ)) *
        (∑ p, ∑ q, gInv p q * p92Schouten g gInv p q) * g b c

/-- Covariant derivative `∇_a T_{bc}` of a covariant two-tensor `T`. -/
def p92CovDeriv {R : Type} [CommRing R] [Algebra ℂ R] (g gInv : P92Metric R)
    (T : P92Metric R) (a b c : FixedTangent.Index) : P92Poly R :=
  MvPolynomial.pderiv a (T b c) -
    ∑ m, p92Gamma g gInv m a b * T m c -
    ∑ m, p92Gamma g gInv m a c * T b m

/-- Exact null coframe matrix `[[du, dx], [dy - (t f/2) dx, dv]]` for the first wave (`s = 0`),
evaluated on a tangent vector `w`. -/
def p92Wave1Coframe (R : Type) [CommRing R] [Algebra ℂ R] (t : R) (f : Polynomial ℂ)
    (w : FixedTangent.Index → P92Poly R) : Matrix (Fin 2) (Fin 2) (P92Poly R) :=
  !![w p92U, w p92X;
     w p92Y - p92Half R * MvPolynomial.C t * p92EvalCoord R p92U f * w p92X, w p92V]

/-- Exact null coframe matrix `[[du + (s q/2) dv, dx], [dy, dv]]` for the second wave (`t = 0`),
evaluated on a tangent vector `w`. -/
def p92Wave2Coframe (R : Type) [CommRing R] [Algebra ℂ R] (s : R) (q : Polynomial ℂ)
    (w : FixedTangent.Index → P92Poly R) : Matrix (Fin 2) (Fin 2) (P92Poly R) :=
  !![w p92U + p92Half R * MvPolynomial.C s * p92EvalCoord R p92X q * w p92V, w p92X;
     w p92Y, w p92V]

/-- Coordinate wedge two-form `(dx^i ∧ dx^j)_{ab}`. -/
def p92Wedge {R : Type} [CommRing R] (i j a b : FixedTangent.Index) : P92Poly R :=
  (if a = i ∧ b = j then 1 else 0) - (if a = j ∧ b = i then 1 else 0)

/-- Self-dual (positive chirality) spinor readout on a polynomial curvature tensor. -/
def p92ReadPlus {R : Type} [CommRing R] [Algebra ℂ R]
    (C : FixedTangent.Index → FixedTangent.Index → FixedTangent.Index → FixedTangent.Index →
      P92Poly R)
    (a b c d : FixedTangent.SpinIndex) : P92Poly R :=
  MvPolynomial.C (algebraMap ℂ R (-(1 / 4 : ℂ))) *
    ∑ a', ∑ b', ∑ c', ∑ d',
      MvPolynomial.C
        (algebraMap ℂ R (FixedTangent.epsilonUpper a' b' * FixedTangent.epsilonUpper c' d')) *
        C (a, a') (b, b') (c, c') (d, d')

/-- Anti-self-dual (negative chirality) spinor readout on a polynomial curvature tensor. -/
def p92ReadMinus {R : Type} [CommRing R] [Algebra ℂ R]
    (C : FixedTangent.Index → FixedTangent.Index → FixedTangent.Index → FixedTangent.Index →
      P92Poly R)
    (a' b' c' d' : FixedTangent.SpinIndex) : P92Poly R :=
  MvPolynomial.C (algebraMap ℂ R (-(1 / 4 : ℂ))) *
    ∑ a, ∑ b, ∑ c, ∑ d,
      MvPolynomial.C
        (algebraMap ℂ R (FixedTangent.epsilonUpper a b * FixedTangent.epsilonUpper c d)) *
        C (a, a') (b, b') (c, c') (d, d')

/-- Cubic wave profile `f(u) = u^3`. -/
def p92F3 : Polynomial ℂ := Polynomial.X ^ 3

/-- Quadratic wave profile `q(x) = x^2`. -/
def p92Q2 : Polynomial ℂ := Polynomial.X ^ 2

/-- Mixed obstruction tensor `A_5 = (3/2) u x^2 dx^2` (`eq:gg-mixed-cotton`). -/
def p92A5 : D5Tensor :=
  fun a b =>
    if a = p92X ∧ b = p92X then
      (3 / 2 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly)
    else 0

/-- Explicit mixed repair profile `H = (3/2) u^2 v x^2` (`eq:gg-mixed-explicit-repair`). -/
def p92RepairH : D5Poly :=
  (3 / 2 : ℂ) •
    (MvPolynomial.X p92U ^ 2 * MvPolynomial.X p92V * MvPolynomial.X p92X ^ 2 : D5Poly)

/-- Explicit mixed repair tensor `H dx^2`. -/
def p92RepairTensor : D5Tensor :=
  fun a b => if a = p92X ∧ b = p92X then p92RepairH else 0

/-- Pointwise evaluation of the complex two-wave family `g(t, s)` with `f = u^3`, `q = x^2`. -/
def p92AnalyticTwoWave (t s : ℂ) (p : FixedTangent.Index → ℂ) :
    Matrix FixedTangent.Index FixedTangent.Index ℂ :=
  fun a b => MvPolynomial.eval p (p92TwoWaveMetric ℂ t s p92F3 p92Q2 a b)

/-! ### Part 2: Proposition 9.3 — Contact-local optical bundle obstruction -/

/-- Standard symplectic matrix `J` on `H = ℂ^4`. -/
def p93J : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     -1, 0, 0, 0;
     0, -1, 0, 0]

/-- Symplectic pairing `ω(u, v) = u^T J v` on `H = ℂ^4`. -/
def p93Omega (u v : Fin 4 → ℂ) : ℂ :=
  dotProduct u (p93J.mulVec v)

/-- Membership in `sp_4(ℂ)`: `X^T J + J X = 0`. -/
def IsP93Sp4Lie (X : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  X.transpose * p93J + p93J * X = 0

/-- Membership in `Sp_4(ℂ)`: `g^T J g = J`. -/
def IsP93Sp4Group (g : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  g.transpose * p93J * g = p93J

/-- Matrix commutator `[A, B] = A B - B A`. -/
def p93MatBracket {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A * B - B * A

/-- Complex-linear Lie algebra homomorphism `sp_4(ℂ) → gl_2(ℂ)`. -/
def IsP93Sp4LieHom (rho : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ X Y, IsP93Sp4Lie X → IsP93Sp4Lie Y → rho (X + Y) = rho X + rho Y) ∧
  (∀ (c : ℂ) X, IsP93Sp4Lie X → rho (c • X) = c • rho X) ∧
  (∀ X Y, IsP93Sp4Lie X → IsP93Sp4Lie Y →
    rho (p93MatBracket X Y) = p93MatBracket (rho X) (rho Y))

/-- Contact polynomials in symmetric Darboux coordinates `(z, q_1, q_2, p_1, p_2)`. -/
abbrev P93Poly := MvPolynomial (Fin 5) ℂ

/-- Weighted contact degree `2a + d` of a monomial `z^a v^d`. -/
def p93ContactWeight (e : Fin 5 →₀ ℕ) : ℕ :=
  2 * e 0 + e 1 + e 2 + e 3 + e 4

/-- Horizontal Euler operator `E_v = ∑ v_j ∂_{v_j}`. -/
def p93EulerH (f : P93Poly) : P93Poly :=
  MvPolynomial.X 1 * MvPolynomial.pderiv 1 f +
  MvPolynomial.X 2 * MvPolynomial.pderiv 2 f +
  MvPolynomial.X 3 * MvPolynomial.pderiv 3 f +
  MvPolynomial.X 4 * MvPolynomial.pderiv 4 f

/-- Horizontal symplectic Poisson bracket `{f, g}_ω`. -/
def p93PoissonH (f g : P93Poly) : P93Poly :=
  MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 3 g -
  MvPolynomial.pderiv 3 f * MvPolynomial.pderiv 1 g +
  MvPolynomial.pderiv 2 f * MvPolynomial.pderiv 4 g -
  MvPolynomial.pderiv 4 f * MvPolynomial.pderiv 2 g

/-- Exact symmetric Darboux contact bracket `{f, g}` for `α = dz + ω(v, dv)/2`. -/
def p93ContactBracket (f g : P93Poly) : P93Poly :=
  p93PoissonH f g +
  (f - (1 / 2 : ℂ) • p93EulerH f) * MvPolynomial.pderiv 0 g -
  (g - (1 / 2 : ℂ) • p93EulerH g) * MvPolynomial.pderiv 0 f

/-- Truncation of a contact polynomial to isotropy weights `2 ≤ 2a + d ≤ N`. -/
def p93JetTrunc (N : ℕ) (f : P93Poly) : P93Poly :=
  ∑ e ∈ f.support.filter (fun e => 2 ≤ p93ContactWeight e ∧ p93ContactWeight e ≤ N),
    MvPolynomial.monomial e (f.coeff e)

/-- Support predicate for the order-`N` contact isotropy jet algebra (`2 ≤ 2a + d ≤ N`). -/
def IsP93IsoJet (N : ℕ) (f : P93Poly) : Prop :=
  ∀ e ∈ f.support, 2 ≤ p93ContactWeight e ∧ p93ContactWeight e ≤ N

/-- Support predicate for the horizontal Hamiltonian module `z^a Sym^d H^*`. -/
def IsP93HorizModule (a d : ℕ) (f : P93Poly) : Prop :=
  ∀ e ∈ f.support, e 0 = a ∧ e 1 + e 2 + e 3 + e 4 = d

/-- Truncated Lie bracket on the finite-order `N`-jet contact isotropy algebra. -/
def p93JetBracket (N : ℕ) (f g : P93Poly) : P93Poly :=
  p93JetTrunc N (p93ContactBracket f g)

/-- Embedding `sp_4(ℂ) ↪ Sym^2 H^*` given by `Q_X(v) = -(1/2) v^T J X v`. -/
def p93Sp4ToQuad (X : Matrix (Fin 4) (Fin 4) ℂ) : P93Poly :=
  (-(1 / 2 : ℂ)) •
    ∑ i : Fin 4, ∑ j : Fin 4,
      ((p93J * X) i j) • (MvPolynomial.X i.succ * MvPolynomial.X j.succ)

/-- Lie algebra homomorphism from the order-`N` contact isotropy jet algebra to `gl_2(ℂ)`. -/
def IsP93ContactJetLieHom (N : ℕ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ f g, IsP93IsoJet N f → IsP93IsoJet N g → rho (f + g) = rho f + rho g) ∧
  (∀ (c : ℂ) f, IsP93IsoJet N f → rho (c • f) = c • rho f) ∧
  (∀ f g, IsP93IsoJet N f → IsP93IsoJet N g →
    rho (p93JetBracket N f g) = p93MatBracket (rho f) (rho g))

/-- Nilpotent symplectic transvection generator `N_u = u (u^T J) ∈ sp_4(ℂ)` with `N_u^2 = 0`. -/
def p93TransvGen (u : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => u i * ∑ k : Fin 4, u k * p93J k j

/-- Symplectic transvection `T_{u, t} = 1 + t N_u ∈ Sp_4(ℂ)` acting by `v ↦ v + t ω(u, v) u`. -/
def p93Transvection (u : Fin 4 → ℂ) (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  1 + t • p93TransvGen u

/-- Support predicate for the unipotent contact-jet isotropy Lie algebra `𝔤_{≥3} / 𝔤_{>N}`. -/
def IsP93UnipJet (N : ℕ) (f : P93Poly) : Prop :=
  ∀ e ∈ f.support, 3 ≤ p93ContactWeight e ∧ p93ContactWeight e ≤ N

/-- Holomorphic/differentiable group representation `Π_Sp : Sp_4(ℂ) → GL_2(ℂ)` whose derivative
along nilpotent one-parameter subgroups `1 + t N` (`N ∈ sp_4(ℂ), N^2 = 0`) equals `rhoSp N`. -/
def IsP93HoloSp4Rep (PiSp : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (rhoSp : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  PiSp 1 = 1 ∧
  (∀ g h, IsP93Sp4Group g → IsP93Sp4Group h → PiSp (g * h) = PiSp g * PiSp h) ∧
  (∀ M, IsP93Sp4Lie M → M * M = 0 →
    (∀ i j : Fin 2, Differentiable ℂ (fun t : ℂ => PiSp (1 + t • M) i j)) ∧
    ∀ i j : Fin 2, deriv (fun t : ℂ => PiSp (1 + t • M) i j) 0 = rhoSp M i j)

/-- Holomorphic group homomorphism `Φ : ℂ^* → GL_2(ℂ)`. -/
def IsP93HoloCStarRep (Phi : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ i j : Fin 2, DifferentiableOn ℂ (fun z => Phi z i j) {z : ℂ | z ≠ 0}) ∧
  Phi 1 = 1 ∧
  ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → Phi (z * w) = Phi z * Phi w

/-- Holomorphic order-`N` contact-jet isotropy group representation `Π` on the Levi product
`(ℂ^* × Sp_4(ℂ)) ⋉ U_0^{(N)}` (with `U_0^{(N)}` generated by one-parameter exponentials of
`𝔤_{≥3} / 𝔤_{>N}`), coupled to its Lie differential `rho`. -/
def IsP93ContactJetGroupRep (N : ℕ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
    (Pi : ℂ → Matrix (Fin 4) (Fin 4) ℂ → List P93Poly → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsP93ContactJetLieHom N rho ∧
  (∀ lam g L, lam ≠ 0 → IsP93Sp4Group g → (∀ f ∈ L, IsP93UnipJet N f) →
    Pi lam g L = Pi lam 1 [] * Pi 1 g [] * Pi 1 1 L) ∧
  IsP93HoloCStarRep (fun lam => Pi lam 1 []) ∧
  (∀ i j : Fin 2, deriv (fun t : ℂ => Pi (Complex.exp t) 1 [] i j) 0 = rho (MvPolynomial.X 0) i j) ∧
  IsP93HoloSp4Rep (fun g => Pi 1 g []) (fun X => rho (p93Sp4ToQuad X)) ∧
  Pi 1 1 [] = 1 ∧
  (∀ L1 L2, (∀ f ∈ L1, IsP93UnipJet N f) → (∀ f ∈ L2, IsP93UnipJet N f) →
    Pi 1 1 (L1 ++ L2) = Pi 1 1 L1 * Pi 1 1 L2) ∧
  (∀ f, IsP93UnipJet N f →
    Pi 1 1 [(0 : ℂ) • f] = 1 ∧
    (∀ s t : ℂ, Pi 1 1 [(s + t) • f] = Pi 1 1 [s • f] * Pi 1 1 [t • f]) ∧
    (∀ i j : Fin 2, Differentiable ℂ (fun t : ℂ => Pi 1 1 [t • f] i j)) ∧
    ∀ i j : Fin 2, deriv (fun t : ℂ => Pi 1 1 [t • f] i j) 0 = rho f i j)

/-- A fiber vector `v ∈ ℂ^2` is invariant under the entire order-`N` contact-jet isotropy
group representation `Π` and annihilated by its full Lie differential `rho`. -/
def IsP93ContactJetInvariantVec (N : ℕ) (rho : P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
    (Pi : ℂ → Matrix (Fin 4) (Fin 4) ℂ → List P93Poly → Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin 2 → ℂ) : Prop :=
  (∀ lam g L, lam ≠ 0 → IsP93Sp4Group g → (∀ f ∈ L, IsP93UnipJet N f) →
    (Pi lam g L).mulVec v = v) ∧
  (∀ f, IsP93IsoJet N f → (rho f).mulVec v = 0)

/-- Splitting of `Φ : ℂ^* → GL_2(ℂ)` into integer contact-line characters `L^a ⊕ L^b`. -/
def HasP93CharWeights (Phi : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (a b : ℤ) : Prop :=
  ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧
    ∀ z : ℂ, z ≠ 0 → Phi z = P * !![z ^ a, 0; 0, z ^ b] * P⁻¹

/-- Chern class coefficients `(c_1/(h_1+h_2), c_2/(h_1 h_2))` of `L^a ⊕ L^b` on `Q = ℙ^1 × ℙ^1`
with `L|_Q = 𝒪(1, 1)`. -/
def p93ChernSum (a b : ℤ) : ℤ × ℤ := (a + b, 2 * a * b)

/-- Chern class coefficients of the flat optical restriction `𝒪 ⊕ 𝒪(1, 1)` on `Q`. -/
def p93OpticalChern : ℤ × ℤ := (1, 0)

/-- A point of flat complexified four-space `ℂ^4`. -/
abbrev P93SpacePt := FixedTangent.Index → ℂ

/-- Coordinate partial derivative `∂_a f` on `ℂ^4`. -/
def p93SpaceD (a : FixedTangent.Index) (f : P93SpacePt → ℂ) : P93SpacePt → ℂ :=
  fun x => fderiv ℂ f x (Pi.single a 1)

/-- Flat Laplacian `Δ σ = η^{ab} ∂_a ∂_b σ` on `ℂ^4`. -/
def p93SpaceLap (sigma : P93SpacePt → ℂ) (x : P93SpacePt) : ℂ :=
  ∑ a, ∑ b, FixedTangent.metricInverse a b * p93SpaceD a (p93SpaceD b sigma) x

/-- Flat whole-neighborhood optical section equation `Hess_0 σ = 0` on `U`. -/
def IsP93FlatOpticalSection (U : Set P93SpacePt) (sigma : P93SpacePt → ℂ) : Prop :=
  AnalyticOnNhd ℂ sigma U ∧
  ∀ x ∈ U, ∀ a b : FixedTangent.Index,
    p93SpaceD a (p93SpaceD b sigma) x =
      (1 / 4 : ℂ) * p93SpaceLap sigma x * FixedTangent.metric a b

/-- Explicit model `σ(x) = A + B_a x^a + C η(x, x)` of whole-neighborhood flat optical sections. -/
def p93OpticalModel (A : ℂ) (B : FixedTangent.Index → ℂ) (C : ℂ) (x : P93SpacePt) : ℂ :=
  A + (∑ a, B a * x a) + C * (∑ a, ∑ b, FixedTangent.metric a b * x a * x b)

/-- Invariance of `σ` under small translations comparing neighboring flat sky germs. -/
def IsP93SmallTransInvariant (R : ℝ) (sigma : P93SpacePt → ℂ) : Prop :=
  ∃ delta : ℝ, 0 < delta ∧ delta ≤ R / 2 ∧
    ∀ t ∈ Metric.ball (0 : P93SpacePt) delta,
      ∀ x ∈ Metric.ball (0 : P93SpacePt) delta, sigma (x + t) = sigma x

/-- Invariance of `σ` under small weight-one conformal dilations `σ(x) ↦ r⁻¹ σ(r x)`. -/
def IsP93WeightOneDilationInvariant (R : ℝ) (sigma : P93SpacePt → ℂ) : Prop :=
  ∃ eps : ℝ, 0 < eps ∧
    ∀ r : ℂ, r ≠ 0 → ‖r - 1‖ < eps →
      ∀ x ∈ Metric.ball (0 : P93SpacePt) (R / 2),
        r • x ∈ Metric.ball (0 : P93SpacePt) R → r⁻¹ * sigma (r • x) = sigma x

/-! ### Part 3: Proposition 9.5 — Fixed-source projection obstruction -/

/-- `X : P9Pt → P9Pt` is `pr`-related on `U` to `Y : P9Base → P9Base` along `p9PosChart`. -/
def IsP95PrRelated (U : Set P9Pt) (X : P9Pt → P9Pt) (Y : P9Base → P9Base) : Prop :=
  ∀ x ∈ U, p9PosChart (X x) = Y (p9PosChart x)

/-- `X : P9Pt → P9Pt` descends through `pr = p9PosChart` to a vector field on `T_0`. -/
def IsP95PrProjectible (U : Set P9Pt) (X : P9Pt → P9Pt) : Prop :=
  ∃ Y : P9Base → P9Base, IsP95PrRelated U X Y

/-- Coefficient array for the displayed original negative class `F_{-6} = 24 / ζ`. -/
def p95NegArray : ℕ → ℕ → ℕ → ℂ :=
  fun r a j => if r = 0 ∧ a = 0 ∧ j = 0 then 24 else 0

/-- Displayed negative dual-chart witness `G(e, s, r) = e^4 / r` corresponding to `F_{-6} = 24 / ζ`. -/
def p95NegWitness : P9Base → ℂ := fun y => y 0 ^ 4 / y 2

/-- Linear incidence combination `A = w^0 + ϱ w^1 + ζ s`. -/
def p95A (x : P9Pt) : ℂ := x 0 + x 2 * x 1 + x 4 * x 3

/-- Overlap where `ϱ ≠ 0`, `ζ ≠ 0`, and `A = w^0 + ϱ w^1 + ζ s ≠ 0`. -/
def p95Overlap : Set P9Pt := {x : P9Pt | x 2 ≠ 0 ∧ x 4 ≠ 0 ∧ p95A x ≠ 0}

/-! ### Part 4: Lemma I.1 — Pre-admission calibrated reduction and exact D.9 defect -/

/-- Pre-admission section trial defect `r_{ij} = s_i ∘ Φ_{ij} - B_{ij} s_j`
(`eq:gg-preadmission-actual-states`). -/
def pI1TrialDefect {R Zi Zj : Type} [CommRing R] (phi : Zj → Zi)
    (si : Zi → P57State R) (sj : Zj → P57State R) (B : Zj → P57Matrix R) (z : Zj) :
    Fin 2 → R :=
  p57Column (si (phi z)) - (B z).mulVec (p57Column (sj z))

/-- Adapted D.9 defect `(G_i ∘ Φ_{ij})^{-1} r_{ij}` (`eq:gg-preadmission-exact-defect`). -/
def pI1AdaptedDefect {R Zi Zj : Type} [CommRing R] (phi : Zj → Zi)
    (si : Zi → P57State R) (sj : Zj → P57State R) (B : Zj → P57Matrix R) (z : Zj) :
    Fin 2 → R :=
  (p57Frame (si (phi z)))⁻¹.mulVec (pI1TrialDefect phi si sj B z)

/-- Calibrated affine translation `a_{ij} = -b_{ij} / c_{ij}` from an adapted transition matrix. -/
def pI1AffineShift {R Zi Zj : Type} [CommRing R] (phi : Zj → Zi)
    (si : Zi → P57State R) (sj : Zj → P57State R) (B : Zj → P57Matrix R)
    (c : Zj → Rˣ) (z : Zj) : R :=
  p57Translation (p57Adapt phi si sj B z 0 1) (c z)

/-- Calibrated affine reduction predicate at `z`: triangular adapted transition
`T_{ij} = p57Triangle b_{ij} c_{ij}`, optical recovery, affine coordinate equivalence,
and dual projective chart law. -/
def IsPI1CalibratedAffineReduction {R Zi Zj : Type} [CommRing R] (phi : Zj → Zi)
    (si : Zi → P57State R) (sj : Zj → P57State R) (B : Zj → P57Matrix R)
    (c : Zj → Rˣ) (z : Zj) : Prop :=
  let T := p57Adapt phi si sj B z
  let b := T 0 1
  let a := pI1AffineShift phi si sj B c z
  T = p57Triangle b (c z) ∧
  p57Frame (si (phi z)) * p57Triangle (-((c z : R) * a)) (c z) * (p57Frame (sj z))⁻¹ = B z ∧
  (∀ tauI tauJ : R,
    p57AffineMap phi c (pI1AffineShift phi si sj B c) (z, tauJ) = (phi z, tauI) ↔
      tauJ = b + (c z : R) * tauI) ∧
  (∀ t : R, p57ProjectiveChart T t ((↑(c z)⁻¹ : R) * t + a))

end ProjectiveTwistorEinsteinGerms.Cards
