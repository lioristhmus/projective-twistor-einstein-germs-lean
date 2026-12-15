module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_obs_and_i1_v1
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Proposition 9.2: Mixed Einstein-Scale Defect and Explicit Repair (`T_9_2_mixed_einstein_defect_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing Proposition 9.2
(manuscript L1765–1831):
1. Exact two-wave metric `g = 2 du dv - 2 dx dy + t f(u) dx^2 + s q(x) dv^2` over any
   commutative `ℂ`-algebra `R`: exact inverse, `det = 1`, exact Christoffel list
   (`eq:gg-two-wave-christoffels`), strictly triangular connection matrices in order
   `(x, v, u, y)` (vanishing traces and product traces), exact `Ric(g) = (1/2) t s q f'' dx^2`,
   and `Scal(g) = 0` (`eq:gg-two-wave-ricci`).
2. Both single waves (`s = 0` and `t = 0`) are exact vacuum metrics with exact null coframes
   whose curvature two-forms occupy a common row (`du ∧ dx`, purely positive chirality) and a
   common column (`dx ∧ dv`, purely negative chirality).
3. For `f = u^3`, `q = x^2` over `A = ℂ[t, s]/(t^2, s^2)` (`P92DualRing`), `[t s] P^∘ = A_5`
   (`(3/2) u x^2 dx^2`), Cotton `[t s](∇_u P_{xx} - ∇_x P_{ux}) = (3/2) x^2` (`eq:gg-mixed-cotton`),
   `div A_5 = 0`, and `A_5 ∉ im(Hess_0)`, yielding a genuine nonzero obstruction class in `𝒬_5`
   (`D5Q 5`) on the nondegenerate entire analytic two-wave family.
4. Explicit removable mixed correction `H = (3/2) u^2 v x^2`: `H dx^2` has zero flat trace
   and flat divergence, `□_η H = 6 u x^2`, `Ric^{(1)}(H dx^2) = -3 u x^2 dx^2`
   (`eq:gg-mixed-explicit-repair`), and `g + t s H dx^2` is exactly Ricci-flat over `A`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent
open scoped BigOperators

/-- Proposition 9.2 (manuscript L1765–1831): opposite-chirality vacuum two-wave trial,
exact Ricci/Schouten/Cotton obstruction in `𝒬_5`, and explicit removable mixed repair over
`ℂ[t, s]/(t^2, s^2)`. -/
def T_9_2_mixed_einstein_defect_v1 : Prop :=
  -- (1) General two-wave metric over any commutative `ℂ`-algebra `R`
  (∀ (R : Type) [CommRing R] [Algebra ℂ R] (t s : R) (f q : Polynomial ℂ),
    let g := p92TwoWaveMetric R t s f q
    let gInv := p92TwoWaveInv R t s f q
    let df := p92EvalCoord R p92U f.derivative
    let ddf := p92EvalCoord R p92U f.derivative.derivative
    let dq := p92EvalCoord R p92X q.derivative
    let eq := p92EvalCoord R p92X q
    (∀ a b, g a b = g b a) ∧
    g * gInv = 1 ∧ gInv * g = 1 ∧ g.det = 1 ∧
    -- Exact Christoffel list (`eq:gg-two-wave-christoffels`)
    (∀ m b c : FixedTangent.Index,
      p92Gamma g gInv m b c =
        if m = p92V ∧ b = p92X ∧ c = p92X then
          -(p92Half R) * MvPolynomial.C t * df
        else if m = p92U ∧ b = p92X ∧ c = p92X then
          p92Half R * MvPolynomial.C (t * s) * eq * df
        else if m = p92Y ∧ ((b = p92U ∧ c = p92X) ∨ (b = p92X ∧ c = p92U)) then
          -(p92Half R) * MvPolynomial.C t * df
        else if m = p92Y ∧ b = p92V ∧ c = p92V then
          p92Half R * MvPolynomial.C s * dq
        else if m = p92U ∧ ((b = p92V ∧ c = p92X) ∨ (b = p92X ∧ c = p92V)) then
          p92Half R * MvPolynomial.C s * dq
        else 0) ∧
    -- Strictly triangular connection matrices in order `(x, v, u, y)`
    (∀ b : FixedTangent.Index, ∀ i j : Fin 4, i ≤ j → p92ConnMat g gInv b i j = 0) ∧
    (∀ b : FixedTangent.Index, (p92ConnMat g gInv b).trace = 0) ∧
    (∀ b c : FixedTangent.Index, (p92ConnMat g gInv b * p92ConnMat g gInv c).trace = 0) ∧
    -- Exact Ricci & scalar curvature (`eq:gg-two-wave-ricci`)
    (∀ b c : FixedTangent.Index,
      p92Ricci g gInv b c =
        if b = p92X ∧ c = p92X then
          p92Half R * MvPolynomial.C (t * s) * eq * ddf
        else 0) ∧
    p92Scalar g gInv = 0) ∧
  -- (2) Opposite-chirality exact vacuum single waves & exact null coframes
  (∀ (R : Type) [CommRing R] [Algebra ℂ R] (t s : R) (f q : Polynomial ℂ),
    let g1 := p92TwoWaveMetric R t 0 f q
    let g1Inv := p92TwoWaveInv R t 0 f q
    let g2 := p92TwoWaveMetric R 0 s f q
    let g2Inv := p92TwoWaveInv R 0 s f q
    let ddf := p92EvalCoord R p92U f.derivative.derivative
    let ddq := p92EvalCoord R p92X q.derivative.derivative
    p92Ricci g1 g1Inv = 0 ∧
    (∀ w : FixedTangent.Index → P92Poly R,
      2 * (p92Wave1Coframe R t f w).det = ∑ a, ∑ b, g1 a b * w a * w b) ∧
    (∀ a b c d, p92Curv g1 g1Inv a b c d =
      p92Half R * MvPolynomial.C t * ddf * p92Wedge p92U p92X a b * p92Wedge p92U p92X c d) ∧
    p92ReadPlus (p92Curv g1 g1Inv) 0 0 0 0 = -(p92Half R) * MvPolynomial.C t * ddf ∧
    (∀ a' b' c' d', p92ReadMinus (p92Curv g1 g1Inv) a' b' c' d' = 0) ∧
    p92Ricci g2 g2Inv = 0 ∧
    (∀ w : FixedTangent.Index → P92Poly R,
      2 * (p92Wave2Coframe R s q w).det = ∑ a, ∑ b, g2 a b * w a * w b) ∧
    (∀ a b c d, p92Curv g2 g2Inv a b c d =
      p92Half R * MvPolynomial.C s * ddq * p92Wedge p92X p92V a b * p92Wedge p92X p92V c d) ∧
    (∀ a b c d, p92ReadPlus (p92Curv g2 g2Inv) a b c d = 0) ∧
    p92ReadMinus (p92Curv g2 g2Inv) 1 1 1 1 = -(p92Half R) * MvPolynomial.C s * ddq) ∧
  -- (3) Concrete witness `f = u^3`, `q = x^2` over `A = ℂ[t, s]/(t^2, s^2)` and nonzero class in `𝒬_5`
  (p92T ^ 2 = 0 ∧ p92S ^ 2 = 0 ∧ p92T * p92S ≠ 0 ∧
    (∀ c : ℂ, c • (p92T * p92S) = 0 → c = 0) ∧
    (∀ t s : ℂ,
      (∀ a b, AnalyticOnNhd ℂ (fun p => p92AnalyticTwoWave t s p a b) Set.univ) ∧
      p92AnalyticTwoWave t s 0 = FixedTangent.metric ∧
      ∀ p, (p92AnalyticTwoWave t s p).det = 1) ∧
    (let gA := p92TwoWaveMetric P92DualRing p92T p92S p92F3 p92Q2
     let gAInv := p92TwoWaveInv P92DualRing p92T p92S p92F3 p92Q2
     p92SchoutenTF gA gAInv =
       (MvPolynomial.C (p92T * p92S) : P92Poly P92DualRing) •
         p92LiftTensor P92DualRing p92A5 ∧
     p92CovDeriv gA gAInv (p92Schouten gA gAInv) p92U p92X p92X -
       p92CovDeriv gA gAInv (p92Schouten gA gAInv) p92X p92U p92X =
       MvPolynomial.C (p92T * p92S) *
         p92LiftPoly P92DualRing ((3 / 2 : ℂ) • (MvPolynomial.X p92X ^ 2 : D5Poly))) ∧
    d5Div p92A5 = 0 ∧
    (∀ phi : D5Poly, d5Hess0 phi ≠ p92A5) ∧
    ∃ hA5 : p92A5 ∈ d5SymTF (5 - 2), Submodule.Quotient.mk ⟨p92A5, hA5⟩ ≠ (0 : D5Q 5)) ∧
  -- (4) Explicit removable mixed repair `H = (3/2) u^2 v x^2` (`eq:gg-mixed-explicit-repair`)
  (d5Trace p92RepairTensor = 0 ∧
    d5Div p92RepairTensor = 0 ∧
    d5Lap p92RepairH = (6 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly) ∧
    (∀ b c : FixedTangent.Index,
      d5LinRicci p92RepairTensor b c =
        if b = p92X ∧ c = p92X then
          (-3 : ℂ) • (MvPolynomial.X p92U * MvPolynomial.X p92X ^ 2 : D5Poly)
        else 0) ∧
    (let Hts : P92Poly P92DualRing :=
       MvPolynomial.C (p92T * p92S) * p92LiftPoly P92DualRing p92RepairH
     let gRep := p92RepairedMetric P92DualRing p92T p92S p92F3 p92Q2 Hts
     let gRepInv := p92RepairedInv P92DualRing p92T p92S p92F3 p92Q2 Hts
     gRep * gRepInv = 1 ∧ gRepInv * gRep = 1 ∧ gRep.det = 1 ∧
     p92Ricci gRep gRepInv = 0 ∧ p92Scalar gRep gRepInv = 0))

end ProjectiveTwistorEinsteinGerms.Cards
