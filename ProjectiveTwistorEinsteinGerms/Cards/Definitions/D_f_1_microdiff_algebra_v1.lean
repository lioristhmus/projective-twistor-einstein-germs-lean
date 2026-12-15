module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import ProjectiveTwistorEinsteinGerms.Amplitude.Algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_affine_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_p1p1_standard
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

/-!
# Analytic Half-Density Microdifferential Algebra, Finite-Amplitude Descent,
First Negative-Order Units, and Complete-Sky Cone (`D_f_1_microdiff_algebra_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) formalizing
all shared interfaces for Appendix F.1–F.5 and Proposition 9.6 (manuscript lines 1925–1934
and 3772–3985), designed for direct reuse by Appendix F.6–F.9, Appendix G, and Appendix H:

1. **Local cotangent coordinates and conic homogeneity (F.1)**:
   Base coordinates `y = (w⁰, w¹, ζ) : Fin 3 → ℂ` and momenta `p = (p₀, p₁, p₂) : Fin 3 → ℂ`
   on the open sector `p₀ ≠ 0`, contact-to-phase conversion `(x, t) ↔ (y, p)`, partial
   derivatives `f1DY`, `f1DP`, iterated multiindex derivatives `f1IterY`, `f1IterP`, and
   the canonical Poisson bracket `{·, ·}_can` (`f1Poisson`).
2. **Analytic half-density microdifferential total symbols (F.1)**:
   Drop-indexed total symbols `P : ℕ → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ` with Gevrey-1 factorial
   bounds `‖P r y p‖ ≤ M * A^r * r!` on strict compact parents, normal symbol product
   `f1DropProd` (`eq:gg-op-symbol-product`), formal complex-linear adjoint `f1DropAdjoint`
   (`eq:gg-op-adjoint-bound`), Weyl symbol conversions `exp(± (1/2) ∑ ∂_{y_i} ∂_{p_i})`
   (`f1WeylToNormal`, `f1NormalToWeyl`), Weyl product `f1DropWeylProd`, `ℤ`-graded order
   filtration `F_m` (`f1InFiltration`), principal symbol `σ_m` (`f1Principal`), skew
   order-one lift `B(H) = (Q_0(H) - Q_0(H)^*)/2` (`f1SkewLift`), positive source symbol
   `p₀ F_{w¹} - p₁ F_{w⁰}` (`f1PosSourceSym`), general negative source symbol modes
   (`f1NegSourceMode`, `eq:gg-op-general-negative`), and the example `F_{-6} = 24/ζ ↦
   H_- = -4 ζ K³ / (p₀ p₁)` (`f1NegExampleSym`, `eq:gg-op-negative-example`).
3. **Finite-amplitude operator algebra over `A_N = JetAlgebra N` (Theorem F.1)**:
   `A_N`-valued total symbols `F1JetSym N`, truncation `N + 1 → N`, finite-polynomial
   exponential `exp(B)` and logarithm `log(C)`, adjoint action `Ad(U)`, reference
   half-density overlap predicates, and coherent finite-amplitude descent (`eq:gg-op-coherence`).
4. **First negative-order unit sheaf `𝒰₁`, Moyal third-order bracket, and unit neutralization
   (Proposition F.2, §F.3)**:
   `𝒰₁ = {1 + Ā : Ā ∈ F_{-1}/F_{-2}} ⊂ (F_0/F_{-2})^\times` (`eq:gg-op-first-units`),
   contact symplectization transport (`eq:gg-op-affine-transport`), Moyal third-order bracket
   `Π³(H, K) / 24` (`f1Moyal3`, `eq:gg-op-moyal-defect`), and the unit neutralization equation
   `g_{ij} φ_{ij}(g_{jk}) C_{ijk} = g_{ik}` (`eq:gg-op-neutralization`).
5. **Fixed-object structured quantization (F.4) and complete-sky cone `𝒬̂ = 𝒪(-1,-1)^\times`
   over `Q = ℙ¹ × ℙ¹` (Proposition F.3)**:
   Structured local automorphisms, Euler inner-unit recursion (`eq:gg-op-relative-inner-euler`),
   structured quantization atlas predicate retaining filtration, full graded symbols, formal
   adjoint with square and degree-zero duality coherences, and the complete-sky punctured
   cone `𝒬̂ = {(a,b,c,d) ∈ ℂ⁴ \ {0} : ad = bc}` with its 4-chart transitions, 8-chart
   simply-connected slit cover, rank-1 local systems, and calibrated cone-point framing.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-! ### 1. Cotangent Phase Space, Conic Open Sets, Derivatives, and Poisson Bracket -/

/-- Local base coordinates `y = (w⁰, w¹, ζ)` on `T₀`. -/
abbrev F1Coord := Fin 3 → ℂ

/-- Local cotangent phase-space point `(y, p) ∈ ℂ³ × ℂ³`. -/
abbrev F1PhasePt := F1Coord × F1Coord

/-- Open cotangent sector `p₀ ≠ 0` of `ℂ³ × (ℂ³ \ {0})`. -/
def f1ConicSector : Set F1PhasePt :=
  {q | q.2 0 ≠ 0}

/-- A subset of `ℂ³ × ℂ³` is conic if it is closed under nonzero complex momentum scaling. -/
def f1IsConic (U : Set F1PhasePt) : Prop :=
  ∀ q ∈ U, ∀ c : ℂ, c ≠ 0 → (q.1, c • q.2) ∈ U

/-- Momentum homogeneity of integer degree `d` on `U`. -/
def f1IsHomog (d : ℤ) (U : Set F1PhasePt) (f : F1PhasePt → ℂ) : Prop :=
  ∀ q ∈ U, ∀ c : ℂ, c ≠ 0 → f (q.1, c • q.2) = c ^ d * f q

/-- Conversion from contact chart `(w⁰, w¹, ϱ, s, ζ)` and scale `t` to `(y, p)` with
`p = t (1, ϱ, s)`. -/
def f1ContactToPhase (x : P9Pt) (t : ℂ) : F1PhasePt :=
  (![x 0, x 1, x 4], ![t, t * x 2, t * x 3])

/-- Projection from cotangent coordinates `(y, p)` on `p₀ ≠ 0` to contact coordinates
`(w⁰, w¹, p₁/p₀, p₂/p₀, ζ)`. -/
def f1PhaseToContact (q : F1PhasePt) : P9Pt :=
  ![q.1 0, q.1 1, q.2 1 / q.2 0, q.2 2 / q.2 0, q.1 2]

/-- Degree-one homogeneous lift `H = t h` of a contact Hamiltonian `h : P9Pt → ℂ`. -/
def f1HomLift (h : P9Pt → ℂ) : F1PhasePt → ℂ :=
  fun q => q.2 0 * h (f1PhaseToContact q)

/-- Degree-minus-one homogeneous lift `t⁻¹ a` of an affine translation `a : P9Pt → ℂ`. -/
def f1InvHomLift (a : P9Pt → ℂ) : F1PhasePt → ℂ :=
  fun q => (q.2 0)⁻¹ * a (f1PhaseToContact q)

/-- Base coordinate partial derivative `∂_{y_i}` on `ℂ³ × ℂ³`. -/
def f1DY (i : Fin 3) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => fderiv ℂ f q (Pi.single i 1, 0)

/-- Momentum coordinate partial derivative `∂_{p_i}` on `ℂ³ × ℂ³`. -/
def f1DP (i : Fin 3) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => fderiv ℂ f q (0, Pi.single i 1)

/-- Iterated base multiindex partial derivative `∂_y^α`. -/
def f1IterY (α : Fin 3 → ℕ) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  (f1DY 2)^[α 2] ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] f))

/-- Iterated momentum multiindex partial derivative `∂_p^α`. -/
def f1IterP (α : Fin 3 → ℕ) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  (f1DP 2)^[α 2] ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] f))

/-- Multiindex factorial `α! = α₀! α₁! α₂!`. -/
def f1MultiFact (α : Fin 3 → ℕ) : ℕ :=
  (α 0).factorial * (α 1).factorial * (α 2).factorial

/-- Sum over all multiindices `α : Fin 3 → ℕ` of total length `|α| = k`. -/
def f1MultiSum (k : ℕ) (g : (Fin 3 → ℕ) → ℂ) : ℂ :=
  ∑ a0 ∈ Finset.range (k + 1),
    ∑ a1 ∈ Finset.range (k + 1 - a0),
      g ![a0, a1, k - a0 - a1]

/-- Canonical cotangent Poisson bracket `{f, g}_can = ∑_i (∂_{p_i} f ∂_{y_i} g - ∂_{y_i} f ∂_{p_i} g)`. -/
def f1Poisson (f g : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => ∑ i : Fin 3, (f1DP i f q * f1DY i g q - f1DY i f q * f1DP i g q)

/-- Momentum sign flip `(y, p) ↦ (y, -p)`. -/
def f1NegMom (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => f (q.1, -q.2)

/-! ### 2. Concrete Microdifferential Total Symbols, Gevrey-1 Bounds, Normal Product, Adjoint, and Weyl Conversion -/

/-- Drop-indexed microdifferential total symbol `r ↦ P_{m - r}(y, p)`. -/
abbrev F1DropSym := ℕ → F1Coord → F1Coord → ℂ

/-- Uncurried `r`-th drop piece `q ↦ P r q.1 q.2` of a drop-indexed total symbol. -/
def f1Piece (P : F1DropSym) (r : ℕ) : F1PhasePt → ℂ :=
  fun q => P r q.1 q.2

/-- Analytic Gevrey-1 factorial symbol bound `‖P r y p‖ ≤ M * A^r * r!` on a set `K`. -/
def f1DropHasGevrey (K : Set F1PhasePt) (P : F1DropSym) (M A : ℝ) : Prop :=
  0 ≤ M ∧ 0 < A ∧ ∀ (r : ℕ), ∀ q ∈ K, ‖P r q.1 q.2‖ ≤ M * A ^ r * (r.factorial : ℝ)

/-- Uniform analytic Gevrey-1 factorial bound across a parameter set `S`. -/
def f1DropHasUniformGevrey {ι : Type} (S : Set ι) (K : Set F1PhasePt)
    (P : ι → F1DropSym) (M A : ℝ) : Prop :=
  0 ≤ M ∧ 0 < A ∧ ∀ μ ∈ S, f1DropHasGevrey K (P μ) M A

/-- Analytic order-`m` half-density microdifferential symbol on a conic open set `U`:
every piece `P r` is holomorphic and homogeneous of degree `m - r`, with Gevrey-1 factorial
bounds on every compact subset `K ⊆ U`. -/
def f1DropIsAnalytic (m : ℤ) (U : Set F1PhasePt) (P : F1DropSym) : Prop :=
  IsOpen U ∧ f1IsConic U ∧
  (∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U ∧ f1IsHomog (m - r) U (f1Piece P r)) ∧
  ∀ K : Set F1PhasePt, IsCompact K → K ⊆ U → ∃ M A : ℝ, f1DropHasGevrey K P M A

/-- Unit total symbol `1` (at order `0`). -/
def f1DropOne : F1DropSym :=
  fun r _ _ => if r = 0 then 1 else 0

/-- Pure top-order normal symbol lift `Q_0(H)` having only the drop-`0` term `H`. -/
def f1DropQ0 (H : F1PhasePt → ℂ) : F1DropSym :=
  fun r y p => if r = 0 then H (y, p) else 0

/-- Normal microdifferential symbol product `P ∘ Q` (`eq:gg-op-symbol-product`):
`(P ∘ Q)_k = ∑_{r + s + |α| = k} (α!)⁻¹ (∂_p^α P_r)(∂_y^α Q_s)`. -/
def f1DropProd (P Q : F1DropSym) : F1DropSym :=
  fun k y p =>
    ∑ r ∈ Finset.range (k + 1),
      ∑ s ∈ Finset.range (k + 1 - r),
        f1MultiSum (k - r - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1Piece P r) (y, p) *
            f1IterY α (f1Piece Q s) (y, p)

/-- Formal complex-linear adjoint `P^*` (`eq:gg-op-adjoint-bound`):
`(P^*)_k(y, p) = ∑_{r + |α| = k} (α!)⁻¹ ∂_p^α ∂_y^α [P_r(y, -p)]`. -/
def f1DropAdjoint (P : F1DropSym) : F1DropSym :=
  fun k y p =>
    ∑ r ∈ Finset.range (k + 1),
      f1MultiSum (k - r) fun α =>
        ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece P r))) (y, p)

/-- Exponential conversion operator `exp(c ∑_i ∂_{y_i} ∂_{p_i})` on total symbols. -/
def f1DropWeylConv (c : ℂ) (P : F1DropSym) : F1DropSym :=
  fun k y p =>
    ∑ r ∈ Finset.range (k + 1),
      f1MultiSum (k - r) fun α =>
        (c ^ (k - r) * ((f1MultiFact α : ℂ))⁻¹) *
          f1IterP α (f1IterY α (f1Piece P r)) (y, p)

/-- Conversion from Weyl total symbol to normal total symbol: `exp(+ ½ ∑ ∂_{y_i} ∂_{p_i})`. -/
def f1WeylToNormal (P : F1DropSym) : F1DropSym :=
  f1DropWeylConv (1 / 2 : ℂ) P

/-- Conversion from normal total symbol to Weyl total symbol: `exp(- ½ ∑ ∂_{y_i} ∂_{p_i})`. -/
def f1NormalToWeyl (P : F1DropSym) : F1DropSym :=
  f1DropWeylConv (-(1 / 2 : ℂ)) P

/-- Weyl symbol product `P ★_W Q`, conjugated from the normal product by `exp(± ½ ∑ ∂_{y_i} ∂_{p_i})`. -/
def f1DropWeylProd (P Q : F1DropSym) : F1DropSym :=
  f1NormalToWeyl (f1DropProd (f1WeylToNormal P) (f1WeylToNormal Q))

/-- Weyl symbol commutator `[P, Q]_W = P ★_W Q - Q ★_W P`. -/
def f1DropWeylComm (P Q : F1DropSym) : F1DropSym :=
  fun r y p => f1DropWeylProd P Q r y p - f1DropWeylProd Q P r y p

/-- Linear skew-adjoint order-one normal lift `B(H) = (Q_0(H) - Q_0(H)^*) / 2` (§F.1). -/
def f1SkewLift (H : F1PhasePt → ℂ) : F1DropSym :=
  fun r y p => (1 / 2 : ℂ) * (f1DropQ0 H r y p - f1DropAdjoint (f1DropQ0 H) r y p)

/-- Positive source degree-one symbol `p₀ F_{w¹} - p₁ F_{w⁰}` of `F_{w¹} ∂_{w⁰} - F_{w⁰} ∂_{w¹}`. -/
def f1PosSourceSym (F : F1Coord → ℂ) : F1PhasePt → ℂ :=
  fun q => q.2 0 * p9BaseD 1 F q.1 - q.2 1 * p9BaseD 0 F q.1

/-- Euler contraction `K = w⁰ p₀ + w¹ p₁ + ζ p₂` entering the negative source symbol (§F.1). -/
def f1EulerK (q : F1PhasePt) : ℂ :=
  q.1 0 * q.2 0 + q.1 1 * q.2 1 + q.1 2 * q.2 2

/-- Single `(r, a, j)` mode of the general negative source degree-one symbol `H_-`
(`eq:gg-op-general-negative`), omitting zero-prefactor summands before evaluating powers. -/
def f1NegSourceMode (U : ℕ → ℕ → ℕ → ℂ) (r a j : ℕ) (q : F1PhasePt) : ℂ :=
  ((-1 : ℂ) ^ r * U r a j) /
    (((r + 4 - j).factorial : ℂ) * (j.factorial : ℂ) *
      (q.2 0) ^ (r + 1 - a) * (q.2 1) ^ (a + 1)) *
    (-(if j = 0 then 0 else (j : ℂ) * (-f1EulerK q) ^ (r + 4 - j) * (q.2 2) ^ (j - 1)) +
      (if r + 4 ≤ j then 0
        else q.1 2 * ((r + 4 - j : ℕ) : ℂ) * (-f1EulerK q) ^ (r + 3 - j) * (q.2 2) ^ j))

/-- Partial sum up to degree `R` of the general negative source symbol `H_-`. -/
def f1NegSourcePartialSum (U : ℕ → ℕ → ℕ → ℂ) (R : ℕ) (q : F1PhasePt) : ℂ :=
  ∑ r ∈ Finset.range (R + 1),
    ∑ a ∈ Finset.range (r + 1),
      ∑ j ∈ Finset.range (r + 5),
        f1NegSourceMode U r a j q

/-- Derived dual monomial `G_{r;a,j}(e, s, r_var)` on the dual chart `P9Base` whose contact
lift `p9NegLift` reproduces `f1NegSourceMode U r a j` after multiplying by `p₀`. -/
def f1NegDualMode (U : ℕ → ℕ → ℕ → ℂ) (r a j : ℕ) (y : P9Base) : ℂ :=
  ((-1 : ℂ) ^ r * U r a j) / (((r + 4 - j).factorial : ℂ) * (j.factorial : ℂ)) *
    (y 0) ^ (r + 4 - j) * (y 1) ^ j / (y 2) ^ (a + 1)

/-- Explicit negative source symbol example `H_- = -4 ζ K³ / (p₀ p₁)` for `F_{-6} = 24 / ζ`
(`eq:gg-op-negative-example`). -/
def f1NegExampleSym : F1PhasePt → ℂ :=
  fun q => -4 * q.1 2 * f1EulerK q ^ 3 / (q.2 0 * q.2 1)

/-! ### 3. `ℤ`-Graded Total Symbols, Order Filtration `F_m`, and Principal Symbol `σ_m` -/

/-- `ℤ`-graded microdifferential total symbol `d ↦ P_d(y, p)`. -/
abbrev F1ZSym := ℤ → F1Coord → F1Coord → ℂ

/-- Degree-`d` component `q ↦ P d q.1 q.2` of a `ℤ`-graded total symbol. -/
def f1ZPiece (P : F1ZSym) (d : ℤ) : F1PhasePt → ℂ :=
  fun q => P d q.1 q.2

/-- Embed a drop-indexed order-`m` symbol into `ℤ`-graded total symbols. -/
def f1OfDrop (m : ℤ) (P : F1DropSym) : F1ZSym :=
  fun d y p => if d ≤ m then P (m - d).toNat y p else 0

/-- Read the drop-indexed pieces `r ↦ P_{m - r}` of a `ℤ`-graded symbol at order `m`. -/
def f1ToDrop (m : ℤ) (P : F1ZSym) : F1DropSym :=
  fun r y p => P (m - r) y p

/-- Order filtration `F_m` on `U`: all homogeneous pieces of degree `d > m` vanish on `U`. -/
def f1InFiltration (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym) : Prop :=
  ∀ d : ℤ, m < d → ∀ q ∈ U, P d q.1 q.2 = 0

/-- Principal symbol `σ_m(P)` at order `m`. -/
def f1Principal (m : ℤ) (P : F1ZSym) : F1PhasePt → ℂ :=
  fun q => P m q.1 q.2

/-- Termwise holomorphic and homogeneous `ℤ`-graded symbol of order at most `m` on conic open `U`
(without asserting Gevrey-1 growth across drops). -/
def f1ZIsFormalAnalytic (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym) : Prop :=
  IsOpen U ∧ f1IsConic U ∧ f1InFiltration m U P ∧
  ∀ r : ℕ, AnalyticOnNhd ℂ (f1ZPiece P (m - r)) U ∧ f1IsHomog (m - r) U (f1ZPiece P (m - r))

/-- Analytic `ℤ`-graded symbol of order at most `m` on conic open `U`. -/
def f1ZIsAnalytic (m : ℤ) (U : Set F1PhasePt) (P : F1ZSym) : Prop :=
  f1InFiltration m U P ∧ f1DropIsAnalytic m U (f1ToDrop m P)

/-- Pointwise agreement of `ℤ`-graded symbols on `U`. -/
def f1ZEqOn (U : Set F1PhasePt) (P Q : F1ZSym) : Prop :=
  ∀ d : ℤ, ∀ q ∈ U, P d q.1 q.2 = Q d q.1 q.2

/-- Unit `1` in `F1ZSym`. -/
def f1ZOne : F1ZSym :=
  f1OfDrop 0 f1DropOne

/-- Zero `0` in `F1ZSym`. -/
def f1ZZero : F1ZSym :=
  fun _ _ _ => 0

/-- Pointwise sum of `ℤ`-graded symbols. -/
def f1ZAdd (P Q : F1ZSym) : F1ZSym :=
  fun d y p => P d y p + Q d y p

/-- Pointwise difference of `ℤ`-graded symbols. -/
def f1ZSub (P Q : F1ZSym) : F1ZSym :=
  fun d y p => P d y p - Q d y p

/-- Complex scalar multiple of a `ℤ`-graded symbol. -/
def f1ZSmul (c : ℂ) (P : F1ZSym) : F1ZSym :=
  fun d y p => c * P d y p

/-- Normal product of `ℤ`-graded symbols with upper order bounds `m` and `n`. -/
def f1ZProd (m n : ℤ) (P Q : F1ZSym) : F1ZSym :=
  f1OfDrop (m + n) (f1DropProd (f1ToDrop m P) (f1ToDrop n Q))

/-- Formal adjoint of a `ℤ`-graded symbol with upper order bound `m`. -/
def f1ZAdjoint (m : ℤ) (P : F1ZSym) : F1ZSym :=
  f1OfDrop m (f1DropAdjoint (f1ToDrop m P))

/-- Normal commutator `[P, Q] = P ∘ Q - Q ∘ P` for symbols of orders `≤ m, n`. -/
def f1ZComm (m n : ℤ) (P Q : F1ZSym) : F1ZSym :=
  f1ZSub (f1ZProd m n P Q) (f1ZProd n m Q P)

/-- Coordinate multiplication operator `y_i` (order `0`). -/
def f1ZCoordY (i : Fin 3) : F1ZSym :=
  f1OfDrop 0 (f1DropQ0 fun q => q.1 i)

/-- Coordinate derivative operator `∂_{y_i}` with symbol `p_i` (order `1`). -/
def f1ZCoordP (i : Fin 3) : F1ZSym :=
  f1OfDrop 1 (f1DropQ0 fun q => q.2 i)

/-! ### 4. Finite-Amplitude Operator Algebra over `A_N = JetAlgebra N` and Coherent Descent (Theorem F.1) -/

/-- `A_N`-valued `ℤ`-graded total symbol (`ℰ ⊗ A_N` with `A_N = JetAlgebra N`). -/
abbrev F1JetSym (N : ℕ) := ℤ → F1Coord → F1Coord → Amplitude.JetAlgebra N

/-- Extract the complex `ε^k`-coefficient symbol of an `A_N`-valued total symbol. -/
def f1JetCoeff (N k : ℕ) (P : F1JetSym N) : F1ZSym :=
  fun d y p => (Amplitude.coefficientPolynomial N (P d y p)).coeff k

/-- Assemble an `A_N`-valued total symbol from its `ε^0, ..., ε^N` complex coefficient symbols. -/
def f1JetOfCoeffs (N : ℕ) (c : ℕ → F1ZSym) : F1JetSym N :=
  fun d y p => ∑ k ∈ Finset.range (N + 1), (c k d y p) • (Amplitude.parameter N) ^ k

/-- Amplitude truncation `A_{N+1} → A_N` via the degree-`≤ N` polynomial representative. -/
def f1JetScalarTrunc (N : ℕ) (x : Amplitude.JetAlgebra (N + 1)) : Amplitude.JetAlgebra N :=
  ∑ k ∈ Finset.range (N + 1),
    ((Amplitude.coefficientPolynomial (N + 1) x).coeff k) • (Amplitude.parameter N) ^ k

/-- Amplitude truncation `ℰ ⊗ A_{N+1} → ℰ ⊗ A_N`. -/
def f1JetTrunc (N : ℕ) (P : F1JetSym (N + 1)) : F1JetSym N :=
  fun d y p => f1JetScalarTrunc N (P d y p)

/-- Pointwise agreement on `U` of `A_N`-valued symbols. -/
def f1JetEqOn (N : ℕ) (U : Set F1PhasePt) (P Q : F1JetSym N) : Prop :=
  ∀ d : ℤ, ∀ q ∈ U, P d q.1 q.2 = Q d q.1 q.2

/-- Order filtration `F_m ⊗ A_N` on `U`. -/
def f1JetInFiltration (N : ℕ) (m : ℤ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ d : ℤ, m < d → ∀ q ∈ U, P d q.1 q.2 = 0

/-- Membership in the amplitude ideal `ε (ℰ ⊗ A_N)` on `U` (vanishing `ε^0`-coefficient). -/
def f1JetInIdeal (N : ℕ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ d : ℤ, ∀ q ∈ U, f1JetCoeff N 0 P d q.1 q.2 = 0

/-- Unit `1` in `ℰ ⊗ A_N`. -/
def f1JetOne (N : ℕ) : F1JetSym N :=
  f1JetOfCoeffs N fun k => if k = 0 then f1ZOne else f1ZZero

/-- Addition in `ℰ ⊗ A_N`. -/
def f1JetAdd (N : ℕ) (P Q : F1JetSym N) : F1JetSym N :=
  fun d y p => P d y p + Q d y p

/-- Subtraction in `ℰ ⊗ A_N`. -/
def f1JetSub (N : ℕ) (P Q : F1JetSym N) : F1JetSym N :=
  fun d y p => P d y p - Q d y p

/-- Negation in `ℰ ⊗ A_N`. -/
def f1JetNeg (N : ℕ) (P : F1JetSym N) : F1JetSym N :=
  fun d y p => -P d y p

/-- Complex scalar multiplication in `ℰ ⊗ A_N`. -/
def f1JetSmul (N : ℕ) (c : ℂ) (P : F1JetSym N) : F1JetSym N :=
  fun d y p => c • P d y p

/-- `A_N`-bilinear normal symbol product for symbols with global order bounds `m` and `n`. -/
def f1JetProd (N : ℕ) (m n : ℤ) (P Q : F1JetSym N) : F1JetSym N :=
  f1JetOfCoeffs N fun k => fun d y p =>
    ∑ a ∈ Finset.range (k + 1),
      f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (k - a) Q) d y p

/-- `A_N`-linear formal complex-linear adjoint for a symbol of order `≤ m`. -/
def f1JetAdjoint (N : ℕ) (m : ℤ) (P : F1JetSym N) : F1JetSym N :=
  f1JetOfCoeffs N fun k => f1ZAdjoint m (f1JetCoeff N k P)

/-- `k`-th normal power `B^k` in `ℰ ⊗ A_N` for `B` of order `≤ m` (giving order `≤ k * m`). -/
def f1JetPow (N : ℕ) (m : ℤ) (B : F1JetSym N) : ℕ → F1JetSym N
  | 0 => f1JetOne N
  | k + 1 => f1JetProd N m (k * m) B (f1JetPow N m B k)

/-- Finite-polynomial exponential `U = exp(B) = ∑_{k=0}^N (k!)⁻¹ B^k` for `B ∈ ε F_1 ⊗ A_N`. -/
def f1JetExp (N : ℕ) (B : F1JetSym N) : F1JetSym N :=
  fun d y p =>
    ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ))⁻¹ • f1JetPow N 1 B k d y p

/-- Finite-polynomial logarithm `log(C) = ∑_{k=1}^N ((-1)^{k-1}/k) (C - 1)^k` for `C ∈ 1 + ε (F_m ⊗ A_N)`. -/
def f1JetLog (N : ℕ) (m : ℤ) (C : F1JetSym N) : F1JetSym N :=
  let D := f1JetSub N C (f1JetOne N)
  fun d y p =>
    ∑ k ∈ Finset.range N, (((-1 : ℂ) ^ k) / ((k + 1 : ℕ) : ℂ)) • f1JetPow N m D (k + 1) d y p

/-- Inner conjugation `Ad(U)(P) = U ∘ P ∘ Uinv` in `ℰ ⊗ A_N`. -/
def f1JetAd (N : ℕ) (mU mP : ℤ) (U Uinv P : F1JetSym N) : F1JetSym N :=
  f1JetProd N (mU + mP) mU (f1JetProd N mU mP U P) Uinv

/-- `A_N`-linear coefficientwise extension of a scalar operator map `φ0`. -/
def f1JetExtend (N : ℕ) (φ0 : F1ZSym → F1ZSym) (P : F1JetSym N) : F1JetSym N :=
  f1JetOfCoeffs N fun k => φ0 (f1JetCoeff N k P)

/-- Principal symbol `σ_m` of an `A_N`-valued symbol. -/
def f1JetPrincipal (N : ℕ) (m : ℤ) (P : F1JetSym N) : F1PhasePt → Amplitude.JetAlgebra N :=
  fun q => P m q.1 q.2

/-- Normalized order-zero unit predicate `C ∈ 1 + F_{-1} ⊗ A_N` on `U`. -/
def f1JetIsNormalizedUnit (N : ℕ) (U : Set F1PhasePt) (C : F1JetSym N) : Prop :=
  f1JetInFiltration N 0 U C ∧ ∀ q ∈ U, C 0 q.1 q.2 = 1

/-- Unitarity predicate `C^* ∘ C = 1` and `C ∘ C^* = 1` on `U`. -/
def f1JetIsUnitary (N : ℕ) (m : ℤ) (U : Set F1PhasePt) (C : F1JetSym N) : Prop :=
  f1JetEqOn N U (f1JetProd N m m (f1JetAdjoint N m C) C) (f1JetOne N) ∧
  f1JetEqOn N U (f1JetProd N m m C (f1JetAdjoint N m C)) (f1JetOne N)

/-- Iterated Poisson derivation `X_H^k(f)` on `A_N`-valued scalar functions `F1PhasePt → A_N`,
for a Hamiltonian `H` in `ε A_N`. -/
def f1JetPoissonStep (N : ℕ) (H f : F1PhasePt → Amplitude.JetAlgebra N) :
    F1PhasePt → Amplitude.JetAlgebra N :=
  fun q =>
    ∑ k ∈ Finset.range (N + 1),
      (∑ a ∈ Finset.range (k + 1),
        f1Poisson
          (fun w => (Amplitude.coefficientPolynomial N (H w)).coeff a)
          (fun w => (Amplitude.coefficientPolynomial N (f w)).coeff (k - a)) q) •
      (Amplitude.parameter N) ^ k

/-- Classical contact exponential action `exp(X_H)(f) = ∑_{k=0}^N (k!)⁻¹ X_H^k(f)` over `A_N`. -/
def f1JetClassicalExp (N : ℕ) (H f : F1PhasePt → Amplitude.JetAlgebra N) :
    F1PhasePt → Amplitude.JetAlgebra N :=
  fun q =>
    ∑ k ∈ Finset.range (N + 1),
      ((k.factorial : ℂ))⁻¹ • ((f1JetPoissonStep N H)^[k] f q)

/-- `A_N`-linear coefficientwise extension of a scalar symbol map `E0`. -/
def f1JetExtendScalar (N : ℕ) (E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (f : F1PhasePt → Amplitude.JetAlgebra N) : F1PhasePt → Amplitude.JetAlgebra N :=
  fun q =>
    ∑ k ∈ Finset.range (N + 1),
      (E0 (fun w => (Amplitude.coefficientPolynomial N (f w)).coeff k) q) •
        (Amplitude.parameter N) ^ k

/-- Homogeneous degree-one `A_N`-valued Hamiltonian `H = ∑_{k=1}^N ε^k t h_k` in `ε A_N`. -/
def f1JetHamOfLog (N : ℕ) (h : ℕ → P9Pt → ℂ) : F1PhasePt → Amplitude.JetAlgebra N :=
  fun q =>
    ∑ k ∈ Finset.range (N + 1),
      (if k = 0 then (0 : ℂ) else f1HomLift (h k) q) • (Amplitude.parameter N) ^ k

/-- Skew order-one operator generator `B = ∑_{k=1}^N ε^k B(t h_k) ∈ ε F_1 ⊗ A_N`. -/
def f1JetSkewOfLog (N : ℕ) (h : ℕ → P9Pt → ℂ) : F1JetSym N :=
  f1JetOfCoeffs N fun k =>
    if k = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (f1HomLift (h k)))

/-- Corrected finite-amplitude overlap map `φ_{ij} = Ad(exp B_{ij}) ∘ φ^0_{ij}` on `F_m ⊗ A_N`
(`eq:gg-op-finite-comparisons`). -/
def f1FiniteOverlapMap (N : ℕ) (φ0 : F1ZSym → F1ZSym) (B : F1JetSym N) (m : ℤ)
    (P : F1JetSym N) : F1JetSym N :=
  f1JetAd N N m (f1JetExp N B) (f1JetExp N (f1JetNeg N B)) (f1JetExtend N φ0 P)

/-- Corrected finite-amplitude triple associator `C_{ijk} = U_{ij} φ^0_{ij}(U_{jk}) U_{ik}^{-1}`
(`eq:gg-op-finite-comparisons`). -/
def f1FiniteTripleUnit (N : ℕ) (φ0_ij : F1ZSym → F1ZSym)
    (B_ij B_jk B_ik : F1JetSym N) : F1JetSym N :=
  f1JetProd N (2 * N) N
    (f1JetProd N N N (f1JetExp N B_ij) (f1JetExtend N φ0_ij (f1JetExp N B_jk)))
    (f1JetExp N (f1JetNeg N B_ik))

/-- Classical contact overlap action `E_{ij} = exp(X_{H_{ij}}) ∘ E^0_{ij}` over `A_N`. -/
def f1FiniteClassicalAction (N : ℕ) (E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (H : F1PhasePt → Amplitude.JetAlgebra N) (f : F1PhasePt → Amplitude.JetAlgebra N) :
    F1PhasePt → Amplitude.JetAlgebra N :=
  f1JetClassicalExp N H (f1JetExtendScalar N E0 f)

/-- Local filtered, adjoint-preserving microdifferential algebra morphism from conic open
domain `D_src` to `D_tgt`, inducing principal symbol map `E`. -/
def f1IsLocalOpMap (D_src D_tgt : Set F1PhasePt)
    (φ : F1ZSym → F1ZSym) (E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) : Prop :=
  (∀ P Q, f1ZEqOn D_src P Q → f1ZEqOn D_tgt (φ P) (φ Q)) ∧
  f1ZEqOn D_tgt (φ f1ZOne) f1ZOne ∧
  (∀ P Q, f1ZEqOn D_tgt (φ (f1ZAdd P Q)) (f1ZAdd (φ P) (φ Q))) ∧
  (∀ c P, f1ZEqOn D_tgt (φ (f1ZSmul c P)) (f1ZSmul c (φ P))) ∧
  (∀ m P, f1ZIsAnalytic m D_src P → f1ZIsAnalytic m D_tgt (φ P) ∧
    ∀ q ∈ D_tgt, f1Principal m (φ P) q = E (f1Principal m P) q) ∧
  (∀ m n P Q, f1ZIsAnalytic m D_src P → f1ZIsAnalytic n D_src Q →
    f1ZEqOn D_tgt (φ (f1ZProd m n P Q)) (f1ZProd m n (φ P) (φ Q))) ∧
  (∀ m P, f1ZIsAnalytic m D_src P →
    f1ZEqOn D_tgt (φ (f1ZAdjoint m P)) (f1ZAdjoint m (φ P)))

/-- Exact reference half-density operator atlas `(φ0, E0)` on conic open charts `U_i` and
pairwise/triple/quadruple overlaps `O i j`, `O3 i j k`, `O4 i j k l`. -/
def f1IsRefHalfDensityAtlas {ι : Type}
    (U : ι → Set F1PhasePt) (O : ι → ι → Set F1PhasePt)
    (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) : Prop :=
  (∀ i, IsOpen (U i) ∧ f1IsConic (U i)) ∧
  (∀ i j, IsOpen (O i j) ∧ f1IsConic (O i j) ∧ O i j ⊆ U i) ∧
  (∀ i j k, IsOpen (O3 i j k) ∧ f1IsConic (O3 i j k) ∧ O3 i j k ⊆ O i j ∧ O3 i j k ⊆ O i k) ∧
  (∀ i j k l, IsOpen (O4 i j k l) ∧ f1IsConic (O4 i j k l) ∧
    O4 i j k l ⊆ O3 i j k ∧ O4 i j k l ⊆ O3 i k l ∧ O4 i j k l ⊆ O3 i j l) ∧
  (∀ i j, f1IsLocalOpMap (U j) (O i j) (φ0 i j) (E0 i j)) ∧
  (∀ i j k, f1IsLocalOpMap (O j k) (O3 i j k) (φ0 i j) (E0 i j)) ∧
  (∀ i j k l, f1IsLocalOpMap (O3 j k l) (O4 i j k l) (φ0 i j) (E0 i j)) ∧
  (∀ i P, f1ZEqOn (O i i) (φ0 i i P) P) ∧
  (∀ i j k m P, f1ZIsAnalytic m (U k) P →
    f1ZEqOn (O3 i j k) (φ0 i j (φ0 j k P)) (φ0 i k P)) ∧
  (∀ i j k l m P, f1ZIsAnalytic m (O k l) P →
    f1ZEqOn (O4 i j k l) (φ0 i j (φ0 j k P)) (φ0 i k P)) ∧
  (∀ i j m P, f1ZIsAnalytic m (U i) P →
    f1ZEqOn (O i j) (φ0 i j (φ0 j i P)) P) ∧
  (∀ i j k m P, f1ZIsAnalytic m (O3 i j k) P →
    f1ZEqOn (O3 i j k) (φ0 i k (φ0 k i P)) P)

/-- Coherent finite-amplitude operator descent data `(φ, C)` over `A_N` (`eq:gg-op-coherence`),
where `φ i j m` acts on filtration piece `F_m ⊗ A_N` compatibly with filtration inclusions. -/
def f1IsFiniteCoherentDescent {ι : Type} (N : ℕ)
    (U : ι → Set F1PhasePt) (O : ι → ι → Set F1PhasePt)
    (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (φ : ι → ι → ℤ → F1JetSym N → F1JetSym N) (C : ι → ι → ι → F1JetSym N)
    (E : ι → ι → (F1PhasePt → Amplitude.JetAlgebra N) → (F1PhasePt → Amplitude.JetAlgebra N)) :
    Prop :=
  (∀ i j m m' P, m ≤ m' → (∀ k ≤ N, f1ZIsAnalytic m (U j) (f1JetCoeff N k P)) →
    f1JetEqOn N (O i j) (φ i j m' P) (φ i j m P)) ∧
  (∀ i j m P, (∀ k ≤ N, f1ZIsAnalytic m (U j) (f1JetCoeff N k P)) →
    f1JetInFiltration N m (O i j) (φ i j m P) ∧
    (∀ q ∈ O i j, f1JetPrincipal N m (φ i j m P) q = E i j (f1JetPrincipal N m P) q) ∧
    f1JetEqOn N (O i j) (φ i j m (f1JetAdjoint N m P)) (f1JetAdjoint N m (φ i j m P))) ∧
  (∀ i j m n P Q,
    (∀ k ≤ N, f1ZIsAnalytic m (U j) (f1JetCoeff N k P)) →
    (∀ k ≤ N, f1ZIsAnalytic n (U j) (f1JetCoeff N k Q)) →
    f1JetEqOn N (O i j) (φ i j (m + n) (f1JetProd N m n P Q))
      (f1JetProd N m n (φ i j m P) (φ i j n Q))) ∧
  (∀ i j k,
    f1JetIsNormalizedUnit N (O3 i j k) (C i j k) ∧
    f1JetIsUnitary N 0 (O3 i j k) (C i j k)) ∧
  (∀ i j k m P, (∀ r ≤ N, f1ZIsAnalytic m (U k) (f1JetCoeff N r P)) →
    f1JetEqOn N (O3 i j k) (φ i j m (φ j k m P))
      (f1JetAd N 0 m (C i j k) (f1JetAdjoint N 0 (C i j k)) (φ i k m P))) ∧
  (∀ i j k l,
    f1JetEqOn N (O4 i j k l)
      (f1JetProd N 0 0 (C i j k) (C i k l))
      (f1JetProd N 0 0 (φ i j 0 (C j k l)) (C i j l)))

/-! ### 5. First Negative-Order Unit Sheaf `𝒰₁`, Moyal Third-Order Bracket, and Unit Neutralization (§F.3) -/

/-- Membership in the first negative-order unit sheaf
`𝒰₁ = {1 + Ā : Ā ∈ F_{-1} / F_{-2}} ⊂ (F_0 / F_{-2})^\times` (`eq:gg-op-first-units`). -/
def f1FirstUnitClass (U : Set F1PhasePt) (P : F1ZSym) : Prop :=
  f1InFiltration 0 U P ∧ ∀ q ∈ U, P 0 q.1 q.2 = 1

/-- Congruence modulo `F_{-2}` on `F_0` over `U`. -/
def f1ModFNeg2 (U : Set F1PhasePt) (P Q : F1ZSym) : Prop :=
  (∀ q ∈ U, P 0 q.1 q.2 = Q 0 q.1 q.2) ∧ (∀ q ∈ U, P (-1) q.1 q.2 = Q (-1) q.1 q.2)

/-- Canonical representative `1 + a` in `𝒰₁` of a degree-`-1` symbol `a ∈ 𝓛^{-1}`. -/
def f1UnitOfNeg1 (a : F1PhasePt → ℂ) : F1ZSym :=
  fun d y p => if d = 0 then 1 else if d = -1 then a (y, p) else 0

/-- Canonical logarithm `𝒰₁ → 𝓛^{-1}`, extracting `σ_{-1}(P - 1)`. -/
def f1UnitLog (P : F1ZSym) : F1PhasePt → ℂ :=
  f1Principal (-1) P

/-- Homogeneous symplectization lift `(x, t) ↦ (Φ(x), c(x)⁻¹ t)` of a contact overlap `Φ`
with pullback multiplier `Φ^* α_i = c α_j`. -/
def f1ContactSymplect (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt) : F1PhasePt :=
  f1ContactToPhase (Φ (f1PhaseToContact q)) ((c (f1PhaseToContact q))⁻¹ * q.2 0)

/-- `n`-th power `Π^n(f, g)` of the canonical Poisson bidifferential `Π = ∑_i (∂_{p_i} ⊗ ∂_{y_i} - ∂_{y_i} ⊗ ∂_{p_i})`. -/
def f1PiPow : ℕ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ
  | 0, f, g => fun q => f q * g q
  | n + 1, f, g => fun q =>
      ∑ i : Fin 3,
        (f1PiPow n (f1DP i f) (f1DY i g) q - f1PiPow n (f1DY i f) (f1DP i g) q)

/-- Moyal third-order commutator bracket `Π³(H, K) / 24` (`eq:gg-op-moyal-defect`). -/
def f1Moyal3 (H K : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => ((24 : ℂ))⁻¹ * f1PiPow 3 H K q

/-- First Moyal witness symbol `H = -4 a³ p₁ / ζ` (`eq:gg-op-moyal-example`). -/
def f1MoyalWitnessH : F1PhasePt → ℂ :=
  fun q => -4 * (q.1 0) ^ 3 * q.2 1 / q.1 2

/-- Second Moyal witness symbol `K = -4 ζ (a p₀ + b p₁ + ζ p₂)³ / (p₀ p₁)` (`eq:gg-op-moyal-example`). -/
def f1MoyalWitnessK : F1PhasePt → ℂ :=
  f1NegExampleSym

/-- Čech 1-coboundary `(δ a)_{ijk} = act_{ij}(a_{jk}) - a_{ik} + a_{ij}` for a coefficient action `act`. -/
def f1CechDelta1 {ι : Type} (act : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (a : ι → ι → F1PhasePt → ℂ) (i j k : ι) : F1PhasePt → ℂ :=
  fun q => act i j (a j k) q - a i k q + a i j q

/-- Čech 2-coboundary `(δ c)_{ijkl} = act_{ij}(c_{jkl}) - c_{ikl} + c_{ijl} - c_{ijk}`. -/
def f1CechDelta2 {ι : Type} (act : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (c : ι → ι → ι → F1PhasePt → ℂ) (i j k l : ι) : F1PhasePt → ℂ :=
  fun q => act i j (c j k l) q - c i k l q + c i j l q - c i j k q

/-- Algebroid unit neutralization equation `g_{ij} φ_{ij}(g_{jk}) C_{ijk} = g_{ik}`
(`eq:gg-op-neutralization`) for normalized units `g_{ij} ∈ 1 + F_{-1}`. -/
def f1UnitNeutralizes {ι : Type}
    (O : ι → ι → Set F1PhasePt) (O3 : ι → ι → ι → Set F1PhasePt)
    (φ : ι → ι → F1ZSym → F1ZSym) (C : ι → ι → ι → F1ZSym) (g : ι → ι → F1ZSym) : Prop :=
  (∀ i j, f1FirstUnitClass (O i j) (g i j)) ∧
  ∀ i j k,
    f1ZEqOn (O3 i j k)
      (f1ZProd 0 0 (f1ZProd 0 0 (g i j) (φ i j (g j k))) (C i j k))
      (g i k)

/-! ### 6. Fixed-Object Structured Quantization (F.4) and Complete-Sky Cone `𝒬̂ = 𝒪(-1,-1)^\times` (F.5) -/

/-- Prefix table for the Euler inner-unit recursion `eq:gg-op-relative-inner-euler`:
`P_0 = 1`, `P_{-(r+1)} = -(1/(r+1)) [∑_i p_i (Δ_i ∘ P_{≤ r})]_{-(r+1)}` for `Δ_i ∈ F_{-2}`. -/
def f1EulerPrefix (Δ : Fin 3 → F1ZSym) : ℕ → F1DropSym
  | 0 => f1DropOne
  | r + 1 =>
      let prev := f1EulerPrefix Δ r
      fun k y p =>
        if k ≤ r then prev k y p
        else if k = r + 1 then
          -((r + 1 : ℂ))⁻¹ *
            ∑ i : Fin 3, p i * f1DropProd (f1ToDrop (-2) (Δ i)) prev r y p
        else 0

/-- Drop-indexed normalized unit constructed by the Euler recursion from `Δ_i = ψ(y_i) - y_i ∈ F_{-2}`. -/
def f1EulerInnerDrop (Δ : Fin 3 → F1ZSym) : F1DropSym :=
  fun k y p => f1EulerPrefix Δ k k y p

/-- `ℤ`-graded normalized inner unit `P ∈ 1 + F_{-1}` constructed by the Euler recursion. -/
def f1EulerInnerUnit (Δ : Fin 3 → F1ZSym) : F1ZSym :=
  f1OfDrop 0 (f1EulerInnerDrop Δ)

/-- Formal multiplicative inverse `Q = 1 + ∑_{k ≥ 1} (-1)^k (P - 1)^k` of a normalized
order-zero unit `P ∈ 1 + F_{-1}` (drop-`r` prefix, structurally recursive). -/
def f1NormUnitInvPrefix (P : F1DropSym) : ℕ → F1DropSym
  | 0 => f1DropOne
  | r + 1 =>
      let prev := f1NormUnitInvPrefix P r
      fun k y p =>
        if k ≤ r then prev k y p
        else if k = r + 1 then
          -(f1DropProd P prev (r + 1) y p)
        else 0

/-- Drop-indexed formal inverse `P^{-1} ∈ 1 + F_{-1}` of a normalized order-zero unit `P`. -/
def f1NormUnitInvDrop (P : F1DropSym) : F1DropSym :=
  fun k y p => f1NormUnitInvPrefix P k k y p

/-- `ℤ`-graded formal inverse `P^{-1} ∈ 1 + F_{-1}` of a normalized order-zero unit `P`. -/
def f1NormUnitInv (P : F1ZSym) : F1ZSym :=
  f1OfDrop 0 (f1NormUnitInvDrop (f1ToDrop 0 P))

/-- A structured local quantization automorphism `ψ` on a conic open set `U`:
retains the order filtration `F_m`, full graded-symbol identification `σ_m(ψ P) = σ_m(P)`,
algebra operations, locality, and complex-linear formal adjoint (with square and degree-zero
duality coherences). -/
def f1IsStructuredLocalAuto (U : Set F1PhasePt) (ψ : F1ZSym → F1ZSym) : Prop :=
  IsOpen U ∧ f1IsConic U ∧
  (∀ P Q, f1ZEqOn U P Q → f1ZEqOn U (ψ P) (ψ Q)) ∧
  f1ZEqOn U (ψ f1ZOne) f1ZOne ∧
  (∀ P Q, f1ZEqOn U (ψ (f1ZAdd P Q)) (f1ZAdd (ψ P) (ψ Q))) ∧
  (∀ c P, f1ZEqOn U (ψ (f1ZSmul c P)) (f1ZSmul c (ψ P))) ∧
  (∀ m P, f1ZIsFormalAnalytic m U P →
    f1ZIsFormalAnalytic m U (ψ P) ∧
    ∀ q ∈ U, f1Principal m (ψ P) q = f1Principal m P q) ∧
  (∀ m n P Q, f1ZIsFormalAnalytic m U P → f1ZIsFormalAnalytic n U Q →
    f1ZEqOn U (ψ (f1ZProd m n P Q)) (f1ZProd m n (ψ P) (ψ Q))) ∧
  (∀ m P, f1ZIsFormalAnalytic m U P →
    f1ZEqOn U (ψ (f1ZAdjoint m P)) (f1ZAdjoint m (ψ P)))

/-- Fixed-object structured quantization atlas predicate (§F.4), retaining order filtration,
full graded symbols, formal adjoint with square and degree-zero duality coherences, coherent
overlap maps `φ_{ij}`, unitary normalized triple associators `C_{ijk} ∈ 1 + F_{-1}`, and the
transported calibrated `𝒰₁`-torsor cochain `a_{ij}`. -/
def f1IsStructuredQuantization {ι : Type}
    (U : ι → Set F1PhasePt) (O : ι → ι → Set F1PhasePt)
    (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (φ : ι → ι → F1ZSym → F1ZSym) (C : ι → ι → ι → F1ZSym)
    (E : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) : Prop :=
  (∀ i, IsOpen (U i) ∧ f1IsConic (U i)) ∧
  (∀ i j, IsOpen (O i j) ∧ f1IsConic (O i j) ∧ O i j ⊆ U i) ∧
  (∀ i j k, IsOpen (O3 i j k) ∧ f1IsConic (O3 i j k) ∧ O3 i j k ⊆ O i j ∧ O3 i j k ⊆ O i k) ∧
  (∀ i j k l, IsOpen (O4 i j k l) ∧ f1IsConic (O4 i j k l) ∧
    O4 i j k l ⊆ O3 i j k ∧ O4 i j k l ⊆ O3 i k l ∧ O4 i j k l ⊆ O3 i j l) ∧
  (∀ i j, f1IsLocalOpMap (U j) (O i j) (φ i j) (E i j)) ∧
  (∀ i j k, f1IsLocalOpMap (O j k) (O3 i j k) (φ i j) (E i j)) ∧
  (∀ i j k l, f1IsLocalOpMap (O3 j k l) (O4 i j k l) (φ i j) (E i j)) ∧
  (∀ i j k,
    f1ZIsAnalytic 0 (O3 i j k) (C i j k) ∧
    f1FirstUnitClass (O3 i j k) (C i j k) ∧
    f1ZEqOn (O3 i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (C i j k)) (C i j k)) f1ZOne ∧
    f1ZEqOn (O3 i j k) (f1ZProd 0 0 (C i j k) (f1ZAdjoint 0 (C i j k))) f1ZOne) ∧
  (∀ i j k m P, f1ZIsAnalytic m (U k) P →
    f1ZEqOn (O3 i j k) (φ i j (φ j k P))
      (f1ZProd m 0 (f1ZProd 0 m (C i j k) (φ i k P)) (f1ZAdjoint 0 (C i j k)))) ∧
  (∀ i j k l,
    f1ZEqOn (O4 i j k l)
      (f1ZProd 0 0 (C i j k) (C i k l))
      (f1ZProd 0 0 (φ i j (C j k l)) (C i j l)))

/-- Ambient quadric coordinates `(a, b, c, d) ∈ ℂ⁴` for the Segre model of `𝒬̂ = 𝒪(-1,-1)^\times`. -/
abbrev F1QuadricPt := ℂ × ℂ × ℂ × ℂ

/-- Punctured symplectization cone `𝒬̂ = 𝒪(-1,-1)^\times = {(a,b,c,d) ∈ ℂ⁴ \ {0} : ad = bc}`
over the complete sky `Q = ℙ¹ × ℙ¹`. -/
def f1SkyConeSet : Set F1QuadricPt :=
  {x | x ≠ 0 ∧ x.1 * x.2.2.2 = x.2.1 * x.2.2.1}

/-- The distinguished nonvanishing coordinate slot on each of the four charts `P1P1Chart` of `𝒬̂`. -/
def f1SkyConeSlot (σ : P1P1Chart) (x : F1QuadricPt) : ℂ :=
  match σ with
  | (false, false) => x.1
  | (true, false) => x.2.2.1
  | (false, true) => x.2.1
  | (true, true) => x.2.2.2

/-- Open chart domain `U_σ = {x ∈ 𝒬̂ : slot_σ(x) ≠ 0}` of the 4-chart cover of `𝒬̂`. -/
def f1SkyConeChartDom (σ : P1P1Chart) : Set F1QuadricPt :=
  {x ∈ f1SkyConeSet | f1SkyConeSlot σ x ≠ 0}

/-- Chart map `U_σ → ℂ × ℂ × ℂ^×` sending a cone point to `(z₁, z₂, λ)`. -/
def f1SkyConeChartCoord (σ : P1P1Chart) (x : F1QuadricPt) : ℂ × ℂ × ℂ :=
  match σ with
  | (false, false) => (x.2.2.1 / x.1, x.2.1 / x.1, x.1)
  | (true, false) => (x.1 / x.2.2.1, x.2.2.2 / x.2.2.1, x.2.2.1)
  | (false, true) => (x.2.2.2 / x.2.1, x.1 / x.2.1, x.2.1)
  | (true, true) => (x.2.1 / x.2.2.2, x.2.2.1 / x.2.2.2, x.2.2.2)

/-- Inverse chart map `ℂ × ℂ × ℂ^× → U_σ ⊂ 𝒬̂`. -/
def f1SkyConeChartInv (σ : P1P1Chart) (w : ℂ × ℂ × ℂ) : F1QuadricPt :=
  match σ with
  | (false, false) => (w.2.2, w.2.1 * w.2.2, w.1 * w.2.2, w.1 * w.2.1 * w.2.2)
  | (true, false) => (w.1 * w.2.2, w.1 * w.2.1 * w.2.2, w.2.2, w.2.1 * w.2.2)
  | (false, true) => (w.2.1 * w.2.2, w.2.2, w.1 * w.2.1 * w.2.2, w.1 * w.2.2)
  | (true, true) => (w.1 * w.2.1 * w.2.2, w.1 * w.2.2, w.2.1 * w.2.2, w.2.2)

/-- Exact 4-chart transition `(z₁, z₂, λ) ↦ (z₁' , z₂', λ')` on `𝒬̂ = 𝒪(-1,-1)^\times`,
generated by `(z₁, z₂, λ) ↦ (z₁⁻¹, z₂, z₁ λ)` and `(z₁, z₂⁻¹, z₂ λ)`. -/
def f1SkyConeTrans (σ τ : P1P1Chart) (w : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (p1FactorCoord σ.1 τ.1 w.1,
    p1FactorCoord σ.2 τ.2 w.2.1,
    (if σ.1 = τ.1 then 1 else w.1) * (if σ.2 = τ.2 then 1 else w.2.1) * w.2.2)

/-- Slit plane `ℂ \ ℝ_{≤ 0}` (`s = false`) or `ℂ \ ℝ_{≥ 0}` (`s = true`), covering `ℂ \ {0}`
by two contractible simply-connected open sets. -/
def f1SlitPlane (s : Bool) : Set ℂ :=
  {z | if s then ¬ (z.im = 0 ∧ 0 ≤ z.re) else ¬ (z.im = 0 ∧ z.re ≤ 0)}

/-- Index of the 8-chart simply-connected slit cover of `𝒬̂`. -/
abbrev F1ConeCoverIdx := P1P1Chart × Bool

/-- Open chart of the 8-chart simply-connected slit cover of `𝒬̂`. -/
def f1SkyConeSlitDom (I : F1ConeCoverIdx) : Set F1QuadricPt :=
  {x ∈ f1SkyConeSet | f1SkyConeSlot I.1 x ∈ f1SlitPlane I.2}

/-- Local constancy of a function on a subset `S` of a metric space. -/
def f1LocallyConstantOn {X Y : Type} [PseudoMetricSpace X] (S : Set X) (f : X → Y) : Prop :=
  ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, dist y x < r → f y = f x

/-- Rank-1 local system on `𝒬̂` presented as a flat `ℂ^\times`-valued 1-cocycle on the
8-chart simply-connected slit cover `{f1SkyConeSlitDom I}`. -/
def f1IsConeLocalSystem (g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ) : Prop :=
  (∀ I J, f1LocallyConstantOn (f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J) (g I J)) ∧
  (∀ I J, ∀ x ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J, g I J x ≠ 0) ∧
  (∀ I, ∀ x ∈ f1SkyConeSlitDom I, g I I x = 1) ∧
  (∀ I J K, ∀ x ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J ∩ f1SkyConeSlitDom K,
    g I J x * g J K x = g I K x)

/-- Isomorphism `h : g₁ → g₂` of rank-1 local systems on `𝒬̂`. -/
def f1IsConeLocalSystemIso
    (g₁ g₂ : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (h : F1ConeCoverIdx → F1QuadricPt → ℂ) : Prop :=
  (∀ I, f1LocallyConstantOn (f1SkyConeSlitDom I) (h I)) ∧
  (∀ I, ∀ x ∈ f1SkyConeSlitDom I, h I x ≠ 0) ∧
  (∀ I J, ∀ x ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J,
    h I x * g₂ I J x = g₁ I J x * h J x)

/-- Trivial rank-1 local system on `𝒬̂`. -/
def f1TrivialConeLocalSystem : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
  fun _ _ _ => 1

/-- Calibrated base cone point `(1, 0, 0, 0) ∈ 𝒬̂`, corresponding to `(z₁, z₂, λ) = (0, 0, 1)`
in the marked chart `(false, false)`. -/
def f1CalibratedConePt : F1QuadricPt :=
  (1, 0, 0, 0)

/-- Framing condition at a calibrated cone lift `q₀ ∈ f1SkyConeSlitDom I₀` with nonzero fiber
vector `v₀ ≠ 0`: an automorphism `h` preserves the framed vector `v₀`. -/
def f1PreservesConeFrame (I₀ : F1ConeCoverIdx) (q₀ : F1QuadricPt) (v₀ : ℂ)
    (h : F1ConeCoverIdx → F1QuadricPt → ℂ) : Prop :=
  v₀ ≠ 0 ∧ h I₀ q₀ * v₀ = v₀

/-- Boundary map `π₂(Q) = ℤ² → π₁(ℂ^\times) = ℤ`, `(a, b) ↦ -a - b`, from the homotopy exact
sequence of `𝒬̂ = 𝒪(-1,-1)^\times → Q` (`eq:gg-op-sky-cone-homotopy`). -/
def f1SkyConeBoundary (p : ℤ × ℤ) : ℤ :=
  -p.1 - p.2

/-- Flat `ℂ^\times`-valued 1-cocycle on the 2-chart slit cover of `ℂ^\times` alone, with
prescribed monodromy `m ∈ ℂ^\times` (D'Agnolo–Schapira Example 6.5 contrast). -/
def f1PuncturedFiberCocycle (m : ℂ) (s t : Bool) (z : ℂ) : ℂ :=
  if s = t then 1
  else if s = false then (if 0 < z.im then m else 1)
  else (if 0 < z.im then m⁻¹ else 1)

/-- Trivializability of a flat `ℂ^\times`-valued 1-cocycle on the 2-chart slit cover of `ℂ^\times`. -/
def f1IsPuncturedFiberTrivial (g : Bool → Bool → ℂ → ℂ) : Prop :=
  ∃ h : Bool → ℂ → ℂ,
    (∀ s, f1LocallyConstantOn (f1SlitPlane s) (h s)) ∧
    (∀ s, ∀ z ∈ f1SlitPlane s, h s z ≠ 0) ∧
    (∀ s t, ∀ z ∈ f1SlitPlane s ∩ f1SlitPlane t, h s z = g s t z * h t z)

/-- Induced `𝒰₁`-torsor affine transition map `(x, τ) ↦ (Φ(x), c(x)⁻¹ τ + a(x))` on `P9Pt × ℂ`,
matching `p57AffineMap` from Proposition 5.7 (`eq:gg-op-affine-transport`). -/
def f1U1TorsorAffineMap (Φ : P9Pt → P9Pt) (c : P9Pt → ℂˣ) (a : P9Pt → ℂ) :
    P9Pt × ℂ → P9Pt × ℂ :=
  p57AffineMap Φ c a

/-- Contact-line restriction `𝓛|_Q = 𝒪(1, 1)` and marked half-canonical root `K_Q^{1/2} = 𝒪(-1, -1)`
pairing trivially to `𝒪(0, 0)` on the four-chart cover of `Q = ℙ¹ × ℙ¹`. -/
def f1IsSkyLineRootPair (l r : Bool → Bool → ℂ × ℂ → ℂ) : Prop :=
  IsP1P1Section 1 1 l ∧ IsP1P1Section (-1) (-1) r

end ProjectiveTwistorEinsteinGerms.Cards
