module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

/-!
# Relative Simple Operator Modules on Complete Skies (`D_g_1_relative_sky_modules_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) formalizing
all shared interfaces for Appendix G.1–G.4 and Proposition 9.8 (Paper v1.1, manuscript
lines 1945–1954 and 4220–4451), built directly on `D_f_1_microdiff_algebra_v1` and cleanly
parameterized for downstream reuse by Theorem G.5, Proposition 9.9, Definition H.1,
Theorem H.4, and Theorem 9.10:

1. **Contact coordinates and standard local order-zero module `ℳ_0` (G.1)**:
   Coordinates `(z, q¹, q²; t, ξ₁, ξ₂)` aligned with `y = (z, q¹, q²)` and `p = (t, ξ₁, ξ₂)`
   (`θ_i = ξ_i / t`), reference Legendrian `Λ_0 = {z = ξ = 0}`, standard operator presentation
   `P_0 = z D_z + ½`, `D_{q¹}`, `D_{q²}` (`eq:gg-module-standard-presentation`), Weyl action
   `D_z = t`, `D_{q^i} = ∂_{q^i}`, `Z = -∂_t + 1/(2t)` (`eq:gg-module-standard-action`),
   analytic normal forms `f(q, t) u_0` with Gevrey-1 factorial bounds, falling-factorial Ore
   coefficients `c_{h,s} = (-1)^h (s - ½)_{\underline h}` (`eq:gg-module-ore-division`),
   explicit analytic division quotients `(Q_0, Q_1, Q_2)` (`eq:gg-module-finite-taylor-division`)
   and normal-form remainder, full analytic operator action, and order-zero half-form
   `ρ_0 = √(dq¹ dq² dt/t)` (`eq:gg-module-order-zero-half-form`).
2. **Actual analytic tangent transport (G.2)**:
   Tangent skew order-1 operators `B(a, μ)` vanishing on `Λ_0`, leading half-form Lie transport
   `L_0 = v^i ∂_{q^i} - b t ∂_t + ½ div_q v` (`eq:gg-module-leading-lie-transport`), tangent
   cone half-form pullback `U_a`, interaction-picture positive-drop recursion `V_a`, full
   filtered module evolution `S_a` solving `S' = B S, S_0 = 1`, explicit reverse inverse
   `S_a^{-1}`, and finite parameter-jet agreement.
3. **Moving sky families, graph flattening, relative half-canonical root, and exact
   associator-compatible descent (G.3)**:
   Submersion canonical-line comparison `K_{F/B} ≃ K_{F/S} ⊗ p^* K_{S/B}`
   (`eq:gg-module-relative-canonical-base`), relative half-canonical root `R^2 = K_{F/S}` with
   retained base-line factor, cone half-form radial-frame invariance, moving-sky graphs
   `z = f_s(q)` and graph flatteners `L_i`, tangent flattened generator
   `B^{flat}_{ij} = A_i + L_i(B_{ij}) - ψ_{ij}(A_j)` (`eq:gg-module-actual-flat-generator`),
   semilinear intertwiners, projective half-form symbol normalization `e_{ij}/s_{ij}`
   (`eq:gg-module-symbol-normalization`), associator-compatible triple law
   `τ_{ij} τ_{jk} = C_{ijk} τ_{ik}` (`eq:gg-module-actual-triple`), generator law
   `φ_{ij}(b_{jk}) b_{ij} u_i = C_{ijk} b_{ik} u_i` (`eq:gg-module-generator-triple`),
   and order-zero lattices `ℰ_i(0) u_i`.
4. **Whole-parameter framing on the complete-sky cone `𝒬̂ = 𝒪(-1,-1)^\times` (G.4)**:
   Holomorphic families of flat rank-1 local systems on the 8-chart slit cover of `𝒬̂`,
   whole-parameter calibrated cone sections `σ : S → 𝒬̂` with nonzero holomorphic vector
   sections, framed isomorphism preservation, and single-point framing contrast.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-! ### 1. Contact Coordinates, Reference Legendrian `Λ_0`, and Standard Presentation `ℳ_0` (G.1) -/

/-- Legendrian base coordinates `q = (q¹, q²) ∈ ℂ²`. -/
abbrev G1Q := Fin 2 → ℂ

/-- Punctured cone coordinates `(q, t) ∈ ℂ² × ℂ` along the reference Legendrian `Λ_0` (`t ≠ 0`). -/
abbrev G1ModPt := G1Q × ℂ

/-- Assemble a phase-space point `(y, p) = ((z, q¹, q²), (t, ξ₁, ξ₂)) ∈ F1PhasePt`. -/
def g1PhaseOf (z : ℂ) (q : G1Q) (t : ℂ) (ξ : G1Q) : F1PhasePt :=
  (![z, q 0, q 1], ![t, ξ 0, ξ 1])

/-- Extract the Legendrian base coordinate `q = (q¹, q²)` from a phase-space point. -/
def g1BaseQ (pt : F1PhasePt) : G1Q :=
  ![pt.1 1, pt.1 2]

/-- Extract the inhomogeneous slopes `θ = (ξ₁ / t, ξ₂ / t)` on `t ≠ 0`. -/
def g1Theta (pt : F1PhasePt) : G1Q :=
  ![pt.2 1 / pt.2 0, pt.2 2 / pt.2 0]

/-- Embed `(q, t) ∈ G1ModPt` into the reference Legendrian `Λ_0 = {z = ξ = 0}`. -/
def g1EmbedLambda0 (qt : G1ModPt) : F1PhasePt :=
  (![0, qt.1 0, qt.1 1], ![qt.2, 0, 0])

/-- Reference Legendrian cone `Λ_0 = {(z, q; t, ξ) : z = ξ₁ = ξ₂ = 0, t ≠ 0}`. -/
def g1Lambda0Set : Set F1PhasePt :=
  {pt | pt.1 0 = 0 ∧ pt.2 1 = 0 ∧ pt.2 2 = 0 ∧ pt.2 0 ≠ 0}

/-- Conic coordinate tube around `Λ_0|_V`: `t ≠ 0`, `q ∈ V`, `‖z‖ < rZ`, `‖ξ_i / t‖ < rTheta`. -/
def g1Tube (V : Set G1Q) (rZ rTheta : ℝ) : Set F1PhasePt :=
  {pt | pt.2 0 ≠ 0 ∧ g1BaseQ pt ∈ V ∧ ‖pt.1 0‖ < rZ ∧
    ‖pt.2 1 / pt.2 0‖ < rTheta ∧ ‖pt.2 2 / pt.2 0‖ < rTheta}

/-- Punctured cone domain `V × ℂ^×` on `Λ_0`. -/
def g1ConeDom (V : Set G1Q) : Set G1ModPt :=
  {qt | qt.1 ∈ V ∧ qt.2 ≠ 0}

/-- Conicity of a subset `W ⊆ G1ModPt` under nonzero scaling of `t`. -/
def g1ModIsConic (W : Set G1ModPt) : Prop :=
  ∀ qt ∈ W, ∀ c : ℂ, c ≠ 0 → (qt.1, c * qt.2) ∈ W

/-- Homogeneity of integer degree `d` in `t` on `W ⊆ G1ModPt`. -/
def g1ModIsHomog (d : ℤ) (W : Set G1ModPt) (f : G1ModPt → ℂ) : Prop :=
  ∀ qt ∈ W, ∀ c : ℂ, c ≠ 0 → f (qt.1, c * qt.2) = c ^ d * f qt

/-- Coordinate operator `z = y₀` of order `0`. -/
def g1OpZ : F1ZSym :=
  f1ZCoordY 0

/-- Derivative operator `D_z` (symbol `t = p₀`) of order `1`. -/
def g1OpDz : F1ZSym :=
  f1ZCoordP 0

/-- Derivative operator `D_{q^i}` (symbol `ξ_i = p_{i+1}`) of order `1`. -/
def g1OpDq (i : Fin 2) : F1ZSym :=
  f1ZCoordP i.succ

/-- Standard order-zero defining operator `P_0 = z D_z + ½` (`eq:gg-module-standard-presentation`). -/
def g1OpP0 : F1ZSym :=
  f1ZAdd (f1ZProd 0 1 g1OpZ g1OpDz) (f1ZSmul (1 / 2 : ℂ) f1ZOne)

/-- Partial derivative `∂_{q^i}` on `G1ModPt`. -/
def g1ModDq (i : Fin 2) (f : G1ModPt → ℂ) : G1ModPt → ℂ :=
  fun qt => fderiv ℂ f qt (Pi.single i 1, 0)

/-- Partial derivative `∂_t` on `G1ModPt`. -/
def g1ModDt (f : G1ModPt → ℂ) : G1ModPt → ℂ :=
  fun qt => fderiv ℂ f qt (0, 1)

/-- Iterated `q`-multiindex partial derivative `∂_{q¹}^{β₀} ∂_{q²}^{β₁}` on `G1ModPt`. -/
def g1ModIterQ (β : Fin 2 → ℕ) (f : G1ModPt → ℂ) : G1ModPt → ℂ :=
  (g1ModDq 1)^[β 1] ((g1ModDq 0)^[β 0] f)

/-- Iterated `t`-derivative `∂_t^a` on `G1ModPt`. -/
def g1ModIterT (a : ℕ) (f : G1ModPt → ℂ) : G1ModPt → ℂ :=
  g1ModDt^[a] f

/-- Standard Weyl action of `D_z = t` (`eq:gg-module-standard-action`). -/
def g1WeylDz (f : G1ModPt → ℂ) : G1ModPt → ℂ :=
  fun qt => qt.2 * f qt

/-- Standard Weyl action of `D_{q^i} = ∂_{q^i}` (`eq:gg-module-standard-action`). -/
def g1WeylDq (i : Fin 2) (f : G1ModPt → ℂ) : G1ModPt → ℂ :=
  g1ModDq i f

/-- Standard Weyl action of `z = Z = -∂_t + 1 / (2 t)` (`eq:gg-module-standard-action`). -/
def g1WeylZ (f : G1ModPt → ℂ) : G1ModPt → ℂ :=
  fun qt => -g1ModDt f qt + (1 / (2 * qt.2)) * f qt

/-- Standard Weyl action of `P_0 = Z t + ½` on functions on `Λ_0`. -/
def g1WeylP0 (f : G1ModPt → ℂ) : G1ModPt → ℂ :=
  fun qt => g1WeylZ (g1WeylDz f) qt + (1 / 2 : ℂ) * f qt

/-! ### 2. Analytic Normal Forms, Falling Factorials, Analytic Division, and Full Action (G.1) -/

/-- Drop-indexed normal form `r ↦ f_r(q, t)` representing `∑_{r ≥ 0} f_r(q, t) u_0`. -/
abbrev G1ModForm := ℕ → G1Q → ℂ → ℂ

/-- Uncurried `r`-th drop piece `qt ↦ f r qt.1 qt.2` of a normal form. -/
def g1ModPiece (f : G1ModForm) (r : ℕ) : G1ModPt → ℂ :=
  fun qt => f r qt.1 qt.2

/-- Pointwise agreement of normal forms on `W ⊆ G1ModPt`. -/
def g1ModEqOn (W : Set G1ModPt) (f g : G1ModForm) : Prop :=
  ∀ r : ℕ, ∀ qt ∈ W, f r qt.1 qt.2 = g r qt.1 qt.2

/-- Zero normal form `0`. -/
def g1ModZero : G1ModForm :=
  fun _ _ _ => 0

/-- Standard order-zero generator `u_0` (`f_0 = 1`, `f_{r ≥ 1} = 0`). -/
def g1ModGen : G1ModForm :=
  fun r _ _ => if r = 0 then 1 else 0

/-- Pointwise sum of normal forms. -/
def g1ModAdd (f g : G1ModForm) : G1ModForm :=
  fun r q t => f r q t + g r q t

/-- Scalar multiple of a normal form. -/
def g1ModSmul (c : ℂ) (f : G1ModForm) : G1ModForm :=
  fun r q t => c * f r q t

/-- Drop shift `(f ↦ r ↦ f (r + 1))` for order-preserving operators whose leading drop vanishes. -/
def g1ShiftDrop (f : G1ModForm) : G1ModForm :=
  fun r q t => f (r + 1) q t

/-- Gevrey-1 factorial bound `‖f_r(q, t)‖ ≤ M * A^r * r!` on a compact set `K ⊆ G1ModPt`. -/
def g1ModHasGevrey (K : Set G1ModPt) (f : G1ModForm) (M A : ℝ) : Prop :=
  0 ≤ M ∧ 0 < A ∧ ∀ r : ℕ, ∀ qt ∈ K, ‖f r qt.1 qt.2‖ ≤ M * A ^ r * (r.factorial : ℝ)

/-- Uniform Gevrey-1 factorial bound across a parameter set `S`. -/
def g1ModHasUniformGevrey {ι : Type} (S : Set ι) (K : Set G1ModPt)
    (f : ι → G1ModForm) (M A : ℝ) : Prop :=
  0 ≤ M ∧ 0 < A ∧ ∀ μ ∈ S, g1ModHasGevrey K (f μ) M A

/-- Analytic normal form of order `d` on a conic open subset `W ⊆ G1ModPt` (`t ≠ 0`):
each piece `f_r` is holomorphic and homogeneous of degree `d - r` in `t`, with Gevrey-1
factorial bounds on every compact subset `K ⊆ W`. -/
def g1ModIsAnalytic (d : ℤ) (W : Set G1ModPt) (f : G1ModForm) : Prop :=
  IsOpen W ∧ g1ModIsConic W ∧ (∀ qt ∈ W, qt.2 ≠ 0) ∧
  (∀ r : ℕ, AnalyticOnNhd ℂ (g1ModPiece f r) W ∧ g1ModIsHomog (d - r) W (g1ModPiece f r)) ∧
  ∀ K : Set G1ModPt, IsCompact K → K ⊆ W → ∃ M A : ℝ, g1ModHasGevrey K f M A

/-- Complex falling factorial `(x)_{\underline h} = ∏_{k=0}^{h-1} (x - k)`. -/
def g1FallingFact (x : ℂ) : ℕ → ℂ
  | 0 => 1
  | h + 1 => g1FallingFact x h * (x - (h : ℂ))

/-- Ore division coefficient `c_{h, s} = (-1)^h (s - ½)_{\underline h}` (`eq:gg-module-ore-division`). -/
def g1OreCoeff (h : ℕ) (s : ℤ) : ℂ :=
  (-1 : ℂ) ^ h * g1FallingFact ((s : ℂ) - 1 / 2) h

/-- Transverse `(z, θ)`-Taylor coefficient `a_{l, h, β}(q)` at `(z = 0, t = 1, ξ = 0)`
for an order-`m` symbol `P` (`eq:gg-module-symbol-taylor`). -/
def g1SymTaylorCoeff (m : ℤ) (P : F1ZSym) (l h : ℕ) (β : Fin 2 → ℕ) (q : G1Q) : ℂ :=
  ((h.factorial * (β 0).factorial * (β 1).factorial : ℂ))⁻¹ *
    ((f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece P (m - (l : ℤ))))))
      (![0, q 0, q 1], ![1, 0, 0])

/-- Full analytic operator action `P · f` of an order-`m` symbol `P : F1ZSym` on a normal form
`f : G1ModForm` (`eq:gg-module-z-action`), producing an order-`(m + d)` normal form. -/
def g1Act (m : ℤ) (P : F1ZSym) (f : G1ModForm) : G1ModForm :=
  fun r q t =>
    ∑ r0 ∈ Finset.range (r + 1),
      ∑ l ∈ Finset.range (r + 1 - r0),
        ∑ h ∈ Finset.range (r + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + 1 - r0 - l - h),
            let b1 : ℕ := r - r0 - l - h - b0
            let β : Fin 2 → ℕ := ![b0, b1]
            let s : ℤ := m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
            g1SymTaylorCoeff m P l h β q *
              (g1WeylZ^[h] (fun qt => qt.2 ^ s * g1ModIterQ β (g1ModPiece f r0) qt)) (q, t)

/-- Order-preserving action `f ↦ (B · f)_{r + 1}` of a tangent order-1 symbol `B`
whose principal symbol vanishes on `Λ_0`. -/
def g1TangentAct (B : F1ZSym) (f : G1ModForm) : G1ModForm :=
  g1ShiftDrop (g1Act 1 B f)

/-- Rightmost-`D_{q^i}` analytic division quotient `Q_{i+1}` (`i : Fin 2`) via finite Taylor
integral division (`eq:gg-module-finite-taylor-division`). -/
def g1DivQTheta (m : ℤ) (P : F1ZSym) (i : Fin 2) : F1ZSym :=
  f1OfDrop (m - 1) fun l y p =>
    (p 0) ^ (m - 1 - (l : ℤ)) *
      ∫ a in (0 : ℝ)..1,
        f1DP i.succ (f1ZPiece P (m - (l : ℤ)))
          (y, ![1, (a : ℂ) * (p 1 / p 0), (a : ℂ) * (p 2 / p 0)])

/-- Integral Taylor remainder quotient `(g(z) - ∑_{h=0}^v (h!)⁻¹ g^{(h)}(0) z^h) / z^{v+1}`
along the `z`-coordinate at `(t = 1, ξ = 0)`. -/
def g1TaylorRemQuot (v : ℕ) (g : F1PhasePt → ℂ) (y : F1Coord) : ℂ :=
  ((v.factorial : ℂ))⁻¹ *
    ∫ u in (0 : ℝ)..1,
      ((1 - u : ℝ) : ℂ) ^ v *
        ((f1DY 0)^[v + 1] g) (![(u : ℂ) * y 0, y 1, y 2], ![1, 0, 0])

/-- Rightmost-`P_0` analytic division quotient `Q_0` via Ore falling-factorial division
(`eq:gg-module-ore-division`). -/
def g1DivQP0 (m : ℤ) (P : F1ZSym) : F1ZSym :=
  f1OfDrop (m - 1) fun r y p =>
    (p 0) ^ (m - 1 - (r : ℤ)) *
      ∑ l ∈ Finset.range (r + 1),
        g1OreCoeff (r - l) (m - (l : ℤ)) *
          g1TaylorRemQuot (r - l) (f1ZPiece P (m - (l : ℤ))) y

/-- Analytic normal-form remainder `f(q, t)` of `P` modulo `ℰ P_0 + ℰ D_{q¹} + ℰ D_{q²}`. -/
def g1DivRemForm (m : ℤ) (P : F1ZSym) : G1ModForm :=
  fun r q t =>
    t ^ (m - (r : ℤ)) *
      ∑ l ∈ Finset.range (r + 1),
        g1OreCoeff (r - l) (m - (l : ℤ)) *
          g1SymTaylorCoeff m P l (r - l) ![0, 0] q

/-- Embed a normal form `f(q, t)` of order `m` as a `(z, ξ)`-independent symbol `f(q, D_z)`. -/
def g1FormToSym (m : ℤ) (f : G1ModForm) : F1ZSym :=
  f1OfDrop m fun r y p => f r ![y 1, y 2] (p 0)

/-- Divergence of a vector field `v^i ∂_{q^i} + w ∂_t` with respect to the cone volume form
`ω_0 = dq¹ ∧ dq² ∧ dt/t` (`eq:gg-module-order-zero-half-form`). -/
def g1VolDiv (v : G1ModPt → G1Q) (w : G1ModPt → ℂ) (qt : G1ModPt) : ℂ :=
  g1ModDq 0 (fun x => v x 0) qt + g1ModDq 1 (fun x => v x 1) qt +
    g1ModDt w qt - w qt / qt.2

/-- Half-form Lie derivative of `v^i ∂_{q^i} + w ∂_t` on `f ρ_0` with
`ρ_0 = √(dq¹ dq² dt/t)` (`eq:gg-module-order-zero-half-form`). -/
def g1HalfFormLie (v : G1ModPt → G1Q) (w : G1ModPt → ℂ) (f : G1ModPt → ℂ) (qt : G1ModPt) : ℂ :=
  v qt 0 * g1ModDq 0 f qt + v qt 1 * g1ModDq 1 f qt + w qt * g1ModDt f qt +
    (1 / 2 : ℂ) * g1VolDiv v w qt * f qt

/-- `ℰ`-linear endomorphism predicate on the local module `ℳ_0` over `(U, W)`. -/
def g1IsModEndOn (U : Set F1PhasePt) (W : Set G1ModPt) (T : G1ModForm → G1ModForm) : Prop :=
  (∀ f g, g1ModEqOn W f g → g1ModEqOn W (T f) (T g)) ∧
  (∀ f g, g1ModEqOn W (T (g1ModAdd f g)) (g1ModAdd (T f) (T g))) ∧
  (∀ c f, g1ModEqOn W (T (g1ModSmul c f)) (g1ModSmul c (T f))) ∧
  (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (T f)) ∧
  (∀ m d P f, f1ZIsAnalytic m U P → g1ModIsAnalytic d W f →
    g1ModEqOn W (T (g1Act m P f)) (g1Act m P (T f)))

/-! ### 3. Tangent Skew Order-1 Transport and Interaction-Picture Evolution (G.2) -/

/-- Transverse `z`-linear coefficient `b(q) = ∂_z H|_{Λ_0}` of an order-1 symbol `B`. -/
def g2CoeffB (B : F1ZSym) (q : G1Q) : ℂ :=
  g1SymTaylorCoeff 1 B 0 1 ![0, 0] q

/-- Transverse `ξ_i`-linear coefficient `v^i(q) = ∂_{ξ_i} H|_{Λ_0}` of an order-1 symbol `B`. -/
def g2CoeffV (B : F1ZSym) (i : Fin 2) (q : G1Q) : ℂ :=
  g1SymTaylorCoeff 1 B 0 0 (Pi.single i 1) q

/-- Base divergence `div_q v = ∂_{q¹} v¹ + ∂_{q²} v²` on `Λ_0`. -/
def g2DivV (B : F1ZSym) (q : G1Q) : ℂ :=
  g1ModDq 0 (fun qt => g2CoeffV B 0 qt.1) (q, 1) +
    g1ModDq 1 (fun qt => g2CoeffV B 1 qt.1) (q, 1)

/-- Leading zero-drop half-form Lie transport operator
`L_0 = v^i ∂_{q^i} - b t ∂_t + ½ div_q v` (`eq:gg-module-leading-lie-transport`). -/
def g2LeadingL0 (B : F1ZSym) (f : G1ModPt → ℂ) (qt : G1ModPt) : ℂ :=
  g2CoeffV B 0 qt.1 * g1ModDq 0 f qt + g2CoeffV B 1 qt.1 * g1ModDq 1 f qt -
    g2CoeffB B qt.1 * qt.2 * g1ModDt f qt + (1 / 2 : ℂ) * g2DivV B qt.1 * f qt

/-- Tangent skew-adjoint order-1 operator predicate: analytic of order `1`, skew-adjoint
`B^* = -B`, and principal symbol vanishing on `Λ_0`. -/
def g2IsTangentSkewOp (U : Set F1PhasePt) (B : F1ZSym) : Prop :=
  f1ZIsAnalytic 1 U B ∧
  f1ZEqOn U (f1ZAdjoint 1 B) (f1ZSmul (-1) B) ∧
  ∀ pt ∈ U ∩ g1Lambda0Set, f1Principal 1 B pt = 0

/-- Half-form pullback `(U f)(q, t) = J(q) f(χ(q), λ(q) t)` along a tangent cone map. -/
def g2HalfFormPull (χ : G1Q → G1Q) (lam J : G1Q → ℂ) (f : G1ModPt → ℂ) : G1ModPt → ℂ :=
  fun qt => J qt.1 * f (χ qt.1, lam qt.1 * qt.2)

/-- Inverse half-form pullback `(U^{-1} g)(q, t) = J(χ^{-1}(q))^{-1} g(χ^{-1}(q), λ(χ^{-1}(q))^{-1} t)`. -/
def g2HalfFormPullInv (χInv : G1Q → G1Q) (lam J : G1Q → ℂ) (f : G1ModPt → ℂ) : G1ModPt → ℂ :=
  fun qt => (J (χInv qt.1))⁻¹ * f (χInv qt.1, (lam (χInv qt.1))⁻¹ * qt.2)

/-- `2 × 2` Jacobian matrix `∂χ / ∂q` of a map `χ : G1Q → G1Q`. -/
def g2JacQ (χ : G1Q → G1Q) (q : G1Q) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => fderiv ℂ (fun x => χ x i) q (Pi.single j 1)

/-- Holomorphic tangent cone flow `(χ_a, χInv_a, λ_a, J_a)` for a family `B(a)` on nested open
tubes `V_0 ⊆ V_1 ⊆ V_2 ⊆ V_B` over a star-shaped open time disk `D_a` containing `0`. -/
def g2IsTangentConeFlow (D_a : Set ℂ) (V_0 V_1 V_2 V_B : Set G1Q)
    (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ) : Prop :=
  IsOpen D_a ∧ (0 : ℂ) ∈ D_a ∧ (∀ a ∈ D_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_a) ∧
  IsOpen V_0 ∧ IsOpen V_1 ∧ IsOpen V_2 ∧ IsOpen V_B ∧
  V_0 ⊆ V_1 ∧ V_1 ⊆ V_2 ∧ V_2 ⊆ V_B ∧
  (∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χ aq.1 aq.2 i) (D_a ×ˢ V_B)) ∧
  (∀ i : Fin 2, AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => χInv aq.1 aq.2 i) (D_a ×ˢ V_B)) ∧
  AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => lam aq.1 aq.2) (D_a ×ˢ V_B) ∧
  AnalyticOnNhd ℂ (fun aq : ℂ × G1Q => J aq.1 aq.2) (D_a ×ˢ V_B) ∧
  (∀ a ∈ D_a, ∀ q ∈ V_0, χ a q ∈ V_1 ∧ χInv a q ∈ V_1) ∧
  (∀ a ∈ D_a, ∀ q ∈ V_1, χ a q ∈ V_2 ∧ χInv a q ∈ V_2) ∧
  (∀ a ∈ D_a, ∀ q ∈ V_2, χ a q ∈ V_B ∧ χInv a q ∈ V_B ∧
    χInv a (χ a q) = q ∧ χ a (χInv a q) = q) ∧
  (∀ a ∈ D_a, ∀ q ∈ V_B, lam a q ≠ 0 ∧ J a q ≠ 0 ∧ (J a q) ^ 2 = (g2JacQ (χ a) q).det) ∧
  (∀ q ∈ V_B, χ 0 q = q ∧ lam 0 q = 1 ∧ J 0 q = 1) ∧
  (∀ a ∈ D_a, ∀ q ∈ V_B,
    (∀ k : Fin 2,
      deriv (fun u => χ u q k) a =
        g2CoeffV (B a) 0 q * fderiv ℂ (fun x => χ a x k) q (Pi.single 0 1) +
        g2CoeffV (B a) 1 q * fderiv ℂ (fun x => χ a x k) q (Pi.single 1 1)) ∧
    deriv (fun u => lam u q) a =
      g2CoeffV (B a) 0 q * fderiv ℂ (lam a) q (Pi.single 0 1) +
      g2CoeffV (B a) 1 q * fderiv ℂ (lam a) q (Pi.single 1 1) -
      g2CoeffB (B a) q * lam a q ∧
    deriv (fun u => J u q) a =
      g2CoeffV (B a) 0 q * fderiv ℂ (J a) q (Pi.single 0 1) +
      g2CoeffV (B a) 1 q * fderiv ℂ (J a) q (Pi.single 1 1) +
      (1 / 2 : ℂ) * g2DivV (B a) q * J a q)

/-- Exact positive-drop component `B^{(Δ)}` (`Δ ≥ 1`, summing `l + h + |β| = Δ + 1`) of a
tangent order-1 operator `B` acting on a single normal-form piece. -/
def g2HigherDropOp (B : F1ZSym) (Δ : ℕ) (g : G1ModPt → ℂ) : G1ModPt → ℂ :=
  fun qt =>
    ∑ l ∈ Finset.range (Δ + 2),
      ∑ h ∈ Finset.range (Δ + 2 - l),
        ∑ b0 ∈ Finset.range (Δ + 2 - l - h),
          let b1 : ℕ := Δ + 1 - l - h - b0
          let β : Fin 2 → ℕ := ![b0, b1]
          let s : ℤ := 1 - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
          g1SymTaylorCoeff 1 B l h β qt.1 *
            (g1WeylZ^[h] (fun x => x.2 ^ s * g1ModIterQ β g x)) qt

/-- Structurally recursive prefix table for the interaction-picture positive-drop evolution `V_a`
solving `∂_a V_a(m)_r = ∑_{Δ = 1}^r U_a^{-1} B^{(Δ)}(a) U_a V_a(m)_{r - Δ}`, `V_0(m) = m`. -/
def g2InteractionPrefix (B : ℂ → F1ZSym)
    (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
    (m : G1ModForm) : ℕ → ℕ → ℂ → G1ModPt → ℂ
  | 0 => fun k _ qt => if k = 0 then m 0 qt.1 qt.2 else 0
  | r + 1 =>
      let prev := g2InteractionPrefix B χ χInv lam J m r
      fun k a qt =>
        if k ≤ r then prev k a qt
        else if k = r + 1 then
          m (r + 1) qt.1 qt.2 +
            ∫ s in (0 : ℝ)..1,
              a * ∑ d ∈ Finset.range (r + 1),
                g2HalfFormPullInv (χInv ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
                  (g2HigherDropOp (B ((s : ℂ) * a)) (d + 1)
                    (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
                      (prev (r - d) ((s : ℂ) * a)))) qt
        else 0

/-- Interaction-picture filtered module evolution `V_a(m)`. -/
def g2InteractionEvol (B : ℂ → F1ZSym)
    (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
    (m : G1ModForm) (a : ℂ) : G1ModForm :=
  fun r q t => g2InteractionPrefix B χ χInv lam J m r r a (q, t)

/-- Full analytic tangent module evolution `S_a(m) = U_a(V_a(m))` solving `S' = B S`, `S_0 = 1`. -/
def g2TangentEvol (B : ℂ → F1ZSym)
    (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
    (m : G1ModForm) (a : ℂ) : G1ModForm :=
  fun r q t =>
    g2HalfFormPull (χ a) (lam a) (J a)
      (g1ModPiece (g2InteractionEvol B χ χInv lam J m a) r) (q, t)

/-- Reverse-time skew operator family `B^{rev}(u) = -B(a₀ - u)` for `S_{a₀}^{-1}`. -/
def g2RevOp (B : ℂ → F1ZSym) (a0 : ℂ) : ℂ → F1ZSym :=
  fun u => f1ZSmul (-1) (B (a0 - u))

/-- Reverse-time tangent flow map `χ^{rev}_u = χ_{a₀}^{-1} ∘ χ_{a₀ - u}`. -/
def g2RevChi (χ χInv : ℂ → G1Q → G1Q) (a0 : ℂ) : ℂ → G1Q → G1Q :=
  fun u q => χInv a0 (χ (a0 - u) q)

/-- Inverse of reverse-time tangent flow map `χ_{a₀ - u}^{-1} ∘ χ_{a₀}`. -/
def g2RevChiInv (χ χInv : ℂ → G1Q → G1Q) (a0 : ℂ) : ℂ → G1Q → G1Q :=
  fun u q => χInv (a0 - u) (χ a0 q)

/-- Reverse-time radial multiplier `λ^{rev}_u(q) = λ_{a₀}(χ^{rev}_u(q))^{-1} λ_{a₀ - u}(q)`. -/
def g2RevLam (χ χInv : ℂ → G1Q → G1Q) (lam : ℂ → G1Q → ℂ) (a0 : ℂ) : ℂ → G1Q → ℂ :=
  fun u q => (lam a0 (χInv a0 (χ (a0 - u) q)))⁻¹ * lam (a0 - u) q

/-- Reverse-time half-form Jacobian amplitude `J^{rev}_u(q) = J_{a₀}(χ^{rev}_u(q))^{-1} J_{a₀ - u}(q)`. -/
def g2RevJ (χ χInv : ℂ → G1Q → G1Q) (J : ℂ → G1Q → ℂ) (a0 : ℂ) : ℂ → G1Q → ℂ :=
  fun u q => (J a0 (χInv a0 (χ (a0 - u) q)))⁻¹ * J (a0 - u) q

/-- Analytic reverse evolution `S_{a₀}^{-1}` constructed by reverse-time tangent transport. -/
def g2TangentEvolInv (B : ℂ → F1ZSym)
    (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
    (a0 : ℂ) (m : G1ModForm) : G1ModForm :=
  g2TangentEvol (g2RevOp B a0) (g2RevChi χ χInv a0) (g2RevChiInv χ χInv a0)
    (g2RevLam χ χInv lam a0) (g2RevJ χ χInv J a0) m a0

/-- Conjugated derivative coefficient `d_{β, a; γ}(w) = (γ!)⁻¹ ∂_h^{(β, a)}[J(w+h)(Ψ(w+h)-Ψ(w))^γ]|_{h=0}`
entering `eq:gg-module-conjugated-action-bound`. -/
def g2ConjDerivCoeff (χ : G1Q → G1Q) (lam J : G1Q → ℂ)
    (β : Fin 2 → ℕ) (a : ℕ) (γQ : Fin 2 → ℕ) (γT : ℕ) (qt : G1ModPt) : ℂ :=
  (((γQ 0).factorial * (γQ 1).factorial * γT.factorial : ℂ))⁻¹ *
    (g1ModIterQ β (g1ModIterT a fun w =>
      J w.1 * (χ w.1 0 - χ qt.1 0) ^ (γQ 0) *
        (χ w.1 1 - χ qt.1 1) ^ (γQ 1) *
        (lam w.1 * w.2 - lam qt.1 * qt.2) ^ γT)) qt

/-- Finite `N`-th parameter-jet agreement at `μ₀ ∈ ℂ` of two parameter-dependent complex functions. -/
def g2ParamJetEq (N : ℕ) (μ0 : ℂ) (f g : ℂ → ℂ) : Prop :=
  ∀ k ≤ N, iteratedDeriv k f μ0 = iteratedDeriv k g μ0

/-! ### 4. Moving Sky Families, Graph Flattening, Relative Half-Root, and Associator Descent (G.3) -/

/-- Block-triangular Jacobian matrix of a submersion transition `(q, s) ↦ (q'(q, s), s'(s))`
for `K_{F/B} ≃ K_{F/S} ⊗ p^* K_{S/B}` (`eq:gg-module-relative-canonical-base`). -/
def g3SubmersionJac {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin m) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.fromBlocks A B 0 D

/-- `3 × 3` Jacobian matrix of `(q, t) ↦ (χ(q), μ(q) t)` on the cone volume basis
`(dq¹, dq², dt/t)`, showing radial-frame `d log μ` terms wedge to zero. -/
def g3ConeFormMatrix (J : Matrix (Fin 2) (Fin 2) ℂ) (a0 a1 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![J 0 0, J 0 1, 0], ![J 1 0, J 1 1, 0], ![a0, a1, 1]]

/-- Nonvanishing multiplicative `1`-cocycle on chart overlaps `O, O3`. -/
def g3IsCocycle {ι X : Type} (O : ι → ι → Set X) (O3 : ι → ι → ι → Set X)
    (c : ι → ι → X → ℂ) : Prop :=
  (∀ i j, ∀ x ∈ O i j, c i j x ≠ 0) ∧
  (∀ i, ∀ x ∈ O i i, c i i x = 1) ∧
  (∀ i j k, ∀ x ∈ O3 i j k, c i j x * c j k x = c i k x)

/-- Relative half-canonical root `R^2 = K_{F/S}` with transitions `s_{ij}` squaring to `κ^{F/S}_{ij}`. -/
def g3IsRelativeHalfRoot {ι X : Type} (O : ι → ι → Set X) (O3 : ι → ι → ι → Set X)
    (s κFS : ι → ι → X → ℂ) : Prop :=
  g3IsCocycle O O3 s ∧ g3IsCocycle O O3 κFS ∧
  ∀ i j, ∀ x ∈ O i j, (s i j x) ^ 2 = κFS i j x

/-- Specified canonical-line comparison `K_{F/B} ≃ K_{F/S} ⊗ p^* K_{S/B}`
(`eq:gg-module-relative-canonical-base`). -/
def g3HasCanonicalBaseComp {ι X S : Type} (p : X → S) (O : ι → ι → Set X)
    (κFB κFS : ι → ι → X → ℂ) (κSB : ι → ι → S → ℂ) : Prop :=
  ∀ i j, ∀ x ∈ O i j, κFB i j x = κFS i j x * κSB i j (p x)

/-- Retained calibrated base-line factor `β` comparing `R` to the inverse contact line `𝓛^{-1}`. -/
def g3IsBaseLineTwist {ι X S : Type} (p : X → S) (O : ι → ι → Set X)
    (s cInv : ι → ι → X → ℂ) (β : ι → ι → S → ℂ) : Prop :=
  ∀ i j, ∀ x ∈ O i j, s i j x = β i j (p x) * cInv i j x

/-- Moving sky Legendrian graph `Λ_f = {z = f(q), ξ_k = -t ∂_{q^k} f(q), t ≠ 0}`. -/
def g3GraphSet (V : Set G1Q) (f : G1Q → ℂ) : Set F1PhasePt :=
  {pt | pt.2 0 ≠ 0 ∧ g1BaseQ pt ∈ V ∧
    pt.1 0 = f (g1BaseQ pt) ∧
    pt.2 1 = -pt.2 0 * g1ModDq 0 (fun qt => f qt.1) (g1BaseQ pt, 1) ∧
    pt.2 2 = -pt.2 0 * g1ModDq 1 (fun qt => f qt.1) (g1BaseQ pt, 1)}

/-- Classical cotangent graph flattener `(z, q; t, ξ) ↦ (z - f(q), q; t, ξ + t ∇f(q))`. -/
def g3FlattenPhase (f : G1Q → ℂ) (pt : F1PhasePt) : F1PhasePt :=
  let q := g1BaseQ pt
  (![pt.1 0 - f q, q 0, q 1],
   ![pt.2 0,
     pt.2 1 + pt.2 0 * g1ModDq 0 (fun qt => f qt.1) (q, 1),
     pt.2 2 + pt.2 0 * g1ModDq 1 (fun qt => f qt.1) (q, 1)])

/-- Exact skew order-1 flattening generator `A = -(∂_a f_a(q)) D_z` for a moving graph `z = f_a(q)`. -/
def g3FlattenGen (df_da : G1Q → ℂ) : F1ZSym :=
  f1OfDrop 1 (f1DropQ0 fun pt => -df_da (g1BaseQ pt) * pt.2 0)

/-- Flattened overlap algebra map `ψ_{ij} = L_i ∘ φ_{ij} ∘ L_j^{-1}`. -/
def g3FlattenedMap (Li LjInv φij : F1ZSym → F1ZSym) : F1ZSym → F1ZSym :=
  fun P => Li (φij (LjInv P))

/-- Tangent flattened overlap generator `B^{flat}_{ij} = A_i + L_i(B_{ij}) - ψ_{ij}(A_j)`
(`eq:gg-module-actual-flat-generator`). -/
def g3FlatGenerator (Ai Aj Bij : F1ZSym) (Li ψij : F1ZSym → F1ZSym) : F1ZSym :=
  f1ZSub (f1ZAdd Ai (Li Bij)) (ψij Aj)

/-- Semilinear module morphism `τ : ℳ_src → ℳ_tgt` over an algebra map `φ`. -/
def g3IsSemilinearMap (U_src : Set F1PhasePt) (W_src W_tgt : Set G1ModPt)
    (φ : F1ZSym → F1ZSym) (τ : G1ModForm → G1ModForm) : Prop :=
  (∀ f g, g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ f) (τ g)) ∧
  (∀ f g, g1ModEqOn W_tgt (τ (g1ModAdd f g)) (g1ModAdd (τ f) (τ g))) ∧
  (∀ c f, g1ModEqOn W_tgt (τ (g1ModSmul c f)) (g1ModSmul c (τ f))) ∧
  (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ f)) ∧
  (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ (g1Act m P f)) (g1Act m (φ P) (τ f)))

/-- Leading half-form coefficient `e_{ij}` of an intertwiner `τ` evaluated at a calibrated
cone point `pt₀ ∈ G1ModPt`. -/
def g3LeadingCoeff (τ : G1ModForm → G1ModForm) (pt₀ : G1ModPt) : ℂ :=
  τ g1ModGen 0 pt₀.1 pt₀.2

/-- Projective half-form symbol normalization `τ_{ij} = (s_{ij} / e_{ij}) · τ^{raw}_{ij}`
(`eq:gg-module-symbol-normalization`). -/
def g3NormalizeIntertwiner (s_ij e_ij : ℂ) (τ : G1ModForm → G1ModForm) :
    G1ModForm → G1ModForm :=
  fun f => g1ModSmul (s_ij / e_ij) (τ f)

/-- Left action of an order-zero operator `C : F1ZSym` on a normal form. -/
def g3ActDeg0 (C : F1ZSym) (f : G1ModForm) : G1ModForm :=
  g1Act 0 C f

/-- Exact associator-compatible triple module equation `τ_{ij} τ_{jk} = C_{ijk} τ_{ik}`
(`eq:gg-module-actual-triple`). -/
def g3SatisfiesTripleEq (W_k W_i : Set G1ModPt) (Cijk : F1ZSym)
    (τij τjk τik : G1ModForm → G1ModForm) : Prop :=
  ∀ d f, g1ModIsAnalytic d W_k f →
    g1ModEqOn W_i (τij (τjk f)) (g3ActDeg0 Cijk (τik f))

/-- Associator-compatible generator law `φ_{ij}(b_{jk}) b_{ij} u_i = C_{ijk} b_{ik} u_i`
(`eq:gg-module-generator-triple`), a module identity rather than a ring identity. -/
def g3SatisfiesGenTripleEq (W_i : Set G1ModPt) (φij : F1ZSym → F1ZSym)
    (Cijk bij bjk bik : F1ZSym) : Prop :=
  g1ModEqOn W_i
    (g1Act 0 (f1ZProd 0 0 (φij bjk) bij) g1ModGen)
    (g1Act 0 (f1ZProd 0 0 Cijk bik) g1ModGen)

/-- Membership in the order-zero lattice `ℰ(0) u_0` on `W`. -/
def g3InOrderZeroLattice (W : Set G1ModPt) (f : G1ModForm) : Prop :=
  g1ModIsAnalytic 0 W f

/-- Equality modulo `ℰ(-1) u_0` on the degree-zero symbol line `gr_0(ℰ(0) u_0)`. -/
def g3Gr0EqOn (W : Set G1ModPt) (f g : G1ModForm) : Prop :=
  ∀ qt ∈ W, f 0 qt.1 qt.2 = g 0 qt.1 qt.2

/-! ### 5. Relative Local Systems and Whole-Parameter Framing on `𝒬̂ = 𝒪(-1,-1)^\times` (G.4) -/

/-- Holomorphic family of flat rank-1 local systems on the 8-chart slit cover of
`𝒬̂ = 𝒪(-1,-1)^\times` over an open parameter domain `S ⊆ E_S`. -/
def g4IsRelConeLocalSystem {E_S : Type} [NormedAddCommGroup E_S] [NormedSpace ℂ E_S]
    (S : Set E_S) (g : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ) : Prop :=
  IsOpen S ∧
  (∀ s ∈ S, f1IsConeLocalSystem (g s)) ∧
  (∀ I J, ∀ x ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J,
    AnalyticOnNhd ℂ (fun s => g s I J x) S)

/-- Holomorphic isomorphism `h : g₁ → g₂` of relative rank-1 local systems on `𝒬̂` over `S`. -/
def g4IsRelConeLocalSystemIso {E_S : Type} [NormedAddCommGroup E_S] [NormedSpace ℂ E_S]
    (S : Set E_S)
    (g₁ g₂ : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ) : Prop :=
  (∀ s ∈ S, f1IsConeLocalSystemIso (g₁ s) (g₂ s) (h s)) ∧
  (∀ I, ∀ x ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun s => h s I x) S)

/-- Trivial relative rank-1 local system on `𝒬̂` over `S`. -/
def g4TrivialRelConeLocalSystem {E_S : Type} :
    E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
  fun _ => f1TrivialConeLocalSystem

/-- Explicit bridge point `p_I ∈ f1SkyConeSlitDom ((false, false), false) ∩ f1SkyConeSlitDom I`
connecting every chart `I` of the 8-chart slit cover of `𝒬̂` directly to the calibrated base
chart `I₀ = ((false, false), false)`. -/
def g4ConeBridgePt (I : F1ConeCoverIdx) : F1QuadricPt :=
  match I with
  | ((false, false), false) => (1, 0, 0, 0)
  | ((false, false), true) => (Complex.I, 0, 0, 0)
  | ((true, false), false) => (1, 0, 1, 0)
  | ((true, false), true) => (1, 0, -1, 0)
  | ((false, true), false) => (1, 1, 0, 0)
  | ((false, true), true) => (1, -1, 0, 0)
  | ((true, true), false) => (1, 1, 1, 1)
  | ((true, true), true) => (1, 1, -1, -1)

/-- Calibrated whole-parameter cone framing: a calibrated cone section `σ : S → 𝒬̂` with chart
assignments `I_σ` and a nowhere-vanishing holomorphic vector section `v : S → ℂ` on all of `S`. -/
def g4IsWholeParamFrame {E_S : Type} [NormedAddCommGroup E_S] [NormedSpace ℂ E_S]
    (S : Set E_S) (I_σ : E_S → F1ConeCoverIdx) (σ : E_S → F1QuadricPt) (v : E_S → ℂ) : Prop :=
  (∀ s ∈ S, σ s ∈ f1SkyConeSlitDom (I_σ s)) ∧
  (∀ s ∈ S, v s ≠ 0) ∧
  AnalyticOnNhd ℂ v S

/-- Whole-parameter framing preservation along the calibrated cone section `σ : S → 𝒬̂`. -/
def g4PreservesWholeFrame {E_S : Type} (S : Set E_S) (I_σ : E_S → F1ConeCoverIdx)
    (σ : E_S → F1QuadricPt) (v₁ v₂ : E_S → ℂ)
    (h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ) : Prop :=
  ∀ s ∈ S, h s (I_σ s) (σ s) * v₂ s = v₁ s

/-- Single-parameter framing condition at a single central parameter `s₀` (insufficient across `S`). -/
def g4PreservesSinglePointFrame {E_S : Type} (s₀ : E_S) (I₀ : F1ConeCoverIdx)
    (q₀ : F1QuadricPt) (v₀ : ℂ) (h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ) : Prop :=
  v₀ ≠ 0 ∧ h s₀ I₀ q₀ * v₀ = v₀

end ProjectiveTwistorEinsteinGerms.Cards
