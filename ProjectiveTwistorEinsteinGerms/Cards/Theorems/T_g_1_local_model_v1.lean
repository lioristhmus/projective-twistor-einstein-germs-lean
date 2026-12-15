module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.1: Analytic Order-Zero Local Module `ℳ_0`, Analytic Division, Full Action,
Half-Form Invariance, and Endomorphisms (`T_g_1_local_model_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Lemma G.1 (Paper v1.1, manuscript lines 4224–4319):

1. **Standard Weyl representation and presentation (`eq:gg-module-standard-presentation`,
   `eq:gg-module-standard-action`)**:
   Exact Weyl commutation relations `[D_z, Z] = 1`, `[D_{q^i}, Z] = [D_{q^i}, D_z] =
   [D_{q^0}, D_{q^1}] = 0`, `(Z t + ½) f = -t ∂_t f`, annihilation `P_0 u_0 = 0`,
   `D_{q^i} u_0 = 0`, `z D_z u_0 = -u_0 / 2`, skew-adjointness `P_0^* = -P_0`, and zero
   Weyl subprincipal symbol of `P_0`.
2. **Falling-factorial Ore identities, division bounds, and `Z^h(t^s f)` expansion
   (`eq:gg-module-ore-division`, `eq:gg-module-division-bound`, `eq:gg-module-z-action`,
   `eq:gg-module-action-bound`)**:
   Exact Ore identity `z D_z^s = D_z^{s-1} P_0 + (½ - s) D_z^{s-1}`, falling-factorial
   recurrence and bound `l! |(m - l - b - ½)_{\underline u}| ≤ (2^{|m|+1})^{l+b+u} (l+u)!`,
   and exact binomial expansion of `Z^h(t^s f)`.
3. **Exact analytic division and finite left ideal kernel (`eq:gg-module-finite-taylor-division`,
   `eq:gg-module-ore-division`)**:
   Every analytic order-`m` symbol `P` on `g1Tube V rZ rTheta` admits actual analytic
   order-`(m - 1)` quotients `Q_0, Q_1, Q_2` and an analytic order-`m` normal form `f` with
   `P = Q_0 P_0 + Q_1 D_{q¹} + Q_2 D_{q²} + f(q, D_z)` and `P u_0 = f u_0`, proving the
   kernel of `P ↦ P u_0` is literally the finite left ideal `ℰ P_0 + ℰ D_{q¹} + ℰ D_{q²}`.
4. **Full analytic operator action closure and coefficientwise associativity**:
   `g1Act m P f` preserves the Gevrey-1 analytic normal-form class, is bilinear, unital,
   order-bound compatible, and satisfies `(P ∘ Q) · f = P · (Q · f)` coefficientwise.
5. **Order-zero half-form `ρ_0 = √(dq¹ dq² dt/t)` Lie invariance and `End(ℳ_0) = ℂ / 𝒪_S`
   (`eq:gg-module-order-zero-half-form`)**:
   `P_0`'s Hamilton field `-t ∂_t` has zero divergence and zero half-form Lie action on `ρ_0`;
   every `ℰ`-linear endomorphism of `ℳ_0` on a connected open domain is scalar multiplication
   by a unique `c ∈ ℂ`, and in a passive holomorphic family over `S` by a unique `c ∈ 𝒪_S`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Lemma G.1 (Paper v1.1, L4230–4319): analytic order-zero local simple module `ℳ_0`,
exact Weyl representation, falling-factorial Ore division by the finite left ideal
`ℰ P_0 + ℰ D_{q¹} + ℰ D_{q²}`, full analytic Gevrey-1 action with associativity, order-zero
half-form Lie invariance, and `End(ℳ_0) = ℂ` (relative `𝒪_S`). -/
def T_g_1_local_model_v1 : Prop :=
  -- (1) Exact Weyl relations, presentation annihilation, skew-adjointness and zero subprincipal of P_0.
  ((∀ (W : Set G1ModPt) (f : G1ModPt → ℂ),
      IsOpen W → (∀ qt ∈ W, qt.2 ≠ 0) → AnalyticOnNhd ℂ f W →
      ∀ qt ∈ W,
        g1WeylDz (g1WeylZ f) qt - g1WeylZ (g1WeylDz f) qt = f qt ∧
        (∀ i : Fin 2, g1WeylDq i (g1WeylZ f) qt = g1WeylZ (g1WeylDq i f) qt) ∧
        (∀ i : Fin 2, g1WeylDq i (g1WeylDz f) qt = g1WeylDz (g1WeylDq i f) qt) ∧
        g1WeylDq 0 (g1WeylDq 1 f) qt = g1WeylDq 1 (g1WeylDq 0 f) qt ∧
        g1WeylP0 f qt = -qt.2 * g1ModDt f qt) ∧
   (∀ (V : Set G1Q), IsOpen V →
      let W := g1ConeDom V
      g1ModIsAnalytic 0 W g1ModGen ∧
      g1ModEqOn W (g1Act 1 g1OpP0 g1ModGen) g1ModZero ∧
      (∀ i : Fin 2, g1ModEqOn W (g1Act 1 (g1OpDq i) g1ModGen) g1ModZero) ∧
      (∀ qt ∈ W, g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen 0 qt.1 qt.2 = 0 ∧
        g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen 1 qt.1 qt.2 = -(1 / 2 : ℂ) ∧
        ∀ r : ℕ, 2 ≤ r → g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen r qt.1 qt.2 = 0)) ∧
   (f1ZIsAnalytic 1 f1ConicSector g1OpP0 ∧
    (∀ i : Fin 2, f1ZIsAnalytic 1 f1ConicSector (g1OpDq i)) ∧
    f1ZEqOn f1ConicSector (f1ZAdjoint 1 g1OpP0) (f1ZSmul (-1) g1OpP0) ∧
    ∀ pt ∈ f1ConicSector, f1NormalToWeyl (f1ToDrop 1 g1OpP0) 1 pt.1 pt.2 = 0)) ∧
  -- (2) Ore falling-factorial identities, bounds, and exact Z^h(t^s f) expansion.
  ((∀ (s : ℤ),
      let DzPow : ℤ → F1ZSym := fun k => f1OfDrop k (f1DropQ0 fun pt => pt.2 0 ^ k)
      f1ZEqOn f1ConicSector
        (f1ZProd 0 s g1OpZ (DzPow s))
        (f1ZAdd (f1ZProd (s - 1) 1 (DzPow (s - 1)) g1OpP0)
          (f1ZSmul ((1 / 2 : ℂ) - (s : ℂ)) (DzPow (s - 1))))) ∧
   (∀ (h : ℕ) (s : ℤ),
      g1OreCoeff 0 s = 1 ∧
      g1OreCoeff (h + 1) s = ((1 / 2 : ℂ) - ((s - (h : ℤ) : ℤ) : ℂ)) * g1OreCoeff h s) ∧
   (∀ (m : ℤ) (l b u : ℕ),
      (l.factorial : ℝ) *
          ‖g1FallingFact (((m - (l : ℤ) - (b : ℤ) : ℤ) : ℂ) - 1 / 2) u‖ ≤
        ((2 : ℝ) ^ (m.natAbs + 1)) ^ (l + b + u) * ((l + u).factorial : ℝ)) ∧
   (∀ (m : ℤ) (l v : ℕ),
      (l.factorial : ℝ) * ‖g1OreCoeff v (m - (l : ℤ))‖ ≤
        ((2 : ℝ) ^ (m.natAbs + 1)) ^ (l + v) * ((l + v).factorial : ℝ)) ∧
   (∀ (W : Set G1ModPt) (f : G1ModPt → ℂ) (h : ℕ) (s : ℤ),
      IsOpen W → (∀ qt ∈ W, qt.2 ≠ 0) → AnalyticOnNhd ℂ f W →
      ∀ qt ∈ W,
        (g1WeylZ^[h] (fun x => x.2 ^ s * f x)) qt =
          (-1 : ℂ) ^ h *
            ∑ a ∈ Finset.range (h + 1),
              (Nat.choose h a : ℂ) * g1FallingFact ((s : ℂ) - 1 / 2) (h - a) *
                qt.2 ^ (s - (h : ℤ) + (a : ℤ)) * g1ModIterT a f qt)) ∧
  -- (3) Exact analytic division by the finite left ideal ℰ P_0 + ℰ D_{q¹} + ℰ D_{q²}.
  (∀ (V : Set G1Q) (rZ rTheta : ℝ) (m : ℤ) (P : F1ZSym),
      IsOpen V → 0 < rZ → 0 < rTheta →
      let U := g1Tube V rZ rTheta
      let W := g1ConeDom V
      f1ZIsAnalytic m U P →
      let Q0 := g1DivQP0 m P
      let Q1 := g1DivQTheta m P 0
      let Q2 := g1DivQTheta m P 1
      let f := g1DivRemForm m P
      f1ZIsAnalytic (m - 1) U Q0 ∧
      f1ZIsAnalytic (m - 1) U Q1 ∧
      f1ZIsAnalytic (m - 1) U Q2 ∧
      g1ModIsAnalytic m W f ∧
      f1ZEqOn U P
        (f1ZAdd
          (f1ZAdd (f1ZProd (m - 1) 1 Q0 g1OpP0)
            (f1ZAdd (f1ZProd (m - 1) 1 Q1 (g1OpDq 0))
              (f1ZProd (m - 1) 1 Q2 (g1OpDq 1))))
          (g1FormToSym m f)) ∧
      g1ModEqOn W (g1Act m P g1ModGen) f ∧
      (∀ g : G1ModForm, g1ModIsAnalytic m W g →
        f1ZIsAnalytic m U (g1FormToSym m g) ∧
        g1ModEqOn W (g1Act m (g1FormToSym m g) g1ModGen) g) ∧
      (g1ModEqOn W (g1Act m P g1ModGen) g1ModZero ↔
        ∃ R0 R1 R2 : F1ZSym,
          f1ZIsAnalytic (m - 1) U R0 ∧
          f1ZIsAnalytic (m - 1) U R1 ∧
          f1ZIsAnalytic (m - 1) U R2 ∧
          f1ZEqOn U P
            (f1ZAdd (f1ZProd (m - 1) 1 R0 g1OpP0)
              (f1ZAdd (f1ZProd (m - 1) 1 R1 (g1OpDq 0))
                (f1ZProd (m - 1) 1 R2 (g1OpDq 1)))))) ∧
  -- (4) Full analytic action closure, linearity, unitality, order-compatibility, and associativity.
  (∀ (V : Set G1Q) (rZ rTheta : ℝ),
      IsOpen V → 0 < rZ → 0 < rTheta →
      let U := g1Tube V rZ rTheta
      let W := g1ConeDom V
      (∀ m d P f, f1ZIsAnalytic m U P → g1ModIsAnalytic d W f →
        g1ModIsAnalytic (m + d) W (g1Act m P f)) ∧
      (∀ m P P' f f', f1ZEqOn U P P' → g1ModEqOn W f f' →
        g1ModEqOn W (g1Act m P f) (g1Act m P' f')) ∧
      (∀ d f, g1ModIsAnalytic d W f → g1ModEqOn W (g1Act 0 f1ZOne f) f) ∧
      (∀ m d P Q f, f1ZIsAnalytic m U P → f1ZIsAnalytic m U Q → g1ModIsAnalytic d W f →
        g1ModEqOn W (g1Act m (f1ZAdd P Q) f) (g1ModAdd (g1Act m P f) (g1Act m Q f))) ∧
      (∀ m d c P f, f1ZIsAnalytic m U P → g1ModIsAnalytic d W f →
        g1ModEqOn W (g1Act m (f1ZSmul c P) f) (g1ModSmul c (g1Act m P f))) ∧
      (∀ m d P f g, f1ZIsAnalytic m U P → g1ModIsAnalytic d W f → g1ModIsAnalytic d W g →
        g1ModEqOn W (g1Act m P (g1ModAdd f g)) (g1ModAdd (g1Act m P f) (g1Act m P g))) ∧
      (∀ m d c P f, f1ZIsAnalytic m U P → g1ModIsAnalytic d W f →
        g1ModEqOn W (g1Act m P (g1ModSmul c f)) (g1ModSmul c (g1Act m P f))) ∧
      (∀ m n d P Q f, f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q → g1ModIsAnalytic d W f →
        g1ModEqOn W (g1Act (m + n) (f1ZProd m n P Q) f) (g1Act m P (g1Act n Q f))) ∧
      (∀ m m' d P f, m ≤ m' → f1ZIsAnalytic m U P → g1ModIsAnalytic d W f →
        (∀ k < (m' - m).toNat, ∀ qt ∈ W, g1Act m' P f k qt.1 qt.2 = 0) ∧
        (∀ r : ℕ, ∀ qt ∈ W,
          g1Act m' P f (r + (m' - m).toNat) qt.1 qt.2 = g1Act m P f r qt.1 qt.2))) ∧
  -- (5) Order-zero half-form ρ_0 Lie invariance and End(ℳ_0) = ℂ / relative 𝒪_S.
  ((∀ qt : G1ModPt, qt.2 ≠ 0 →
      g1VolDiv (fun _ => 0) (fun x => -x.2) qt = 0 ∧
      g1HalfFormLie (fun _ => 0) (fun x => -x.2) (fun _ => 1) qt = 0) ∧
   (∀ (V : Set G1Q) (rZ rTheta : ℝ),
      IsOpen V → IsPreconnected V → V.Nonempty → 0 < rZ → 0 < rTheta →
      let U := g1Tube V rZ rTheta
      let W := g1ConeDom V
      (∀ c : ℂ, g1IsModEndOn U W (g1ModSmul c)) ∧
      (∀ T : G1ModForm → G1ModForm, g1IsModEndOn U W T →
        ∃! c : ℂ, ∀ d f, g1ModIsAnalytic d W f → g1ModEqOn W (T f) (g1ModSmul c f))) ∧
   (∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S] [FiniteDimensional ℂ E_S]
      (S : Set E_S) (V : Set G1Q) (rZ rTheta : ℝ) (T : E_S → G1ModForm → G1ModForm),
      IsOpen S → IsOpen V → IsPreconnected V → V.Nonempty → 0 < rZ → 0 < rTheta →
      let U := g1Tube V rZ rTheta
      let W := g1ConeDom V
      (∀ s ∈ S, g1IsModEndOn U W (T s)) →
      (∀ r : ℕ, ∀ qt ∈ W, AnalyticOnNhd ℂ (fun s => T s g1ModGen r qt.1 qt.2) S) →
      ∃ c : E_S → ℂ,
        AnalyticOnNhd ℂ c S ∧
        (∀ s ∈ S, ∀ d f, g1ModIsAnalytic d W f → g1ModEqOn W (T s f) (g1ModSmul (c s) f)) ∧
        (∀ c' : E_S → ℂ,
          (∀ s ∈ S, ∀ d f, g1ModIsAnalytic d W f → g1ModEqOn W (T s f) (g1ModSmul (c' s) f)) →
          ∀ s ∈ S, c' s = c s)))

end ProjectiveTwistorEinsteinGerms.Cards
