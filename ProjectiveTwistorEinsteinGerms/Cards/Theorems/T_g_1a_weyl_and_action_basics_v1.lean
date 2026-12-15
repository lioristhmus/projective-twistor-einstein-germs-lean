module

public import Mathlib.Data.Nat.Choose.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.1a: Weyl Relations, Ore Division Bounds, and Basic `g1Act` Algebra
(`T_g_1a_weyl_and_action_basics_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring the
Stage-1 basic layer of Lemma G.1 (`T_g_1_local_model_v1`):
1. Exact Weyl commutation relations and `(Z t + ½) f = -t ∂_t f`.
2. Skew-adjointness and zero Weyl subprincipal symbol of `P_0 = z D_z + ½`.
3. Falling-factorial Ore identity, recurrence, bounds, and `Z^h(t^s f)` expansion.
4. Full analytic action `g1Act` closure, congruence, unitality, bilinearity, and order compatibility.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Stage-1a of Lemma G.1: Weyl commutation relations, `P_0` properties, Ore identities/bounds,
`Z^h(t^s f)` expansion, and `g1Act` closure/linearity/unitality/order-compatibility. -/
def T_g_1a_weyl_and_action_basics_v1 : Prop :=
  -- (1) Exact Weyl relations
  (∀ (W : Set G1ModPt) (f : G1ModPt → ℂ),
      IsOpen W → (∀ qt ∈ W, qt.2 ≠ 0) → AnalyticOnNhd ℂ f W →
      ∀ qt ∈ W,
        g1WeylDz (g1WeylZ f) qt - g1WeylZ (g1WeylDz f) qt = f qt ∧
        (∀ i : Fin 2, g1WeylDq i (g1WeylZ f) qt = g1WeylZ (g1WeylDq i f) qt) ∧
        (∀ i : Fin 2, g1WeylDq i (g1WeylDz f) qt = g1WeylDz (g1WeylDq i f) qt) ∧
        g1WeylDq 0 (g1WeylDq 1 f) qt = g1WeylDq 1 (g1WeylDq 0 f) qt ∧
        g1WeylP0 f qt = -qt.2 * g1ModDt f qt) ∧
  -- (2) P_0 analyticity, D_{q^i} analyticity, skew-adjointness, zero Weyl subprincipal
  (f1ZIsAnalytic 1 f1ConicSector g1OpP0 ∧
   (∀ i : Fin 2, f1ZIsAnalytic 1 f1ConicSector (g1OpDq i)) ∧
   f1ZEqOn f1ConicSector (f1ZAdjoint 1 g1OpP0) (f1ZSmul (-1) g1OpP0) ∧
   ∀ pt ∈ f1ConicSector, f1NormalToWeyl (f1ToDrop 1 g1OpP0) 1 pt.1 pt.2 = 0) ∧
  -- (3) Ore identity, recurrence, falling-factorial bounds, and Z^h(t^s f) expansion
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
  -- (4) Full analytic action closure, congruence, unitality, bilinearity, order-compatibility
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
      (∀ m m' d P f, m ≤ m' → f1ZIsAnalytic m U P → g1ModIsAnalytic d W f →
        (∀ k < (m' - m).toNat, ∀ qt ∈ W, g1Act m' P f k qt.1 qt.2 = 0) ∧
        (∀ r : ℕ, ∀ qt ∈ W,
          g1Act m' P f (r + (m' - m).toNat) qt.1 qt.2 = g1Act m P f r qt.1 qt.2)))

end ProjectiveTwistorEinsteinGerms.Cards
