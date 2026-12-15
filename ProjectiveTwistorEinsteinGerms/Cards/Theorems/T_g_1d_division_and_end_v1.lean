module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.1d: Exact Analytic Division, Order-Zero Half-Form Invariance, and `End(ℳ_0) = ℂ / 𝒪_S`
(`T_g_1d_division_and_end_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring
Clauses (3) and (5) of Lemma G.1 (`T_g_1_local_model_v1`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Stage-1d of Lemma G.1: exact analytic division by the finite left ideal
`ℰ P_0 + ℰ D_{q¹} + ℰ D_{q²}`, order-zero half-form Lie invariance, and `End(ℳ_0) = ℂ / 𝒪_S`. -/
def T_g_1d_division_and_end_v1 : Prop :=
  -- (1) Exact analytic division by the finite left ideal ℰ P_0 + ℰ D_{q¹} + ℰ D_{q²}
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
  -- (2) Order-zero half-form ρ_0 Lie invariance and End(ℳ_0) = ℂ / relative 𝒪_S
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
