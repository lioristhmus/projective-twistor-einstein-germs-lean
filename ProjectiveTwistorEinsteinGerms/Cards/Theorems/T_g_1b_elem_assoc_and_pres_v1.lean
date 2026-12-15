module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.1b: Elementary Left-Associativity Laws and Standard Presentation of `ℳ_0`
(`T_g_1b_elem_assoc_and_pres_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring the
Stage-1b layer of Lemma G.1 (`T_g_1_local_model_v1`):
1. Exact left-associativity `(P ∘ Q) · f = P · (Q · f)` for the five elementary generators
   `a(q)`, `z`, `D_z`, `D_z^{-1}`, and `D_{q^i}`.
2. Standard presentation of `ℳ_0`: `g1ModGen` analytic of order `0`, `P_0 u_0 = 0`,
   `D_{q^i} u_0 = 0`, and `(z D_z) u_0 = -u_0 / 2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Stage-1b of Lemma G.1: elementary left-associativity laws for `a(q)`, `z`, `D_z`, `D_z^{-1}`,
`D_{q^i}`, plus standard presentation identities on `ℳ_0`. -/
def T_g_1b_elem_assoc_and_pres_v1 : Prop :=
  -- (1) Five elementary left-associativity laws
  (∀ (V : Set G1Q) (rZ rTheta : ℝ),
      IsOpen V → 0 < rZ → 0 < rTheta →
      let U := g1Tube V rZ rTheta
      let W := g1ConeDom V
      (∀ (a : G1Q → ℂ), AnalyticOnNhd ℂ a V →
        let P := f1OfDrop 0 (f1DropQ0 fun pt => a ![pt.1 1, pt.1 2])
        ∀ (n d : ℤ) (Q : F1ZSym) (f : G1ModForm),
          f1ZIsAnalytic n U Q → g1ModIsAnalytic d W f →
          g1ModEqOn W (g1Act (0 + n) (f1ZProd 0 n P Q) f) (g1Act 0 P (g1Act n Q f))) ∧
      (∀ (n d : ℤ) (Q : F1ZSym) (f : G1ModForm),
        f1ZIsAnalytic n U Q → g1ModIsAnalytic d W f →
        g1ModEqOn W (g1Act (0 + n) (f1ZProd 0 n g1OpZ Q) f) (g1Act 0 g1OpZ (g1Act n Q f))) ∧
      (∀ (n d : ℤ) (Q : F1ZSym) (f : G1ModForm),
        f1ZIsAnalytic n U Q → g1ModIsAnalytic d W f →
        g1ModEqOn W (g1Act (1 + n) (f1ZProd 1 n g1OpDz Q) f) (g1Act 1 g1OpDz (g1Act n Q f))) ∧
      (let P := f1OfDrop (-1) (f1DropQ0 fun pt => (pt.2 0)⁻¹)
       ∀ (n d : ℤ) (Q : F1ZSym) (f : G1ModForm),
        f1ZIsAnalytic n U Q → g1ModIsAnalytic d W f →
        g1ModEqOn W (g1Act ((-1) + n) (f1ZProd (-1) n P Q) f) (g1Act (-1) P (g1Act n Q f))) ∧
      (∀ (i : Fin 2) (n d : ℤ) (Q : F1ZSym) (f : G1ModForm),
        f1ZIsAnalytic n U Q → g1ModIsAnalytic d W f →
        g1ModEqOn W (g1Act (1 + n) (f1ZProd 1 n (g1OpDq i) Q) f) (g1Act 1 (g1OpDq i) (g1Act n Q f)))) ∧
  -- (2) Standard presentation on ℳ_0
  (∀ (V : Set G1Q), IsOpen V →
      let W := g1ConeDom V
      g1ModIsAnalytic 0 W g1ModGen ∧
      g1ModEqOn W (g1Act 1 g1OpP0 g1ModGen) g1ModZero ∧
      (∀ i : Fin 2, g1ModEqOn W (g1Act 1 (g1OpDq i) g1ModGen) g1ModZero) ∧
      (∀ qt ∈ W, g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen 0 qt.1 qt.2 = 0 ∧
        g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen 1 qt.1 qt.2 = -(1 / 2 : ℂ) ∧
        ∀ r : ℕ, 2 ≤ r → g1Act 1 (f1ZProd 0 1 g1OpZ g1OpDz) g1ModGen r qt.1 qt.2 = 0))

end ProjectiveTwistorEinsteinGerms.Cards
