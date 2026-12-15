module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.2c: Full Analytic Tangent Evolution `S_a`, Reverse Inverse, Semilinearity, and Locality
(`T_g_2c_evol_properties_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring
Part (3) of Lemma G.2 (`T_g_2_tangent_transport_v1`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Stage-2c of Lemma G.2: analytic filtered tangent evolution `S_a`, uniqueness, linearity,
joint holomorphy & uniform Gevrey-1 bounds, two-sided reverse inverse `S_a^{-1}`, exact
semilinearity `S_a(P · m) = φ_a(P) · S_a(m)`, and locality. -/
def T_g_2c_evol_properties_v1 : Prop :=
  ∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    (S_μ : Set E_μ) (D_a : Set ℂ) (V_0 V_1 V_2 V_B : Set G1Q) (rZ rTheta : ℝ)
    (B : E_μ → ℂ → F1ZSym)
    (χ χInv : E_μ → ℂ → G1Q → G1Q) (lam J : E_μ → ℂ → G1Q → ℂ),
    IsOpen S_μ → Convex ℝ D_a → 0 < rZ → 0 < rTheta →
    let U_B := g1Tube V_B rZ rTheta
    (∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp U_B (B μ a)) →
    (∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ U_B)) →
    (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ U_B →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A) →
    (∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ)) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
    AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
    AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
    let S : E_μ → ℂ → G1ModForm → G1ModForm :=
      fun μ a m => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a
    let SInv : E_μ → ℂ → G1ModForm → G1ModForm :=
      fun μ a m => g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a m
    -- (3a) Initial value, ODE S' = B S, leading half-form transport, and uniqueness.
    (∀ μ ∈ S_μ, ∀ (d : ℤ) (m : G1ModForm), g1ModIsAnalytic d (g1ConeDom V_2) m →
      g1ModEqOn (g1ConeDom V_1) (S μ 0 m) m ∧
      (∀ a ∈ D_a,
        g1ModIsAnalytic d (g1ConeDom V_1) (S μ a m) ∧
        (∀ qt ∈ g1ConeDom V_1,
          S μ a m 0 qt.1 qt.2 = g2HalfFormPull (χ μ a) (lam μ a) (J μ a) (g1ModPiece m 0) qt) ∧
        (∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
          deriv (fun u => S μ u m r qt.1 qt.2) a =
            g1TangentAct (B μ a) (S μ a m) r qt.1 qt.2)) ∧
      (∀ F : ℂ → G1ModForm,
        (∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1, AnalyticOnNhd ℂ (fun u => F u r qt.1 qt.2) D_a) →
        (∀ a ∈ D_a, g1ModIsAnalytic d (g1ConeDom V_1) (F a)) →
        g1ModEqOn (g1ConeDom V_1) (F 0) m →
        (∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
          deriv (fun u => F u r qt.1 qt.2) a = g1TangentAct (B μ a) (F a) r qt.1 qt.2) →
        ∀ a ∈ D_a, g1ModEqOn (g1ConeDom V_1) (F a) (S μ a m))) ∧
    -- (3b) Linearity of S_a for arbitrary order d.
    (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (c : ℂ) (m₁ m₂ : G1ModForm),
      g1ModIsAnalytic d (g1ConeDom V_2) m₁ → g1ModIsAnalytic d (g1ConeDom V_2) m₂ →
      g1ModEqOn (g1ConeDom V_1) (S μ a (g1ModAdd m₁ m₂)) (g1ModAdd (S μ a m₁) (S μ a m₂)) ∧
      g1ModEqOn (g1ConeDom V_1) (S μ a (g1ModSmul c m₁)) (g1ModSmul c (S μ a m₁))) ∧
    -- (3c) Joint passive/time holomorphy and uniform Gevrey-1 factorial bounds on compacts.
    (∀ (d : ℤ) (m : E_μ → G1ModForm),
      (∀ μ ∈ S_μ, g1ModIsAnalytic d (g1ConeDom V_2) (m μ)) →
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun p : E_μ × G1ModPt => m p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2)) →
      (∀ (K_μ : Set E_μ) (K_W2 : Set G1ModPt),
        IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W2 → K_W2 ⊆ g1ConeDom V_2 →
        ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W2 m M A) →
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1ModPt => S p.1.1 p.1.2 (m p.1.1) r p.2.1 p.2.2)
        ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_1)) ∧
      (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W1 : Set G1ModPt),
        IsCompact K_μ → K_μ ⊆ S_μ →
        IsCompact K_a → K_a ⊆ D_a → (∀ a ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ K_a) →
        IsCompact K_W1 → K_W1 ⊆ g1ConeDom V_1 →
        ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W1 (fun p => S p.1 p.2 (m p.1)) M' A')) ∧
    -- (3d) Two-sided analytic reverse inverse S_a^{-1} (on V_1 → V_0 and inverses on V_0).
    (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (n : G1ModForm),
      g1ModIsAnalytic d (g1ConeDom V_1) n →
      g1ModIsAnalytic d (g1ConeDom V_0) (SInv μ a n)) ∧
    (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (m : G1ModForm),
      g1ModIsAnalytic d (g1ConeDom V_2) m →
      g1ModIsAnalytic d (g1ConeDom V_1) (SInv μ a m) ∧
      g1ModEqOn (g1ConeDom V_0) (SInv μ a (S μ a m)) m ∧
      g1ModEqOn (g1ConeDom V_0) (S μ a (SInv μ a m)) m) ∧
    -- (3e) Exact semilinearity S_a(P · m) = φ_a(P) · S_a(m) (eq:gg-module-transport-semilinearity).
    (∀ μ ∈ S_μ, ∀ (mOp d : ℤ) (P : F1ZSym) (φ : ℂ → F1ZSym → F1ZSym) (m : G1ModForm),
      f1ZIsAnalytic mOp (g1Tube V_2 rZ rTheta) P →
      g1ModIsAnalytic d (g1ConeDom V_2) m →
      (∀ a ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_1 rZ rTheta) (φ a P)) →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => φ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2)
        (D_a ×ˢ g1Tube V_1 rZ rTheta)) →
      f1ZEqOn (g1Tube V_1 rZ rTheta) (φ 0 P) P →
      (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_1 rZ rTheta,
        deriv (fun u => φ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
          f1ZComm 1 mOp (B μ a) (φ a P) (mOp - (l : ℤ)) pt.1 pt.2) →
      ∀ a ∈ D_a,
        g1ModEqOn (g1ConeDom V_1) (S μ a (g1Act mOp P m)) (g1Act mOp (φ a P) (S μ a m))) ∧
    -- (3f) Locality: S_a(m) at (q₀, t₀) depends only on the germ of m at (χ_a(q₀), λ_a(q₀) t₀).
    (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (V_loc : Set G1Q) (m₁ m₂ : G1ModForm),
      IsOpen V_loc → V_loc ⊆ V_2 →
      g1ModEqOn (g1ConeDom V_loc) m₁ m₂ →
      ∀ qt ∈ g1ConeDom V_1, χ μ a qt.1 ∈ V_loc →
        ∀ r : ℕ, S μ a m₁ r qt.1 qt.2 = S μ a m₂ r qt.1 qt.2)

end ProjectiveTwistorEinsteinGerms.Cards
