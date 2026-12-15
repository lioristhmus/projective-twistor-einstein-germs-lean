module

public import Mathlib.Analysis.Convex.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.2d: Finite Parameter-Jet Compatibility and Concrete Nontrivial Witness
(`T_g_2d_jets_and_witness_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring
Parts (4) and (5) of Lemma G.2 (`T_g_2_tangent_transport_v1`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Stage-2d of Lemma G.2: finite parameter-jet compatibility for holomorphic 1-parameter families
and a concrete nontrivial witness `B = f1SkewLift (z t + ξ₁ + z² t)` with nonzero drop-1
interaction evolution `S_a(u_0)_1 ≠ 0`. -/
def T_g_2d_jets_and_witness_v1 : Prop :=
  -- (4) Finite parameter-jet compatibility for holomorphic 1-parameter families (E_μ = ℂ).
  (∀ (S_μ D_a : Set ℂ) (V_0 V_1 V_2 V_B : Set G1Q) (rZ rTheta : ℝ)
      (B₁ B₂ : ℂ → ℂ → F1ZSym)
      (χ₁ χInv₁ χ₂ χInv₂ : ℂ → ℂ → G1Q → G1Q)
      (lam₁ J₁ lam₂ J₂ : ℂ → ℂ → G1Q → ℂ)
      (m₁ m₂ : ℂ → G1ModForm) (N : ℕ) (μ0 : ℂ),
      IsOpen S_μ → μ0 ∈ S_μ → Convex ℝ D_a → 0 < rZ → 0 < rTheta →
      let U_B := g1Tube V_B rZ rTheta
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp U_B (B₁ μ a) ∧ g2IsTangentSkewOp U_B (B₂ μ a)) →
      (∀ l : ℕ,
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × F1PhasePt => B₁ p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2) ((S_μ ×ˢ D_a) ×ˢ U_B) ∧
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × F1PhasePt => B₂ p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2) ((S_μ ×ˢ D_a) ×ˢ U_B)) →
      (∀ μ ∈ S_μ,
        g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B₁ μ) (χ₁ μ) (χInv₁ μ) (lam₁ μ) (J₁ μ) ∧
        g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B₂ μ) (χ₂ μ) (χInv₂ μ) (lam₂ μ) (J₂ μ)) →
      (∀ i : Fin 2,
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χ₁ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B) ∧
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χ₂ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B) ∧
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χInv₁ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B) ∧
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χInv₂ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => lam₁ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => lam₂ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => J₁ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => J₂ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      (∀ r : ℕ,
        AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => m₁ p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => m₂ p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2)) →
      (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_B,
        g2ParamJetEq N μ0 (fun μ => B₁ μ a (1 - (l : ℤ)) pt.1 pt.2)
          (fun μ => B₂ μ a (1 - (l : ℤ)) pt.1 pt.2)) →
      (∀ a ∈ D_a, ∀ q ∈ V_B,
        (∀ i : Fin 2,
          g2ParamJetEq N μ0 (fun μ => χ₁ μ a q i) (fun μ => χ₂ μ a q i) ∧
          g2ParamJetEq N μ0 (fun μ => χInv₁ μ a q i) (fun μ => χInv₂ μ a q i)) ∧
        g2ParamJetEq N μ0 (fun μ => lam₁ μ a q) (fun μ => lam₂ μ a q) ∧
        g2ParamJetEq N μ0 (fun μ => J₁ μ a q) (fun μ => J₂ μ a q)) →
      (∀ r : ℕ, ∀ qt ∈ g1ConeDom V_2,
        g2ParamJetEq N μ0 (fun μ => m₁ μ r qt.1 qt.2) (fun μ => m₂ μ r qt.1 qt.2)) →
      ∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
        g2ParamJetEq N μ0
          (fun μ => g2TangentEvol (B₁ μ) (χ₁ μ) (χInv₁ μ) (lam₁ μ) (J₁ μ) (m₁ μ) a r qt.1 qt.2)
          (fun μ => g2TangentEvol (B₂ μ) (χ₂ μ) (χInv₂ μ) (lam₂ μ) (J₂ μ) (m₂ μ) a r qt.1 qt.2)) ∧
  -- (5) Concrete nontrivial Lemma G.2 witness: B = f1SkewLift (z t + ξ₁ + z² t) has nonzero b, v,
  --     analytic tangent cone flow, and nonzero drop-1 interaction evolution S_a(u_0)_1 ≠ 0.
  (∃ (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ),
      (∀ a ∈ Metric.ball (0 : ℂ) 2, g2IsTangentSkewOp (g1Tube Set.univ 1 1) (B a)) ∧
      g2IsTangentConeFlow (Metric.ball (0 : ℂ) 2) Set.univ Set.univ Set.univ Set.univ
        B χ χInv lam J ∧
      (∀ q : G1Q, g2CoeffB (B 0) q = 1 ∧ g2CoeffV (B 0) 0 q = 1 ∧ g2CoeffV (B 0) 1 q = 0) ∧
      g2TangentEvol B χ χInv lam J g1ModGen 1 1 ![0, 0] 1 ≠ 0)

end ProjectiveTwistorEinsteinGerms.Cards
