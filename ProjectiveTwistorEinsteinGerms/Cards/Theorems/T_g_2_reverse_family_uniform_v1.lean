module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The reverse G.2 tangent evolution on the same family of paths and
relative roots, with joint holomorphy and compact uniform Gevrey bounds. -/
def T_g_2_reverse_family_uniform_v1 : Prop :=
  ∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {S_μ : Set E_μ} {D_a : Set ℂ} {V_1 V_2 V_3 V_B : Set G1Q} {rZ rTheta : ℝ}
    {B : E_μ → ℂ → F1ZSym} {χ χInv : E_μ → ℂ → G1Q → G1Q} {lam J : E_μ → ℂ → G1Q → ℂ}
    (_hS : IsOpen S_μ) (_hDaConv : Convex ℝ D_a) (_hrZ : 0 < rZ) (_hrTheta : 0 < rTheta)
    (_hB_skew : ∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp (g1Tube V_B rZ rTheta) (B μ a))
    (_hBA : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1Tube V_B rZ rTheta))
    (_hB_gev : ∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
      ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A)
    (_hFlow1 : ∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_1 V_2 V_3 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ))
    (_hχA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (_hχInvA : ∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (_hlamA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    (_hJA : AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B))
    {d : ℤ} {n : E_μ → G1ModForm}
    (_hn_ana : ∀ μ ∈ S_μ, g1ModIsAnalytic d (g1ConeDom V_2) (n μ))
    (_hn_joint : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : E_μ × G1ModPt => n p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2))
    (_hn_gev : ∀ (K_μ : Set E_μ) (K_W2 : Set G1ModPt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W2 → K_W2 ⊆ g1ConeDom V_2 →
      ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W2 n M A),
    (∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : (E_μ × ℂ) × G1ModPt =>
        g2TangentEvolInv (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) p.1.2 (n p.1.1) r p.2.1 p.2.2)
      ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_1)) ∧
    (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W1 : Set G1ModPt),
      IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a →
      IsCompact K_W1 → K_W1 ⊆ g1ConeDom V_1 →
      ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W1
        (fun p => g2TangentEvolInv (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) p.2 (n p.1)) M' A')

end ProjectiveTwistorEinsteinGerms.Cards

end
