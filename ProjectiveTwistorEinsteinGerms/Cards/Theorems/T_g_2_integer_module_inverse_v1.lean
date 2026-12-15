module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Both actual tangent Volterra transports act on integer-indexed sections
on the same nested cones, and their two composites are the identity on the
inner cone. The outer flow supplies a collar for the actual reverse clock. -/
def T_g_2_integer_module_inverse_v1 : Prop :=
  ∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    (S_μ : Set E_μ) (D_a : Set ℂ) (V_0 V_1 V_2 W_0 W_1 W_2 V_B : Set G1Q) (rZ rTheta : ℝ)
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
    (∀ μ ∈ S_μ, g2IsTangentConeFlow D_a W_0 W_1 W_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ)) →
    V_2 ⊆ W_2 →
    (∀ μ ∈ S_μ, ∀ a ∈ D_a, MapsTo (χ μ a) V_2 W_0) →
    let S : E_μ → ℂ → G1ModForm → G1ModForm :=
      fun μ a m => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a
    let SInv : E_μ → ℂ → G1ModForm → G1ModForm :=
      fun μ a m => g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a m
    let C₀ := h1SymbolCone V_0
    let C₁ := h1SymbolCone V_1
    let C₂ := h1SymbolCone V_2
    ∃ F H : E_μ → ℂ → OpModSec → OpModSec,
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ d v, opModIsAnalytic d C₂ v →
        opModIsAnalytic d C₁ (F μ a v) ∧ opModIsAnalytic d C₁ (H μ a v) ∧
        opModEqOn C₁ (F μ a v) (opModOfH3Form d (S μ a (opModToH3Form d v))) ∧
        opModEqOn C₁ (H μ a v) (opModOfH3Form d (SInv μ a (opModToH3Form d v)))) ∧
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ d v, opModIsAnalytic d C₁ v →
        opModIsAnalytic d C₀ (H μ a v) ∧
        opModEqOn C₀ (F μ a v) (opModOfH3Form d (S μ a (opModToH3Form d v))) ∧
        opModEqOn C₀ (H μ a v) (opModOfH3Form d (SInv μ a (opModToH3Form d v)))) ∧
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ d v w, opModIsAnalytic d C₁ v →
        opModIsAnalytic d C₁ w → opModEqOn C₁ v w →
        opModEqOn C₀ (F μ a v) (F μ a w) ∧ opModEqOn C₀ (H μ a v) (H μ a w)) ∧
      ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ d v, opModIsAnalytic d C₂ v →
        opModEqOn C₀ (H μ a (F μ a v)) v ∧ opModEqOn C₀ (F μ a (H μ a v)) v

end ProjectiveTwistorEinsteinGerms.Cards
