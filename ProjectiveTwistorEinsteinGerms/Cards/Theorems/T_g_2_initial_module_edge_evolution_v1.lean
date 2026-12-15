module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The actual G.2 evolution of a fixed initial module edge is
semilinear for its analytic commutator path on the same two windows. -/
def T_g_2_initial_module_edge_evolution_v1 : Prop :=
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
    let C₀ := h1SymbolCone V_0
    let C₁ := h1SymbolCone V_1
    let C₂ := h1SymbolCone V_2
    let U₁ := g1Tube V_1 rZ rTheta
    let U₂ := g1Tube V_2 rZ rTheta
    let S := fun μ a m => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a
    let SInv := fun μ a m => g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a m
    ∀ (N : Set F1PhasePt) (φ : F1ZSym → F1ZSym) (ψ : ℂ → E_μ → F1ZSym → F1ZSym)
      (M R : OpModSec → OpModSec),
      U₂ ⊆ N →
      h4IsOpModSemiOn N C₂ C₂ h4GermStdModAct h4GermStdModAct φ M →
      (∀ a ∈ ({V_0,V_1,V_2} : Set (Set G1Q)),
        let C := h1SymbolCone a
        (∀ d v, opModIsAnalytic d C v →
          opModIsAnalytic d C (M v) ∧ opModIsAnalytic d C (R v) ∧
          opModEqOn C (R (M v)) v ∧ opModEqOn C (M (R v)) v) ∧
        (∀ d v w, opModIsAnalytic d C v → opModIsAnalytic d C w → opModEqOn C v w →
          opModEqOn C (M v) (M w) ∧ opModEqOn C (R v) (R w))) →
      (∀ μ ∈ S_μ, ∀ m P, f1ZIsAnalytic m N P →
        f1ZIsAnalytic m U₂ (φ P) ∧ f1ZIsAnalytic m U₂ (ψ 0 μ P) ∧
        f1ZEqOn U₂ (ψ 0 μ P) (φ P) ∧
        (∀ a ∈ D_a, f1ZIsAnalytic m U₁ (ψ a μ P)) ∧
        (∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ℂ × F1PhasePt => ψ p.1 μ P (m - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ U₁)) ∧
        (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U₁,
          deriv (fun u => ψ u μ P (m - (l : ℤ)) pt.1 pt.2) a =
            f1ZComm 1 m (B μ a) (ψ a μ P) (m - (l : ℤ)) pt.1 pt.2)) →
      ∃ F H : E_μ → ℂ → OpModSec → OpModSec,
        let τ := fun μ a => F μ a ∘ M
        let τInv := fun μ a => R ∘ H μ a
        (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ d v, opModIsAnalytic d C₂ v →
          opModIsAnalytic d C₁ (τ μ a v) ∧ opModIsAnalytic d C₁ (τInv μ a v) ∧
          opModEqOn C₁ (τ μ a v) (opModOfH3Form d (S μ a (opModToH3Form d (M v)))) ∧
          opModEqOn C₁ (τInv μ a v) (R (opModOfH3Form d (SInv μ a (opModToH3Form d v)))) ∧
          opModEqOn C₀ (τInv μ a (τ μ a v)) v ∧ opModEqOn C₀ (τ μ a (τInv μ a v)) v) ∧
        (∀ μ ∈ S_μ, ∀ d v, opModIsAnalytic d C₂ v → opModEqOn C₁ (τ μ 0 v) (M v)) ∧
        (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ d v, opModIsAnalytic d C₂ v →
          ∀ qt ∈ g1ConeDom V_1, τ μ a v d (qt.1 0,qt.1 1) qt.2 =
            J μ a qt.1 * (M v) d (χ μ a qt.1 0,χ μ a qt.1 1) (lam μ a qt.1 * qt.2)) ∧
        ∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ m d P v, f1ZIsAnalytic m N P → opModIsAnalytic d C₂ v →
          opModIsAnalytic (m+d) C₂ (h4GermStdModAct P v) ∧
          opModIsAnalytic (m+d) C₁ (h4GermStdModAct (ψ a μ P) (τ μ a v)) ∧
          opModEqOn C₁ (τ μ a (h4GermStdModAct P v))
            (h4GermStdModAct (ψ a μ P) (τ μ a v))

end ProjectiveTwistorEinsteinGerms.Cards
