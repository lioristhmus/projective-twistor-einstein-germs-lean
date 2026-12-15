module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- Analytic G.1 semilinearity guard on a cone domain. -/
def H3BufGuard (U_src : Set F1PhasePt) (W_src W_tgt : Set G1ModPt)
    (φ : F1ZSym → F1ZSym) (τ : ℤ → G1ModForm → G1ModForm) : Prop :=
  (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
    g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ d f) (τ d g)) ∧
  (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ d f)) ∧
  (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
    g1ModEqOn W_tgt (τ d (g1ModAdd f g)) (g1ModAdd (τ d f) (τ d g))) ∧
  (∀ d c f, g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ d (g1ModSmul c f)) (g1ModSmul c (τ d f))) ∧
  (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ (m + d) (g1Act m P f)) (g1Act m (φ P) (τ d f)))

/-- Successive Volterra collars for a fixed G.2 flow: forward/inverse locality,
linearity, analyticity, and both round trips on the buffered angular cones. -/
def H3ExactVolterraBuffersV1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} {D : Set ℂ} {V₀' Vₘ V₀ Vₛ V₂' Vₐ Vᵦ W₀ W₁ W₂ V_B : Set G1Q} {rZ rΘ : ℝ}
    {B : E → ℂ → F1ZSym} {χ η : E → ℂ → G1Q → G1Q} {lam J : E → ℂ → G1Q → ℂ}
    (MInv : ℤ → G1ModForm → G1ModForm),
    IsOpen Ω → Convex ℝ D → 0 < rZ → 0 < rΘ →
    Vᵦ ⊆ V₀ → Vₛ ⊆ W₀ →
    let U_B := g1Tube V_B rZ rΘ
    let hFlow := fun V₀ V₁ V₂ => ∀ μ ∈ Ω,
      g2IsTangentConeFlow D V₀ V₁ V₂ V_B (B μ) (χ μ) (η μ) (lam μ) (J μ)
    (∀ μ ∈ Ω, ∀ a ∈ D, g2IsTangentSkewOp U_B (B μ a)) →
    (∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((Ω ×ˢ D) ×ˢ U_B)) →
    (∀ (K_μ : Set E) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ Ω → IsCompact K_a → K_a ⊆ D → IsCompact K_U → K_U ⊆ U_B →
      ∃ C A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U
        (fun p => f1ToDrop 1 (B p.1 p.2)) C A) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ V_B)) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × G1Q => η p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ V_B)) →
    AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ V_B) →
    AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ V_B) →
    hFlow Vₘ Vₛ Vᵦ → hFlow V₂' Vₘ Vₛ → hFlow Vₐ V₀' V₂' → hFlow W₀ W₁ W₂ →
    let W₀' := g1ConeDom V₀'
    let Wₘ := g1ConeDom Vₘ
    let W₀Big := g1ConeDom V₀
    let Wₛ := g1ConeDom Vₛ
    let W₂' := g1ConeDom V₂'
    (∀ d f g, g1ModIsAnalytic d W₂' f → g1ModIsAnalytic d W₂' g →
      g1ModEqOn W₂' f g → g1ModEqOn W₂' (MInv d f) (MInv d g)) →
    ∀ μ ∈ Ω, ∀ a ∈ D,
      let S := fun f => g2TangentEvol (B μ) (χ μ) (η μ) (lam μ) (J μ) f a
      let SI := g2TangentEvolInv (B μ) (χ μ) (η μ) (lam μ) (J μ) a
      (∀ f g, g1ModEqOn W₂' f g → g1ModEqOn W₀' (S f) (S g)) ∧
      (∀ d c f, g1ModIsAnalytic d W₂' f →
        g1ModEqOn W₀' (S (g1ModSmul c f)) (g1ModSmul c (S f))) ∧
      (∀ f g, g1ModEqOn Wₛ f g → g1ModEqOn Wₘ (S f) (S g)) ∧
      (∀ d f, g1ModIsAnalytic d W₀Big f → g1ModIsAnalytic d Wₛ (SI f)) ∧
      (∀ d f, g1ModIsAnalytic d Wₛ f →
        g1ModIsAnalytic d W₂' (SI (S f)) ∧ g1ModEqOn W₂' (SI (S f)) f) ∧
      (∀ d f, g1ModIsAnalytic d W₀Big f → g1ModEqOn Wₘ (S (SI f)) f) ∧
      (∀ d f g, g1ModIsAnalytic d Wₘ f → g1ModIsAnalytic d Wₘ g →
        g1ModEqOn Wₘ f g → g1ModEqOn W₂' (MInv d (SI f)) (MInv d (SI g)))

/-- Guarded G.1 semilinearity of the literal Volterra composition along a fixed flow. -/
def H3G1OnFixedVolterraFlowV1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} {D : Set ℂ} {V₀ V₁ V₂ V_B : Set G1Q} {rZ rΘ : ℝ}
    {B : E → ℂ → F1ZSym} {χ η : E → ℂ → G1Q → G1Q} {lam J : E → ℂ → G1Q → ℂ}
    {N : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {ψ : ℂ → E → F1ZSym → F1ZSym}
    {M : ℤ → G1ModForm → G1ModForm},
    IsOpen Ω → Convex ℝ D → 0 < rZ → 0 < rΘ →
    let U_B := g1Tube V_B rZ rΘ
    let U₁ := g1Tube V₁ rZ rΘ
    let U₂ := g1Tube V₂ rZ rΘ
    let W₁ := g1ConeDom V₁
    let W₂ := g1ConeDom V₂
    (∀ μ ∈ Ω, ∀ a ∈ D, g2IsTangentSkewOp U_B (B μ a)) →
    (∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((Ω ×ˢ D) ×ˢ U_B)) →
    (∀ (K_μ : Set E) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ Ω → IsCompact K_a → K_a ⊆ D → IsCompact K_U → K_U ⊆ U_B →
      ∃ C A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U
        (fun p => f1ToDrop 1 (B p.1 p.2)) C A) →
    (∀ μ ∈ Ω, g2IsTangentConeFlow D V₀ V₁ V₂ V_B (B μ) (χ μ) (η μ) (lam μ) (J μ)) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ V_B)) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × G1Q => η p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ V_B)) →
    AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ V_B) →
    AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ V_B) →
    H3BufGuard N W₂ W₂ φ M →
    (∀ μ ∈ Ω, ∀ m P, f1ZIsAnalytic m N P →
      f1ZIsAnalytic m U₂ (φ P) ∧
      (∀ a ∈ D, f1ZIsAnalytic m U₁ (ψ a μ P)) ∧
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => ψ p.1 μ P (m - (l : ℤ)) p.2.1 p.2.2) (D ×ˢ U₁)) ∧
      f1ZEqOn U₁ (ψ 0 μ P) (φ P) ∧
      (∀ a ∈ D, ∀ l : ℕ, ∀ pt ∈ U₁,
        deriv (fun u => ψ u μ P (m - (l : ℤ)) pt.1 pt.2) a =
          f1ZComm 1 m (B μ a) (ψ a μ P) (m - (l : ℤ)) pt.1 pt.2)) →
    let S := fun μ a f => g2TangentEvol (B μ) (χ μ) (η μ) (lam μ) (J μ) f a
    ∀ μ ∈ Ω, ∀ a ∈ D, H3BufGuard N W₂ W₁ (ψ a μ) (fun d f => S μ a (M d f))

/-- Guarded G.1 presentation of an operator-module semilinear map on a larger symbol source. -/
def H3PresentedGuardedModuleLargerSourceV1 : Prop :=
  ∀ {N : Set F1PhasePt} {Vsrc Vtgt : Set G1Q} {rs ss rt st : ℝ}
    {φ : F1ZSym → F1ZSym} {F : OpModSec → OpModSec},
    IsOpen Vsrc → IsOpen Vtgt →
    0 < rs → 0 < ss → 0 < rt → 0 < st →
    (IsOpen (g1Tube Vsrc rs ss) ∧ f1IsConic (g1Tube Vsrc rs ss)) →
    g1Tube Vsrc rs ss ⊆ N →
    (∀ m P, f1ZIsAnalytic m N P → f1ZIsAnalytic m (g1Tube Vtgt rt st) (φ P)) →
    h4IsOpModSemiOn N (h1SymbolCone Vsrc) (h1SymbolCone Vtgt)
      h4GermStdModAct h4GermStdModAct φ F →
    H3BufGuard N (g1ConeDom Vsrc) (g1ConeDom Vtgt) φ
      (fun d f => opModToH3Form d (F (opModOfH3Form d f)))

/-- Restrict a G.2 tangent cone flow to prescribed nested angular balls. -/
def H3PrescribedGeometricG2WindowsV1 : Prop :=
  ∀ {E : Type} [TopologicalSpace E] {μ₀ : E} {Ω : Set E}
    {V₀ V₁ V₂ V_B : Set G1Q} {R r c₀ c₁ c₂ : ℝ}
    {B : E → ℂ → F1ZSym} {χ η : E → ℂ → G1Q → G1Q} {lam J : E → ℂ → G1Q → ℂ},
    IsOpen Ω → μ₀ ∈ Ω → 0 < r → r < R →
    c₀ < c₁ → c₁ < c₂ → closedBall (0 : G1Q) c₂ ⊆ V₂ →
    let D := ball (0 : ℂ) R
    let D' := ball (0 : ℂ) r
    (∀ μ ∈ Ω, g2IsTangentConeFlow D V₀ V₁ V₂ V_B (B μ) (χ μ) (η μ) (lam μ) (J μ)) →
    ContinuousOn (fun p : E × ℂ × G1Q => χ p.1 p.2.1 p.2.2) (Ω ×ˢ D ×ˢ V_B) →
    ContinuousOn (fun p : E × ℂ × G1Q => η p.1 p.2.1 p.2.2) (Ω ×ˢ D ×ˢ V_B) →
    (∀ t ∈ closedBall (0 : ℂ) r, ∀ q ∈ V₂, χ μ₀ t q = χ μ₀ 0 q) →
    ∃ Ω' : Set E, IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      ∀ μ ∈ Ω', g2IsTangentConeFlow D' (ball 0 c₀) (ball 0 c₁) (ball 0 c₂) V_B
        (B μ) (χ μ) (η μ) (lam μ) (J μ)

/-- Combined Volterra collar, fixed-flow G.1 guard, presented-module guard,
and prescribed geometric G.2 window restriction lemmas for H.3 fixed three-edge assembly. -/
def T_h_3_fixed_volterra_and_g1_buffers_v1 : Prop :=
  H3ExactVolterraBuffersV1 ∧
  H3G1OnFixedVolterraFlowV1 ∧
  H3PresentedGuardedModuleLargerSourceV1 ∧
  H3PrescribedGeometricG2WindowsV1

end ProjectiveTwistorEinsteinGerms.Cards
