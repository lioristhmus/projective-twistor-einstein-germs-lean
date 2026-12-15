module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The buffered exact triple comparison on analytic sections. The reverse
returns sections on the smaller starting cone. The order index records
the presentation of each section in local G.1 coefficients. -/
def T_h_3_buffered_guarded_module_triple_on_operator_parent_v1 : Prop :=
    ∀ (V_i0 V_i V_j V_k0 V_k : Set G1Q)
      (rZ_i0 rTheta_i0 rZ_i rTheta_i rZ_j rTheta_j rZ_k0 rTheta_k0 rZ_k rTheta_k : ℝ)
      (φij φjk φik φikInv : F1ZSym → F1ZSym)
      (Eij Ejk Eik EikInv : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Cijk : F1ZSym) (N_i : Set F1PhasePt)
      (τij τjk τik τikInv : ℤ → G1ModForm → G1ModForm)
      (pt₀ : G1ModPt) (q_j : G1Q) (s_ij s_jk s_ik : ℂ),
      IsOpen V_i0 → IsOpen V_i → V_i0 ⊆ V_i →
      IsOpen V_j →
      IsOpen V_k0 → IsPreconnected V_k0 → V_k0.Nonempty → IsOpen V_k → V_k0 ⊆ V_k →
      0 < rZ_i0 → 0 < rTheta_i0 → rZ_i0 ≤ rZ_i → rTheta_i0 ≤ rTheta_i →
      0 < rZ_j → 0 < rTheta_j →
      0 < rZ_k0 → 0 < rTheta_k0 → rZ_k0 ≤ rZ_k → rTheta_k0 ≤ rTheta_k →
      pt₀ ∈ g1ConeDom V_i0 → q_j ∈ V_j →
      let U_i := g1Tube V_i rZ_i rTheta_i
      let U_j := g1Tube V_j rZ_j rTheta_j
      let U_k0 := g1Tube V_k0 rZ_k0 rTheta_k0
      let U_k := g1Tube V_k rZ_k rTheta_k
      let W_i0 := g1ConeDom V_i0
      let W_i := g1ConeDom V_i
      let W_j := g1ConeDom V_j
      let W_k0 := g1ConeDom V_k0
      let W_k := g1ConeDom V_k
      let Guard := fun (U_src : Set F1PhasePt) (W_src W_tgt : Set G1ModPt)
          (φ : F1ZSym → F1ZSym) (τ : ℤ → G1ModForm → G1ModForm) =>
          (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
            g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ d f) (τ d g)) ∧
          (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ d f)) ∧
          (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
            g1ModEqOn W_tgt (τ d (g1ModAdd f g)) (g1ModAdd (τ d f) (τ d g))) ∧
          (∀ d c f, g1ModIsAnalytic d W_src f →
            g1ModEqOn W_tgt (τ d (g1ModSmul c f)) (g1ModSmul c (τ d f))) ∧
          (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
            g1ModEqOn W_tgt (τ (m+d) (g1Act m P f)) (g1Act m (φ P) (τ d f)))
      U_i ⊆ N_i →
      f1IsLocalOpMap U_j N_i φij Eij →
      f1IsLocalOpMap U_k U_j φjk Ejk →
      f1IsLocalOpMap U_k N_i φik Eik →
      f1IsLocalOpMap N_i U_k0 φikInv EikInv →
      (∀ m P, f1ZIsAnalytic m U_k P → f1ZEqOn U_k0 (φikInv (φik P)) P) →
      f1ZIsAnalytic 0 N_i Cijk →
      f1FirstUnitClass N_i Cijk →
      f1ZEqOn N_i (f1ZProd 0 0 (f1ZAdjoint 0 Cijk) Cijk) f1ZOne →
      f1ZEqOn N_i (f1ZProd 0 0 Cijk (f1ZAdjoint 0 Cijk)) f1ZOne →
      (∀ m P, f1ZIsAnalytic m U_k P →
        f1ZEqOn N_i (φij (φjk P))
          (f1ZProd m 0 (f1ZProd 0 m Cijk (φik P)) (f1ZAdjoint 0 Cijk))) →
      Guard U_j W_j W_i φij τij →
      Guard U_k W_k W_j φjk τjk →
      Guard U_k W_k W_i φik τik →
      (∀ d f g, g1ModIsAnalytic d W_k0 f → g1ModIsAnalytic d W_k0 g →
        g1ModEqOn W_k0 f g → g1ModEqOn W_i0 (τik d f) (τik d g)) →
      Guard N_i W_i W_k0 φikInv τikInv →
      (∀ d f, g1ModIsAnalytic d W_i f → g1ModEqOn W_i0 (τik d (τikInv d f)) f) →
      (∀ f, g1ModIsAnalytic 0 W_j f → τij 0 f 0 pt₀.1 pt₀.2 = s_ij * f 0 q_j 1) →
      s_ij ≠ 0 → s_jk ≠ 0 → s_ij * s_jk = s_ik →
      g3LeadingCoeff (τij 0) pt₀ = s_ij →
      g3LeadingCoeff (τjk 0) (q_j, 1) = s_jk →
      g3LeadingCoeff (τik 0) pt₀ = s_ik →
      ∀ d f, g1ModIsAnalytic d W_k f →
        g1ModEqOn W_i0 (τij d (τjk d f)) (g3ActDeg0 Cijk (τik d f))

end ProjectiveTwistorEinsteinGerms.Cards
