module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Metric
open scoped Matrix

/-- H.4 and J.6, on one fibre. Compare a sheaf quantization with inverse
to any forward quantization of the same pointed phase germ. The normalized
unit is independent of the angular restriction. On each connected angular
patch and its actual image, a common nonzero mark determines both module
maps up to this very unit and its adjoint. Neither the inverse phase nor
the forward phase is required to carry one full tube onto another. -/
def T_9_12_mixed_framed_v1 : Prop :=
  ∀ (Vs Vt : Set H3ModQ) (q₀ : H3ModQ) (zs hs zt ht : ℝ)
    (G H : F1PhasePt → F1PhasePt) (χ η : H3ModQ → H3ModQ) (lam : H3ModQ → ℂ)
    (A R : F1ZSym → F1ZSym),
    let T := h3Tube Vt zt ht
    let S := h3Tube Vs zs hs
    let axis := h1ChosenStraighteningAxisV1
    IsOpen Vt → q₀ ∈ Vt → 0 < zt → 0 < ht →
    AnalyticOnNhd ℂ G T → AnalyticOnNhd ℂ H S →
    AnalyticOnNhd ℂ χ Vt → AnalyticOnNhd ℂ η Vs →
    (∀ q ∈ Vt, χ q ∈ Vs ∧ η (χ q) = q ∧ lam q ≠ 0) →
    MapsTo G T S → (∀ p ∈ T, H (G p) = p) →
    (∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → G (p.1,c • p.2) = ((G p).1,c • (G p).2)) →
    (∀ q ∈ Vt, ∀ t : ℂ, t ≠ 0 → G (axis q t) = axis (χ q) (lam q * t)) →
    f1IsSheafLocalOpMap S T A G → f1IsSheafLocalOpMap T S R H →
    (∀ V₁ V₂, IsOpen V₁ → f1IsConic V₁ → V₁ ⊆ S →
      IsOpen V₂ → f1IsConic V₂ → V₂ ⊆ T →
      MapsTo G V₂ V₁ → MapsTo H V₁ V₂ →
      (∀ m P, f1ZIsAnalytic m V₁ P → f1ZEqOn V₁ (R (A P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V₂ Q → f1ZEqOn V₂ (A (R Q)) Q)) →
    ∀ (D U : Set F1PhasePt) (F : F1PhasePt → F1PhasePt) (K : F1ZSym → F1ZSym),
      IsOpen U → f1IsConic U → U ⊆ T → axis q₀ 1 ∈ U →
      EqOn F G U → MapsTo F U D → f1IsSheafLocalOpMap D U K F →
      ∃ P : F1ZSym,
        g5IsNormalizedUnitary U P ∧
        (∀ W Z, IsOpen W → f1IsConic W → IsOpen Z → f1IsConic Z → Z ⊆ U →
          MapsTo G Z W → ∀ m L, f1ZIsAnalytic m W L →
          f1ZIsAnalytic m Z (A L) ∧ f1ZIsAnalytic m Z (K L) ∧
          f1ZEqOn Z (K L) (g5Ad P m (A L))) ∧
        (∀ I, IsOpen I → f1IsConic I → I ⊆ U →
          IsOpen (G '' I) ∧ f1IsConic (G '' I) ∧ G '' I ⊆ S ∩ D ∧
          MapsTo H (G '' I) I ∧ (∀ p ∈ G '' I, G (H p) = p) ∧
          ∀ Q, g5IsNormalizedUnitary I Q →
            (∀ m L, f1ZIsAnalytic m (G '' I) L → f1ZEqOn I (K L) (g5Ad Q m (A L))) →
            f1ZEqOn I Q P) ∧
        (∃ ρ a b : ℝ, 0 < ρ ∧ ball q₀ ρ ⊆ Vt ∧ 0 < a ∧ a ≤ zt ∧ 0 < b ∧ b ≤ ht ∧
          h3Tube (ball q₀ ρ) a b ⊆ U) ∧
        ∀ (Y : Set H3ModQ) (z h : ℝ),
          let X := χ '' Y
          IsOpen Y → IsPreconnected Y → Y ⊆ Vt → q₀ ∈ Y →
          0 < z → 0 < h → h3Tube Y z h ⊆ U →
          IsOpen X ∧ IsPreconnected X ∧ χ q₀ ∈ X ∧ X ⊆ Vs ∧ MapsTo η X Y ∧
          ∀ (r t : ℝ) (B B' C C' : OpModSec → OpModSec),
            0 < r → 0 < t →
            h4IsOpModSemiOn (h3Tube X r t) (h1SymbolCone X) (h1SymbolCone Y)
              h4GermStdModAct h4GermStdModAct A B →
            h4IsOpModSemiOn (h3Tube X r t) (h1SymbolCone X) (h1SymbolCone Y)
              h4GermStdModAct h4GermStdModAct K B' →
            h4IsOpModSemiOn (h3Tube Y z h) (h1SymbolCone Y) (h1SymbolCone X)
              h4GermStdModAct h4GermStdModAct R C →
            (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
              opModEqOn (h1SymbolCone X) (C (B v)) v) →
            (∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
              opModEqOn (h1SymbolCone Y) (B (C w)) w) →
            (∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
              opModIsAnalytic d (h1SymbolCone X) (C' w) ∧
              opModEqOn (h1SymbolCone Y) (B' (C' w)) w) →
            opModPrincipal 0 (B opModGen0) (q₀ 0,q₀ 1) 1 ≠ 0 →
            opModPrincipal 0 (B' opModGen0) (q₀ 0,q₀ 1) 1 =
              opModPrincipal 0 (B opModGen0) (q₀ 0,q₀ 1) 1 →
            (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
              opModEqOn (h1SymbolCone Y) (B' v) (h4GermStdModAct P (B v))) ∧
            (∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
              opModEqOn (h1SymbolCone X) (C' w) (C (h4GermStdModAct (f1ZAdjoint 0 P) w))) ∧
            ∀ u ∈ h1SymbolCone Y, opModPrincipal 0 (B' opModGen0) u.1 u.2 =
              opModPrincipal 0 (B opModGen0) u.1 u.2

end ProjectiveTwistorEinsteinGerms.Cards
end
