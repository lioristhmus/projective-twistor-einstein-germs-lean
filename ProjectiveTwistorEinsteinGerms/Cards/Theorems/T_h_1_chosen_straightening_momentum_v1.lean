module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The images of the standard coordinate operators under the same local
quantization of an angle-preserving standard phase. -/
def T_h_1_chosen_straightening_momentum_v1 : Prop :=
  ∀ (U_s : Set F1PhasePt) (V : Set H3ModQ) (rZ rTheta : ℝ)
    (Φ : F1PhasePt → F1PhasePt) (ψ : F1ZSym → F1ZSym),
    IsOpen U_s → f1IsConic U_s → IsOpen V → 0 < rZ → 0 < rTheta →
    let U := h3Tube V rZ rTheta
    Set.MapsTo Φ U U_s → f1IsLocalOpMap U_s U ψ (fun f p => f (Φ p)) →
    (∀ q ∈ V, ∀ r : ℂ, r ≠ 0 → ∃ r' : ℂ,
      Φ (h1ChosenStraighteningAxisV1 q r) = h1ChosenStraighteningAxisV1 q r') →
    let B := fun k : Fin 2 => ψ (g1OpDq k)
    let C := fun j : Fin 2 => ψ (f1ZCoordY j.succ)
    (∀ k, g2IsTangentSkewOp U (B k)) ∧
    (∀ j, f1ZIsAnalytic 0 U (C j)) ∧
    (∀ j q, q ∈ V → f1Principal 0 (C j) (h1ChosenStraighteningAxisV1 q 1) = q j) ∧
    (∀ k j, f1ZEqOn U (f1ZComm 1 0 (B k) (C j)) (f1ZSmul (if k = j then 1 else 0) f1ZOne))

end ProjectiveTwistorEinsteinGerms.Cards

end
