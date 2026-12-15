module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The image of the standard module generator is tested by the transported
coordinate derivatives and coordinate multiplication on the same tube. -/
def T_h_1_chosen_straightening_leading_v1 : Prop :=
  ∀ (V : Set G1Q) (rZ rTheta : ℝ) (B C : Fin 2 → F1ZSym) (f : G1ModForm),
    IsOpen V → IsPreconnected V → 0 < rZ → 0 < rTheta →
    let U := g1Tube V rZ rTheta
    let W := g1ConeDom V
    g1ModIsAnalytic 0 W f →
    (∀ k, g2IsTangentSkewOp U (B k)) →
    (∀ j, f1ZIsAnalytic 0 U (C j)) →
    (∀ j q, q ∈ V → f1Principal 0 (C j) (![0, q 0, q 1], ![1, 0, 0]) = q j) →
    (∀ k, g1ModEqOn W (g1Act 1 (B k) f) g1ModZero) →
    (∀ k j, f1ZEqOn U (f1ZComm 1 0 (B k) (C j)) (f1ZSmul (if k = j then 1 else 0) f1ZOne)) →
    (∀ p ∈ W, ∀ k, g1ModDq k (g1ModPiece f 0) p = 0) ∧
    (∀ p ∈ W, ∀ p' ∈ W, g1ModPiece f 0 p = g1ModPiece f 0 p')

end ProjectiveTwistorEinsteinGerms.Cards

end
