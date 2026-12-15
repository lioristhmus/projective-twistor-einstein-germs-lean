module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- An equality of two sheaf-local filtered maps over the same classical
phase, checked on symbols defined on the parent, holds on each mapped conic
open subpair. In particular, the subpair input need not extend analytically. -/
def T_9_7_sheaf_comparison_by_parent_v1 : Prop :=
  ∀ (U_src U_tgt : Set F1PhasePt) (Φ : F1PhasePt → F1PhasePt) (F G : F1ZSym → F1ZSym),
    IsOpen U_src → f1IsConic U_src → U_src ⊆ f1ConicSector →
    ContinuousOn Φ U_tgt →
    (∀ q ∈ U_tgt, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2)) →
    f1IsSheafLocalOpMap U_src U_tgt F Φ → f1IsSheafLocalOpMap U_src U_tgt G Φ →
    (∀ m P, f1ZIsAnalytic m U_src P → f1ZEqOn U_tgt (F P) (G P)) →
    ∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
      MapsTo Φ V_tgt V_src → ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (F P) (G P)

end ProjectiveTwistorEinsteinGerms.Cards

end
