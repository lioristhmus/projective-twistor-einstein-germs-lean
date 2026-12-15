module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Locality on every open conic subwindow of a fixed two-arrow word.
The intermediate window is the preimage in the same given chart, not a
different chart. It may depend on the parameter fibre; joint analytic
transport is a separate, product-window assertion. -/
def T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1 : Prop :=
  ∀ (Us Um Ut : Set F1PhasePt)
    (A P : F1ZSym → F1ZSym) (a b c : F1PhasePt → F1PhasePt),
    IsOpen Um → f1IsConic Um → ContinuousOn a Um →
    (∀ q ∈ Um, ∀ t : ℂ, t ≠ 0 →
      a (q.1, t • q.2) = ((a q).1, t • (a q).2)) →
    Set.MapsTo b Ut Um → Set.EqOn (fun q => a (b q)) c Ut →
    f1IsSheafLocalOpMap Us Um A a → f1IsSheafLocalOpMap Um Ut P b →
    f1IsSheafLocalOpMap Us Ut (fun Q => P (A Q)) c

end ProjectiveTwistorEinsteinGerms.Cards

end
