module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Momentum-equivariance of a phase family makes its actual Liouville
velocity contraction degree one, with the same amplitude and scaling. -/
def T_9_7_liouville_velocity_homogeneous_v1 : Prop :=
  ∀ (F : ℂ × F1PhasePt → F1PhasePt),
    let scale := fun (b : ℂ) (q : F1PhasePt) => (q.1, b • q.2)
    let H := fun t : ℂ × F1PhasePt =>
      ∑ i : Fin 3, (F t).2 i * (fderiv ℂ F t (1, 0)).1 i
    (∀ (a b : ℂ) (q : F1PhasePt), b ≠ 0 → F (a, scale b q) = scale b (F (a, q))) →
    ∀ (a b : ℂ) (q : F1PhasePt), b ≠ 0 → H (a, scale b q) = b * H (a, q)

end ProjectiveTwistorEinsteinGerms.Cards

end
