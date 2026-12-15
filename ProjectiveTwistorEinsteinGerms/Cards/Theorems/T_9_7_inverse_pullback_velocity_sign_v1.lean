module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Differentiating the pullback along the actual inverse changes the sign
of the moving-point velocity. The derivative on the right acts on the
pulled-back function at the actual moving target. -/
def T_9_7_inverse_pullback_velocity_sign_v1 : Prop :=
  ∀ (Φ I : ℂ × F1PhasePt → F1PhasePt) (q : F1PhasePt) (P : F1PhasePt → ℂ),
    let C := fun x : ℂ × F1PhasePt => (x.1, Φ x)
    let A := fun x : ℂ × F1PhasePt => P (I x)
    AnalyticAt ℂ Φ (0, q) → AnalyticAt ℂ I (C (0, q)) → AnalyticAt ℂ P q →
    (fun x => I (C x)) =ᶠ[𝓝 ((0 : ℂ), q)] (fun x => x.2) →
    AnalyticAt ℂ A (C (0, q)) ∧
      ∀ᶠ x in 𝓝 ((0 : ℂ), q),
        fderiv ℂ A (C x) (1, 0) =
          -fderiv ℂ A (C x) (0, fderiv ℂ Φ x (1, 0))

end ProjectiveTwistorEinsteinGerms.Cards

end
