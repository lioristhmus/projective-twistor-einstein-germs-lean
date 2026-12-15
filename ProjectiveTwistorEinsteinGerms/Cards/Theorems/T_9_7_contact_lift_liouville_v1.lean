module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- The normalized contact multiplier is inverted in the phase lift. The
result preserves the cotangent Liouville form, including its sign and scale. -/
def T_9_7_contact_lift_liouville_v1 : Prop :=
  ∀ (A : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt), q ∈ f1ConicSector →
    let z := f1PhaseToContact q
    let F := f1ContactSymplect A c
    DifferentiableAt ℂ A z → DifferentiableAt ℂ F q → c z ≠ 0 →
    (∀ w, k5AlphaCLM (A z) (fderiv ℂ A z w) = c z * k5AlphaCLM z w) →
    ∀ v : F1PhasePt,
      (∑ i : Fin 3, (F q).2 i * (fderiv ℂ F q v).1 i) = ∑ i : Fin 3, q.2 i * v.1 i

end ProjectiveTwistorEinsteinGerms.Cards

end
