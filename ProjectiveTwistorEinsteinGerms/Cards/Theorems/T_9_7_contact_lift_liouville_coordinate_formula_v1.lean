module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Coordinate expression for the two Liouville evaluations of a contact
lift. Each side is read separately so the same identity can be used with
contact preservation only through finite amplitude order. -/
def T_9_7_contact_lift_liouville_coordinate_formula_v1 : Prop :=
  ∀ (A : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt), q ∈ f1ConicSector →
    let z := f1PhaseToContact q
    let F := f1ContactSymplect A c
    DifferentiableAt ℂ A z → DifferentiableAt ℂ F q →
    ∀ v : F1PhasePt,
      let dz := fderiv ℂ f1PhaseToContact q v
      let du := fderiv ℂ A z dz
      ((∑ i : Fin 3, (F q).2 i * (fderiv ℂ F q v).1 i) =
        ((c z)⁻¹ * q.2 0) * k5Alpha (A z) du) ∧
      (∑ i : Fin 3, q.2 i * v.1 i) = q.2 0 * k5Alpha z dz

end ProjectiveTwistorEinsteinGerms.Cards

end
