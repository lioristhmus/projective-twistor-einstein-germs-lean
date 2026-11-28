module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech_split

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (moser-field, Checks.ContactRepairLaurentFaces.contactRepairOrderedLaurentFaces): the Laurent splitting of one face difference gives edge values satisfying the four ordered face equations of a closed face. -/
def T_5_contact_repair_ordered_laurent_faces : Prop :=
  ∀ (k : ℕ) (r R : ℝ),
    (1 < r) →
    (r < R) →
    ∀ (c012 c013 c023 c123 : ℂ → ℂ),
    (DifferentiableOn ℂ (fun w => c023 w - c013 w)
      {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) →
    ∀ (z : ℂ),
    (r⁻¹ < ‖z‖) →
    (‖z‖ < r) →
    (c123 z - c023 z + c013 z - c012 z = 0) →
    (let F := fun w => c023 w - c013 w
    let b01 := p1LaurentNorth r F z
    let south := fun u : ℂ => u ^ (k + 1) * p1LaurentSouth r F u
    let b23 := z ^ k * south z⁻¹
    let b12 := c012 z - b01
    let b03 := b01 - c013 z
    b12 + b01 = c012 z ∧ -b03 + b01 = c013 z ∧
      b23 - b03 = c023 z ∧ b23 + b12 = c123 z)

end ProjectiveTwistorEinsteinGerms.Cards
