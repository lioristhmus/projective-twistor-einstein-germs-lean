module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_ordered_laurent_faces
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_laurent_split_identity
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_contact_repair_ordered_laurent_faces_v1.main
    (split : T_p1p1_cech_laurent_split_identity)    (k : ℕ) (r R : ℝ) (hr : 1 < r) (hR : r < R)
    (c012 c013 c023 c123 : ℂ → ℂ)
    (hol : DifferentiableOn ℂ (fun w => c023 w - c013 w)
      {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
    (z : ℂ) (lo : r⁻¹ < ‖z‖) (hi : ‖z‖ < r)
    (closedFace : c123 z - c023 z + c013 z - c012 z = 0) :
    let F := fun w => c023 w - c013 w
    let b01 := p1LaurentNorth r F z
    let south := fun u : ℂ => u ^ (k + 1) * p1LaurentSouth r F u
    let b23 := z ^ k * south z⁻¹
    let b12 := c012 z - b01
    let b03 := b01 - c013 z
    b12 + b01 = c012 z ∧ -b03 + b01 = c013 z ∧
      b23 - b03 = c023 z ∧ b23 + b12 = c123 z := by
  let F := fun w => c023 w - c013 w
  have hz : z ≠ 0 := by
    intro he
    subst z
    simpa using (lt_trans (inv_pos.mpr (lt_trans zero_lt_one hr)) lo)
  have hp : z ^ k * (z⁻¹ ^ (k + 1) * p1LaurentSouth r F z⁻¹) =
      z⁻¹ * p1LaurentSouth r F z⁻¹ := by
    rw [pow_succ, inv_pow]
    simp [← mul_assoc, hz]
  have h := split F r R hr hR hol z lo hi
  change c023 z - c013 z = _ at h
  dsimp only
  change (c012 z - p1LaurentNorth r F z) + _ = _ ∧ _ ∧ _ ∧ _
  constructor
  · exact sub_add_cancel _ _
  constructor
  · linear_combination
  constructor
  · rw [hp]
    linear_combination -h
  · rw [hp]
    linear_combination -closedFace - h

theorem S_5_contact_repair_ordered_laurent_faces_v1 (h1 : T_p1p1_cech_laurent_split_identity) : T_5_contact_repair_ordered_laurent_faces :=
  @S_5_contact_repair_ordered_laurent_faces_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
