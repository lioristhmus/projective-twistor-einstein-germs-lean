module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Components versus evaluation norm, both chiralities, total degree `2r + 4`:
every component is at most `2^(r+2) ‖U‖_ev`, and if every component is at most `K` then
`‖U‖_ev ≤ 2^(r+2) K`. -/
def T_3_1_residue_component_ev_bounds : Prop :=
  (∀ (r : ℕ) (U : Spinor.FreePlus ℂ r),
    (∀ a j : ℕ, ‖residuePlusComp r U a j‖ ≤ 2 ^ (r + 2) * residueEvNormPlus r U) ∧
    ∀ K : ℝ, (∀ a j : ℕ, ‖residuePlusComp r U a j‖ ≤ K) →
      residueEvNormPlus r U ≤ 2 ^ (r + 2) * K) ∧
  (∀ (r : ℕ) (U : Spinor.FreeMinus ℂ r),
    (∀ a j : ℕ, ‖residueMinusComp r U a j‖ ≤ 2 ^ (r + 2) * residueEvNormMinus r U) ∧
    ∀ K : ℝ, (∀ a j : ℕ, ‖residueMinusComp r U a j‖ ≤ K) →
      residueEvNormMinus r U ≤ 2 ^ (r + 2) * K)

end ProjectiveTwistorEinsteinGerms.Cards
