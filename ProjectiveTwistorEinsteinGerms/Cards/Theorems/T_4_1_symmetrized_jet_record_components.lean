module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Componentwise bound for both free records of a jet whose slot-symmetrized averages are bounded. -/
def T_4_1_symmetrized_jet_record_components : Prop :=
  ∀ {r : ℕ} (J : HighestCurvature.Jet r) (M : ℝ),
    (0 ≤ M) →
    (∀ (w : Fin r → Index) (x y z t : Index),
      ‖((Nat.factorial r : ℂ))⁻¹ * ∑ κ : Equiv.Perm (Fin r), J (w ∘ ⇑κ) x y z t‖ ≤ M) →
    ((∀ a j : ℕ, ‖residuePlusComp r (HighestCurvature.plusInput J) a j‖ ≤ M) ∧
      ∀ a j : ℕ, ‖residueMinusComp r (HighestCurvature.minusInput J) a j‖ ≤ M)

end ProjectiveTwistorEinsteinGerms.Cards
