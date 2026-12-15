module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Fixed-mark isometry is symmetric on marked Einstein germs (manuscript 168): if two marked
holomorphic Einstein germs with the same `Λ` are fixed-mark isometric from `g` to `h`, they are
fixed-mark isometric from `h` to `g`. -/
def T_2_4_fixed_mark_isometric_symm : Prop :=
  ∀ (Λ : ℂ) (g h : MetricField), IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ h →
    FixedMarkIsometric g h → FixedMarkIsometric h g

end ProjectiveTwistorEinsteinGerms.Cards
