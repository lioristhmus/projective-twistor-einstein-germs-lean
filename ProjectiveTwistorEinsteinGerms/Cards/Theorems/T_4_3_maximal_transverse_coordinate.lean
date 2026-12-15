module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

/-- A one-dimensional incidence kernel projecting nontrivially to the
base admits one common marked coordinate, maximal in absolute value on
every projected kernel vector. This gives a target hit chart of radius 2. -/
def T_4_3_maximal_transverse_coordinate : Prop :=
  ∀ L : (MPt × (ℂ × ℂ)) →L[ℂ] (Fin 5 → ℂ),
    (∃ p : Index, ∀ v : MPt × (ℂ × ℂ), L v = 0 → v.1 p = 0 → v = 0) →
    ∃ p : Index, (∀ v : MPt × (ℂ × ℂ), L v = 0 → v.1 p = 0 → v = 0) ∧
      ∀ v : MPt × (ℂ × ℂ), L v = 0 → ∀ q : Index, ‖v.1 q‖ ≤ ‖v.1 p‖

end ProjectiveTwistorEinsteinGerms.Cards
