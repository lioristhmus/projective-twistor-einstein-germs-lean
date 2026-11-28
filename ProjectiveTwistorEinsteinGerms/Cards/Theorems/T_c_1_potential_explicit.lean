module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The explicit Poisson/wave potential `c1Potential ε` of the proof of Lemma C.1 has all
the properties `IsC1BoundedPotential` for some structural `c, C > 0`. -/
def T_c_1_potential_explicit : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ IsC1BoundedPotential ε (c1Potential ε) c C

end ProjectiveTwistorEinsteinGerms.Cards
