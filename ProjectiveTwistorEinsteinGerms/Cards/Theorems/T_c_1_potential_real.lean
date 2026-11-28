module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Reality of the explicit potential of Lemma C.1 in Lorentzian signature `ε = -1`: there is
`c > 0` such that for an admissible source `S` on `D_R^4` whose components are real at the real
points of `D_R^4`, the components of `c1Potential (-1) S` are real at the real points of
`D_{cR}^4`. -/
def T_c_1_potential_real : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (R : ℝ) (S : C1Field), 0 < R → IsC1Source (-1) R S →
      (∀ y : Fin 4 → ℝ, c1RealPt y ∈ c1Polydisc R → ∀ a b, (S (c1RealPt y) a b).im = 0) →
        ∀ y : Fin 4 → ℝ, c1RealPt y ∈ c1Polydisc (c * R) →
          ∀ a b, (c1Potential (-1) S (c1RealPt y) a b).im = 0

end ProjectiveTwistorEinsteinGerms.Cards
