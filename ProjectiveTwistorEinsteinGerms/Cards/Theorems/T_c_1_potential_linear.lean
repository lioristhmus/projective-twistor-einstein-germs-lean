module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Complex linearity of the explicit potential of Lemma C.1 (`ε = ±1`): there is `c > 0` such
that for admissible sources `S`, `S'` on `D_R^4` and `z, z' ∈ ℂ`,
`G(z S + z' S') = z G S + z' G S'` at every point of `D_{cR}^4`, where `G = c1Potential ε`. -/
def T_c_1_potential_linear : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∃ c : ℝ, 0 < c ∧
      ∀ (R : ℝ) (S S' : C1Field) (z z' : ℂ), 0 < R → IsC1Source ε R S →
          IsC1Source ε R S' →
            ∀ x ∈ c1Polydisc (c * R),
              c1Potential ε (z • S + z' • S') x =
                z • c1Potential ε S x + z' • c1Potential ε S' x

end ProjectiveTwistorEinsteinGerms.Cards
