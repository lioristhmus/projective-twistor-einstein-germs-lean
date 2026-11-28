module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The solving and bound part of Lemma C.1 for the explicit potential: for `ε = ±1` there
are `c, C > 0` such that for every admissible source `S` on `D_R^4` (holomorphic, symmetric,
conserved) with `‖S‖ ≤ M` there, the explicit potential `c1Potential ε S` is holomorphic and
symmetric on `D_{cR}^4`, has linearized Ricci tensor `S` there, and is bounded by `C R² M`
there. -/
def T_c_1_potential_solves : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (R M : ℝ) (S : C1Field), 0 < R → IsC1Source ε R S →
        (∀ x ∈ c1Polydisc R, ‖S x‖ ≤ M) →
          DifferentiableOn ℂ (c1Potential ε S) (c1Polydisc (c * R)) ∧
          IsC1Symmetric (c1Potential ε S) (c1Polydisc (c * R)) ∧
          (∀ x ∈ c1Polydisc (c * R), c1LinRicci ε (c1Potential ε S) x = S x) ∧
          (∀ x ∈ c1Polydisc (c * R), ‖c1Potential ε S x‖ ≤ C * R ^ 2 * M)

end ProjectiveTwistorEinsteinGerms.Cards
