module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Term bounds for the Poisson series of the proof of Lemma C.1 (manuscript 2997–3000):
if `g` is holomorphic on `D_R^4` with `‖g‖ ≤ M` there (`R > 0`), then for every `j` and every
`x ∈ D_{R/16}^4`, `‖I_1^{2j} (Δ')^j g (x)‖ ≤ 4 M (1/2)^j` and
`‖I_1^{2j+2} (Δ')^j g (x)‖ ≤ 4 M (R/16)^2 (1/2)^j` (`Δ' = ∂_2² + ∂_3²`). -/
def T_c_1_poisson_bounds : Prop :=
  ∀ (R M : ℝ) (g : C1Pt → ℂ), 0 < R → DifferentiableOn ℂ g (c1Polydisc R) →
    (∀ x ∈ c1Polydisc R, ‖g x‖ ≤ M) →
      ∀ (j : ℕ), ∀ x ∈ c1Polydisc (R / 16),
        ‖(c1I1^[2 * j] (c1LapTan^[j] g)) x‖ ≤ 4 * M * (1 / 2) ^ j ∧
        ‖(c1I1^[2 * j + 2] (c1LapTan^[j] g)) x‖ ≤ 4 * M * (R / 16) ^ 2 * (1 / 2) ^ j

end ProjectiveTwistorEinsteinGerms.Cards
