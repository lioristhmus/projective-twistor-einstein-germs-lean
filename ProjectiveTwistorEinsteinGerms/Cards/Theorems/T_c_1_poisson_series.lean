module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The Poisson series of the proof of Lemma C.1 (manuscript 2993–3000): for `ε = ±1` there
are `0 < c ≤ 1` and `C > 0` such that for every `T` holomorphic on `D_R^4` with `‖T‖ ≤ M`
there, the series `f = c1PoissonF ε T` is holomorphic on `D_{cR}^4`, solves
`Δ_y f = −2ε T_00(0, y)` there, and is bounded by `C R² M` there. -/
def T_c_1_poisson_series : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
      ∀ (R M : ℝ) (T : C1Field), 0 < R → DifferentiableOn ℂ T (c1Polydisc R) →
        (∀ x ∈ c1Polydisc R, ‖T x‖ ≤ M) →
          DifferentiableOn ℂ (c1PoissonF ε T) (c1Polydisc (c * R)) ∧
          (∀ x ∈ c1Polydisc (c * R),
            c1LapSpace (c1PoissonF ε T) x = -2 * ε * T (c1AtTime 0 x) 0 0) ∧
          (∀ x ∈ c1Polydisc (c * R), ‖c1PoissonF ε T x‖ ≤ C * R ^ 2 * M)

end ProjectiveTwistorEinsteinGerms.Cards
