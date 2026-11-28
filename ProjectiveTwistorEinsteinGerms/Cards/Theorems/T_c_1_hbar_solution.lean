module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The trace-reversed potential of the proof of Lemma C.1 (manuscript 2960–3014): for
`ε = ±1` there are `0 < c ≤ 1` and `C > 0` such that for every `T` holomorphic and symmetric
on `D_R^4`, divergence free there (`∂^a T_ab = 0`) and bounded by `M` there, the series
`h̄ = c1HBar ε T` is holomorphic and symmetric on `D_{cR}^4` and satisfies there the de Donder
gauge `∂^a h̄_ab = 0`, the wave equation `□ h̄_ab = −2 T_ab` and the bound `‖h̄‖ ≤ C R² M`. -/
def T_c_1_hbar_solution : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
      ∀ (R M : ℝ) (T : C1Field), 0 < R → DifferentiableOn ℂ T (c1Polydisc R) →
        IsC1Symmetric T (c1Polydisc R) → (∀ x ∈ c1Polydisc R, ∀ b, c1Div ε T b x = 0) →
        (∀ x ∈ c1Polydisc R, ‖T x‖ ≤ M) →
          DifferentiableOn ℂ (c1HBar ε T) (c1Polydisc (c * R)) ∧
          IsC1Symmetric (c1HBar ε T) (c1Polydisc (c * R)) ∧
          (∀ x ∈ c1Polydisc (c * R), ∀ b, c1Div ε (c1HBar ε T) b x = 0) ∧
          (∀ x ∈ c1Polydisc (c * R), ∀ a b,
            c1Box ε (c1Comp (c1HBar ε T) a b) x = -2 * T x a b) ∧
          (∀ x ∈ c1Polydisc (c * R), ‖c1HBar ε T x‖ ≤ C * R ^ 2 * M)

end ProjectiveTwistorEinsteinGerms.Cards
