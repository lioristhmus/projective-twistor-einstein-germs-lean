module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The wave series of the proof of Lemma C.1 (manuscript 3002–3014): for `ε = ±1` there are
`0 < c ≤ 1` and `C > 0` such that, whenever `T` is holomorphic and symmetric on `D_R^4` with
`‖T‖ ≤ M`, and the data `A = c1DataA ε T`, `B = c1DataB ε T` are holomorphic on `D_R^4` with
`‖A‖ ≤ N₁`, `‖B‖ ≤ N₂` there, the series `h̄ = c1HBar ε T` is holomorphic and symmetric on
`D_{cR}^4`, solves `□ h̄ = −2T` there, is bounded there by `C (N₁ + R N₂ + R² M)`, and on the
slice `x^0 = 0` of `D_{cR}^4` has `h̄ = A` and `∂_0 h̄ = B`. -/
def T_c_1_wave_series : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
      ∀ (R M N₁ N₂ : ℝ) (T : C1Field), 0 < R → DifferentiableOn ℂ T (c1Polydisc R) →
        IsC1Symmetric T (c1Polydisc R) →
        DifferentiableOn ℂ (c1DataA ε T) (c1Polydisc R) →
        DifferentiableOn ℂ (c1DataB ε T) (c1Polydisc R) →
        (∀ x ∈ c1Polydisc R, ‖T x‖ ≤ M) →
        (∀ x ∈ c1Polydisc R, ‖c1DataA ε T x‖ ≤ N₁) →
        (∀ x ∈ c1Polydisc R, ‖c1DataB ε T x‖ ≤ N₂) →
          DifferentiableOn ℂ (c1HBar ε T) (c1Polydisc (c * R)) ∧
          IsC1Symmetric (c1HBar ε T) (c1Polydisc (c * R)) ∧
          (∀ x ∈ c1Polydisc (c * R), ∀ a b,
            c1Box ε (c1Comp (c1HBar ε T) a b) x = -2 * T x a b) ∧
          (∀ x ∈ c1Polydisc (c * R), ‖c1HBar ε T x‖ ≤ C * (N₁ + R * N₂ + R ^ 2 * M)) ∧
          (∀ x ∈ c1Polydisc (c * R), x 0 = 0 →
            c1HBar ε T x = c1DataA ε T x ∧
              ∀ a b, c1D 0 (c1Comp (c1HBar ε T) a b) x = c1DataB ε T x a b)

end ProjectiveTwistorEinsteinGerms.Cards
