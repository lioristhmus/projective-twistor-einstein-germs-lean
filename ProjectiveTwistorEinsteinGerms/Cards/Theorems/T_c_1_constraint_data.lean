module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The initial data of the proof of Lemma C.1 (manuscript 2962–2986): for `ε = ±1` there
are `0 < c ≤ 1` and `C > 0` such that for every `T` holomorphic on `D_R^4` with `‖T‖ ≤ M`
there, the data `A = c1DataA ε T` and `B = c1DataB ε T` are holomorphic on `D_{cR}^4`,
bounded there by `C R² M` and `C R M`, and satisfy there the two gauge constraints
`ε⁻¹ B_0b + ∂_i A_ib = 0` and `−Δ_y A_0b − 2 T_0b(0, y) + ∂_i B_ib = 0`
(sums over the spatial indices `i = 1, 2, 3`). -/
def T_c_1_constraint_data : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
      ∀ (R M : ℝ) (T : C1Field), 0 < R → DifferentiableOn ℂ T (c1Polydisc R) →
        (∀ x ∈ c1Polydisc R, ‖T x‖ ≤ M) →
          DifferentiableOn ℂ (c1DataA ε T) (c1Polydisc (c * R)) ∧
          DifferentiableOn ℂ (c1DataB ε T) (c1Polydisc (c * R)) ∧
          (∀ x ∈ c1Polydisc (c * R), ‖c1DataA ε T x‖ ≤ C * R ^ 2 * M) ∧
          (∀ x ∈ c1Polydisc (c * R), ‖c1DataB ε T x‖ ≤ C * R * M) ∧
          (∀ x ∈ c1Polydisc (c * R), ∀ b, c1EtaInv ε 0 * c1DataB ε T x 0 b +
            ∑ i : Fin 3, c1D i.succ (c1Comp (c1DataA ε T) i.succ b) x = 0) ∧
          (∀ x ∈ c1Polydisc (c * R), ∀ b,
            -c1LapSpace (c1Comp (c1DataA ε T) 0 b) x - 2 * T (c1AtTime 0 x) 0 b +
              ∑ i : Fin 3, c1D i.succ (c1Comp (c1DataB ε T) i.succ b) x = 0)

end ProjectiveTwistorEinsteinGerms.Cards
