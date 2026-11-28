module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The tangential initial velocities of the proof of Lemma C.1 (manuscript 2967–2973): if
`T` is holomorphic on `D_R^4` (`R > 0`) with `‖T‖ ≤ M` there, then `B_12`, `B_13`, `B_11` are
holomorphic on `D_R^4`; there `∂_1 B_12 = 2 T_02(0, y)`, `∂_1 B_13 = 2 T_03(0, y)` and
`∂_1 B_11 = 2 T_01(0, y) - ∂_2 B_12 - ∂_3 B_13`; and on `D_{R/2}^4`,
`‖B_12‖, ‖B_13‖ ≤ R M` and `‖B_11‖ ≤ 5 R M`. -/
def T_c_1_dataB_tangential : Prop :=
  ∀ (R M : ℝ) (T : C1Field), 0 < R → DifferentiableOn ℂ T (c1Polydisc R) →
    (∀ x ∈ c1Polydisc R, ‖T x‖ ≤ M) →
      DifferentiableOn ℂ (c1DataB12 T) (c1Polydisc R) ∧
      DifferentiableOn ℂ (c1DataB13 T) (c1Polydisc R) ∧
      DifferentiableOn ℂ (c1DataB11 T) (c1Polydisc R) ∧
      (∀ x ∈ c1Polydisc R, c1D 1 (c1DataB12 T) x = 2 * T (c1AtTime 0 x) 0 2) ∧
      (∀ x ∈ c1Polydisc R, c1D 1 (c1DataB13 T) x = 2 * T (c1AtTime 0 x) 0 3) ∧
      (∀ x ∈ c1Polydisc R, c1D 1 (c1DataB11 T) x =
        2 * T (c1AtTime 0 x) 0 1 - c1D 2 (c1DataB12 T) x - c1D 3 (c1DataB13 T) x) ∧
      (∀ x ∈ c1Polydisc (R / 2), ‖c1DataB12 T x‖ ≤ R * M ∧ ‖c1DataB13 T x‖ ≤ R * M ∧
        ‖c1DataB11 T x‖ ≤ 5 * R * M)

end ProjectiveTwistorEinsteinGerms.Cards
