module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_flat_linear

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Analytic uniqueness for the wave equation on a polydisc (manuscript 2987): a
holomorphic solution of `□ u = 0` on `D_R^4` whose value and time derivative vanish on
the slice `x^0 = 0` vanishes on all of `D_R^4`. -/
def T_c_1_wave_uniqueness : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∀ (R : ℝ) (u : C1Pt → ℂ), 0 < R → DifferentiableOn ℂ u (c1Polydisc R) →
      (∀ x ∈ c1Polydisc R, c1Box ε u x = 0) →
      (∀ x ∈ c1Polydisc R, x 0 = 0 → u x = 0 ∧ c1D 0 u x = 0) →
        ∀ x ∈ c1Polydisc R, u x = 0

end ProjectiveTwistorEinsteinGerms.Cards
