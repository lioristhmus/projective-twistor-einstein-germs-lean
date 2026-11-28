module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Taylor expansion in the time variable: if `g` is holomorphic on the polydisc `D_R^4`, then
at every `x ∈ D_R^4` the series `∑_l (x^0)^l / l! · (∂_0^l g)(0, x^1, x^2, x^3)` converges to
`g x`. -/
def T_c_1_time_taylor : Prop :=
  ∀ (R : ℝ) (g : C1Pt → ℂ), DifferentiableOn ℂ g (c1Polydisc R) → ∀ x ∈ c1Polydisc R,
    HasSum (fun l : ℕ => (x 0) ^ l / (l.factorial : ℂ) * (c1D 0)^[l] g (c1AtTime 0 x)) (g x)

end ProjectiveTwistorEinsteinGerms.Cards
