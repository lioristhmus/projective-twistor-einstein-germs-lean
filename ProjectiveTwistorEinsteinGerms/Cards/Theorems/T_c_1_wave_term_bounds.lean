module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Term bounds for the wave series of Lemma C.1: let `‖ε‖ ≤ 1` and let `g` be holomorphic on
`D_R^4` with `‖g‖ ≤ N` there. Then for every `x ∈ D_{R/256}^4`, with `z = (0, x^1, x^2, x^3)`
and `W = −εΔ_y`,
`|x^0|^{2j} ‖W^j g (z)‖ ≤ N (2j)! (1/16)^j` and
`|x^0|^{l+2j} ‖W^j (∂_0^l g)(0, ·)(z)‖ ≤ N l! (2j)! (1/4)^l (1/4)^j`. -/
def T_c_1_wave_term_bounds : Prop :=
  ∀ ε : ℂ, ‖ε‖ ≤ 1 → ∀ (R N : ℝ) (g : C1Pt → ℂ), 0 < R →
    DifferentiableOn ℂ g (c1Polydisc R) → (∀ x ∈ c1Polydisc R, ‖g x‖ ≤ N) →
    ∀ (j l : ℕ), ∀ x ∈ c1Polydisc (R / 256),
      ‖x 0‖ ^ (2 * j) * ‖(c1WaveStep ε)^[j] g (c1AtTime 0 x)‖ ≤
        N * ((2 * j).factorial : ℝ) * (1 / 16) ^ j ∧
      ‖x 0‖ ^ (l + 2 * j) * ‖(c1WaveStep ε)^[j] (c1Slice ((c1D 0)^[l] g)) (c1AtTime 0 x)‖ ≤
        N * (l.factorial : ℝ) * ((2 * j).factorial : ℝ) * (1 / 4) ^ l * (1 / 4) ^ j

end ProjectiveTwistorEinsteinGerms.Cards
