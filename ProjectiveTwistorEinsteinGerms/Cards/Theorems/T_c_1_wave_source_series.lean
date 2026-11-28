module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The source part of the wave series of Lemma C.1 (manuscript 3002–3014): let `ε = ±1`,
`W = −εΔ_y`, and let `g` be holomorphic on `D_R^4` with `‖g‖ ≤ M` there. Then
`Q(x) = ∑_{l,j} (x^0)^{l+2j+2}/(l+2j+2)! · W^j ((∂_0^l g)(0, ·))(0, x^1, x^2, x^3)`
is holomorphic on `D_{R/256}^4`, and on `D_{R/256}^4` it satisfies `□ Q = ε⁻¹ g`,
`‖Q‖ ≤ R² M`, and on the slice `x^0 = 0`: `Q = 0` and `∂_0 Q = 0`. -/
def T_c_1_wave_source_series : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∀ (R M : ℝ) (g : C1Pt → ℂ), 0 < R → DifferentiableOn ℂ g (c1Polydisc R) →
      (∀ x ∈ c1Polydisc R, ‖g x‖ ≤ M) →
      ∀ Q : C1Pt → ℂ, Q = (fun x => ∑' p : ℕ × ℕ,
          (x 0) ^ (p.1 + 2 * p.2 + 2) / ((p.1 + 2 * p.2 + 2).factorial : ℂ) *
            ((c1WaveStep ε)^[p.2] (c1Slice ((c1D 0)^[p.1] g))) (c1AtTime 0 x)) →
        DifferentiableOn ℂ Q (c1Polydisc (R / 256)) ∧
        ∀ x ∈ c1Polydisc (R / 256), c1Box ε Q x = ε⁻¹ * g x ∧ ‖Q x‖ ≤ R ^ 2 * M ∧
          (x 0 = 0 → Q x = 0 ∧ c1D 0 Q x = 0)

end ProjectiveTwistorEinsteinGerms.Cards
