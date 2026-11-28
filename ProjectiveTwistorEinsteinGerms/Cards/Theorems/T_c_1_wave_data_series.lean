module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_potential

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The homogeneous-data part of the wave series of Lemma C.1 (manuscript 3002–3014): let
`ε = ±1`, `W = −εΔ_y`, and let `g_A`, `g_B` be holomorphic on `D_R^4` with `‖g_A‖ ≤ N₁`,
`‖g_B‖ ≤ N₂` there. Then
`S(x) = ∑_j ((x^0)^{2j}/(2j)! · W^j g_A + (x^0)^{2j+1}/(2j+1)! · W^j g_B)(0, x^1, x^2, x^3)`
is holomorphic on `D_{R/256}^4`, and on `D_{R/256}^4` it satisfies `□ S = 0`,
`‖S‖ ≤ 2 (N₁ + R N₂)`, and on the slice `x^0 = 0`: `S = g_A` and `∂_0 S = g_B`. -/
def T_c_1_wave_data_series : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∀ (R N₁ N₂ : ℝ) (gA gB : C1Pt → ℂ), 0 < R →
      DifferentiableOn ℂ gA (c1Polydisc R) → DifferentiableOn ℂ gB (c1Polydisc R) →
      (∀ x ∈ c1Polydisc R, ‖gA x‖ ≤ N₁) → (∀ x ∈ c1Polydisc R, ‖gB x‖ ≤ N₂) →
      ∀ S : C1Pt → ℂ, S = (fun x => ∑' j : ℕ,
          ((x 0) ^ (2 * j) / ((2 * j).factorial : ℂ) * ((c1WaveStep ε)^[j] gA) (c1AtTime 0 x)
            + (x 0) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ) *
              ((c1WaveStep ε)^[j] gB) (c1AtTime 0 x))) →
        DifferentiableOn ℂ S (c1Polydisc (R / 256)) ∧
        ∀ x ∈ c1Polydisc (R / 256), c1Box ε S x = 0 ∧ ‖S x‖ ≤ 2 * (N₁ + R * N₂) ∧
          (x 0 = 0 → S x = gA x ∧ c1D 0 S x = gB x)

end ProjectiveTwistorEinsteinGerms.Cards
