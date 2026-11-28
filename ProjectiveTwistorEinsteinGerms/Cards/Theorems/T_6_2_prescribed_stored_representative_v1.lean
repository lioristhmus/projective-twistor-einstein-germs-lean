module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

/-!
# Statement Card: Proposition 6.2 Plan B (`T_6_2_prescribed_stored_representative_v1`)

Formalizes Proposition 6.2 of `source/paper-v1.0/manuscript.md` (§6.2, L1226–1276):

1. **Universal quantification over arbitrary amplitude radii `1 < Tc < Tb < Tin`, arbitrary
   admissible presentation `P`, arbitrary bounded holomorphic family (or single input `k = 0`)
   `IsGenerationInput a`, and arbitrary Proposition 6.1 witness `W`** (`IsProp61AnalyticWitness P a
   Tb Tin W`).
2. **Common finite bound on retained parent domains over `‖ε‖ ≤ Tc`** (`B.Tc = Tc`).
3. **N3 (Uniform ray disc length `ℓ > 0`, manuscript L1271–1273)**: exposes `(p, ε, i, j, z)`-
   uniform ray margin `ℓ > 0`, diameter `ℓMax ≥ ℓ`, optical potential bound `K ≥ 0`, induced
   operator norm bounds `exp(ℓMax * (1 + K))` on fundamental matrices and inverses, and
   `Cc * exp(ℓMax * (1 + K))` on stored optical matrices `B_{ij}^{±1}`, together with uniform-length
   shrinkability `FNCUniformFreshOpticsShrinkable`.
4. **Explicit two-sided inverses and exact cocycles** (`HasStoredTwoSidedInversesAndCocycles`
   reused directly from `D_6_3_milestone_interfaces_v1`: `M_i ∘ M_i⁻¹ = id`, `E_4⁻¹ ∘ E_4 = id`,
   `affine_ji ∘ affine_ij = id`, contact / multiplier / optical / affine cocycles over `‖ε‖ ≤ Tc`).
5. **Explicit retention of the actual canonical section `I_ε` and position `X`**
   (`HasCanonicalSectionPreservation`: `I_ε = (1, 0, -εΛ/6)`, `X = (0, 0, 1)`, Gram det `-1`,
   `B.comparison` preservation, `‖Ω - 1‖ ≤ 1/2`, `‖Ω⁻¹‖ ≤ 2`, `IsStoredCauchySection`).

Note: full spinor-lift transport (`a.spin`/`a.spinInv`, N5) is intentionally separated to §8.3 /
`2.4-D` and is not part of this card.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- Proposition 6.2 Plan B (manuscript §6.2 L1226–1276): prescribed stored representative with
universal input `∀ W` (`IsProp61AnalyticWitness`), arbitrary radii `1 < Tc < Tb < Tin`, N3 uniform
ray length `ℓ`, induced operator norm Grönwall bounds, canonical section `I_ε` preservation, and
two-sided inverses / exact cocycles. -/
def T_6_2_prescribed_stored_representative_v1 : Prop :=
  ∀ (Tc Tb Tin : ℝ), 1 < Tc → Tc < Tb → Tb < Tin →
    ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
    ∀ (W : CartanGenerationWitness k), IsProp61AnalyticWitness P a Tb Tin W →
      ∃ (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
        B.Tc = Tc ∧
        IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc ∧
        FNCUniformFreshOpticsShrinkable P W B ℓMax K

end ProjectiveTwistorEinsteinGerms.Cards

end
