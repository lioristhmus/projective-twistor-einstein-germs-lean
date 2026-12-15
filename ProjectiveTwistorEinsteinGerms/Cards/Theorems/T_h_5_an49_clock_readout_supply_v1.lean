module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_clock_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric

/-- Prescribed AN49 construction with its own physical bundle pullback and its
own optical clock and fundamental matrix retained at the same witness. -/
def T_h_5_an49_clock_readout_supply_v1 : Prop :=
  ∀ (Tc Tb Tin : ℝ), 1 < Tc → Tc < Tb → Tb < Tin →
    ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
    ∀ (W : CartanGenerationWitness k), IsProp61AnalyticWitness P a Tb Tin W →
      ∃ (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc ρX ρ : ℝ)
        (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ),
        B.Tc = Tc ∧
        IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc ∧
        FNCUniformFreshOpticsShrinkable P W B ℓMax K ∧
        ∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc,
          let Y := B.Y p ε
          let S := B.ray p ε
          let S₀ := W.ray p ε
          S = normalizedTractorCompletion Y S₀ S ∧
          B.comparison p ε = an49Comparison B.D Y S₀.2.2.2.2.2.2.1 ∧
          HasAN49ClockReadout P.physicalChart (W.frame p ε) (W.geodesic p ε)
            Y S W.timeRadius ρX ρ (cu p ε)

end ProjectiveTwistorEinsteinGerms.Cards
end
