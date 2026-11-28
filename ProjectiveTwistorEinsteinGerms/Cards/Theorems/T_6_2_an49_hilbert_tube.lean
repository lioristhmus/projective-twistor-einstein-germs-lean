module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1

/-!
# Statement card: analyticity of the Hilbert form on the physical tube (Section 6.2, Supplier #13)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Analyticity of the Hilbert form on the physical tube. -/
def T_6_2_an49_hilbert_tube : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k},
    IsCartanGenerationWitness P a W →
    ∀ {p : GenerationParam k}, p ∈ a.base → ∀ {ε : ℂ}, ε ∈ Metric.closedBall (0 : ℂ) W.Tb →
    ∀ {δ₁ R₁ : ℝ}, δ₁ ≤ W.chartRadius →
    ∀ i, ∀ y ∈ launchPhysicalTube δ₁ R₁,
      AnalyticAt ℂ (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart i) y

end ProjectiveTwistorEinsteinGerms.Cards
