module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology Matrix BigOperators

/-- For the actual zero-amplitude Cartan witness, the same stored normalizer
has the prescribed flat chart and its inverse on fixed model tubes containing
every compact model sky. No replacement normalization is chosen. -/
def T_9_7_stored_zero_moser_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B → ∀ p ∈ B.nearby,
      ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
        ∀ i, k5Tube δ R ⊆ B.D.chart i ∧ ∀ z ∈ k5Tube δ R,
          generationFlatToPhysical z ∈ canonChart W.chartRadius (P.physicalChart i) ∧
          storedMoser (B.Y p 0) i false z = generationFlatToPhysical z ∧
          storedMoser (B.Y p 0) i true (generationFlatToPhysical z) = z

end ProjectiveTwistorEinsteinGerms.Cards

end
