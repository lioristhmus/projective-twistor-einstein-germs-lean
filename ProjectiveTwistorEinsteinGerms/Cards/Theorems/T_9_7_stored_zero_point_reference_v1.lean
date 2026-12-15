module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology Matrix BigOperators

/-- The same stored analytic normalization has the flat coordinate reference
at amplitude zero as a germ at every compact model overlap point. The raw
physical transition is read by its actual unique hit before conjugation. -/
def T_9_7_stored_zero_point_reference_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B → ∀ p ∈ B.nearby,
      ∀ (i j : K5Chart) (z : P9Pt), CompactModelSkyOverlap i j z →
        storedPoint (B.Y p 0) i j =ᶠ[𝓝 z] k5Transition i j

end ProjectiveTwistorEinsteinGerms.Cards

end
