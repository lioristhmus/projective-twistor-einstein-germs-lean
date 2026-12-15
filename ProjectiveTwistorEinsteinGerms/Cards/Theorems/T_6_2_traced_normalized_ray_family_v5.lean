module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The exact launch normalization, with its stored completion before the
clock was forgotten, satisfies the hypotheses on the generated side of §8.1.
The same moving charts carry the actual chosen forms. -/
def T_6_2_traced_normalized_ray_family_v5 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {Tb Tin : ℝ} {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
    IsOpen a.base → AnalyticOnNhd ℂ a.label a.base →
    IsProp61AnalyticWitness P a Tb Tin W →
    IsLaunchAnalyticNormalization P a W B → HasTracedSourceClock P W B →
    let S := fun p => B.ray p 1
    IsIndependentRayFamilyV4 B.nearby a.label S ∧
    ∀ p ∈ B.nearby, ∀ a b z i, r4Sees (S p) 0 a b z i →
      AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)

end ProjectiveTwistorEinsteinGerms.Cards
