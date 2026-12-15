module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1

/-!
# Generated Ray Geometry and Record Round-Trip Bridge (`T_2_4_generated_ray_at_one_bridge_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) proving the lightweight universal
bridge from any analytic normalization `(W, B)` to `IsGeneratedRayAtOne a W B p` at `ε = 1`,
together with exact free-record recovery for `germInput Λ g δ ρ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- Universal bridge supplying `IsGeneratedRayAtOne a W B p` for every `p ∈ B.nearby` from
`IsCartanGenerationWitness P a W` and `IsLaunchAnalyticNormalization P a W B`, plus exact
recovery of `germPlusRecord` / `germMinusRecord` through `generationPlus` / `generationMinus`
applied to `germInput`. -/
def T_2_4_generated_ray_at_one_bridge_v1 : Prop :=
  (∀ (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k)
      (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationInput a →
    IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ p ∈ B.nearby, IsGeneratedRayAtOne a W B p) ∧
  (∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ∀ δ ρ : ℝ, IsOriginalInput (germInput Λ g δ ρ) →
      generationPlus (germInput Λ g δ ρ) = germPlusRecord Λ g ∧
      generationMinus (germInput Λ g δ ρ) = germMinusRecord Λ g)

end ProjectiveTwistorEinsteinGerms.Cards

end
