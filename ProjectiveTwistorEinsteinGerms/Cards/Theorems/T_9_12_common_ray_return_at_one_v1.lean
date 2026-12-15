module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

/-- Recover the input and the pointwise selected operator from the same
metric on a family fibre. -/
def T_9_12_common_ray_return_at_one_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    HasSameRootedOriginalUnit P pick a ha →
    ∀ p, ∀ hp : p ∈ pick.domain a ha u v,
      let out := pick.operator a ha u v p hp
      ∀ {ι : Type} (Q : IndependentOperatorTuple ι) (g g' : MetricField),
        IsIndependentOperatorObjectV2 (a.label p) Q →
        CalibratedAffineRecovers (opToCalibratedAffine Q) g →
        g =ᶠ[𝓝 (0 : MPt)] g' → RayRecoversT (B.ray p 1) g' →
        HasGeneratedFibreReturnV4 (a.label p) out Q g ∧
        (∀ δ ρ : ℝ, IsOriginalInput (germInput (a.label p) g δ ρ) →
          OriginalInputEquiv (germInput (a.label p) g δ ρ) (a.input p)) ∧
        germPlusRecord (a.label p) g = generationPlus (a.input p) ∧
        germMinusRecord (a.label p) g = generationMinus (a.input p)

end ProjectiveTwistorEinsteinGerms.Cards
end
