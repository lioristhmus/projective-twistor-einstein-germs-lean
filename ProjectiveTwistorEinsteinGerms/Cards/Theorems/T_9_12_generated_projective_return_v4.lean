module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

/-- The forward construction lands in the relative domain and recovers
both scaled records with the same source and operator choices. -/
def T_9_12_generated_projective_return_v4 : Prop :=
  ∀ {P : GenerationPresentation} (_hP : IsGenerationPresentation P)
    (src : TracedRootedClockSkySource P),
    let pick := tracedRootedSourceSelection src
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) →
    HasSameRootedIndependentCounit P pick →
    HasSameRootedRetainedIndependentCounitProjective P pick →
    HasGeneratedProjectiveReturnV4 src

end ProjectiveTwistorEinsteinGerms.Cards
end
