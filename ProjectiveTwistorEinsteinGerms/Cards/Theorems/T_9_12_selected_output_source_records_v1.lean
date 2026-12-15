module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology

/-- A recovery of the literal requested generated output has both original
records; neither the generating request nor the output witness is reselected. -/
def T_9_12_selected_output_source_records_v1 : Prop :=
  ∀ (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
    HasSameRootedOriginalUnit P pick a ha →
    ∀ (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc)
      (p : GenerationParam k) (hp : p ∈ pick.domain a ha u v) (g_A : MetricField),
      CalibratedAffineRecovers (opToCalibratedAffine (pick.operator a ha u v p hp).tuple) g_A →
      germPlusRecord (a.label p) g_A = generationPlus (a.input p) ∧
      germMinusRecord (a.label p) g_A = generationMinus (a.input p)

end ProjectiveTwistorEinsteinGerms.Cards

end
