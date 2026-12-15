module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- The whole projective comparison is valid with the execution used in
the finite calculation. The analytic normalization, operator and root,
including all comparisons at the assigned beta, are held fixed. -/
def T_9_12_fixed_source_transfer_v6 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    (run : ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      Sec5ExecutionTranscript k × FiniteGenerationNormalization k),
    let old := tracedRootedSourceSelection src
    let pick : SameRootedSourceSelection P := { old with finite := @run }
    D_9_12_v2_payload_at_v1_projective_v1 P old Can β →
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) →
    D_9_12_v2_payload_at_v1_projective_v1 P pick Can β ∧
    ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      TracedRootedClockSkyFiniteSpec P a (run a ha) ∧
      ∀ req : SameSourceAnalyticRequest P a,
        let B := old.analytic a ha req
        SameRootedClockSkyAnalyticSpec (run a ha).2 req B ∧
        HasTracedSourceClock P req.W B ∧
        ∀ win : SameSourceOverlapRequest req.Tc,
          SameRootedClockSkyOverlapSpec req win B (tracedRootedSourceOverlaps src a ha req win)

end ProjectiveTwistorEinsteinGerms.Cards

end
