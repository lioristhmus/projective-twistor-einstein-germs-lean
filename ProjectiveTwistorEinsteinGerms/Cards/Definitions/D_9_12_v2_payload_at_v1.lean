module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_rooted_composition_and_coherence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_lorentz_with_shared_roots_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_designated_path_naturality_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_retained_paths_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_conditioned_retained_paths_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_real_top_normalized_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_fixed_geometric_root_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_graph_path_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_metric_representatives_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_common_regeneration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_complex_sky_charts_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Theorem 9.12, version 2, with its four choices fixed. The body below
is copied from lines 42–96 of T_9_12_main_correspondence_v2. The fixed
source and model assignments serve the source and counit squares,
moving arrows, designated paths and every retained fibre. They also give the rooted squares on
retained paths, uniform prefix balls for conditioned physical diagrams,
and normalized isomorphisms between the actual real chart comparisons
and the upper legs of the mixed squares. On the separated independent
domain the same family gives whole-incidence refinements and Lorentz
lifts whose recovered metric is compared at both prescribed original roots.
Fixed geometric calibrations supply finite original roots. At every
prefix of a conditioned path the graph agrees with the base map of the
physical comparison. Each complex family has one analytic metric and
normal window for all Taylor orders. That metric is regenerated from
one common input. For a separated germ the same fields also give a
finite cover by classical sky charts. -/
def D_9_12_v2_payload_at_v1
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
    D_9_12_v1_payload_at_v1 P pick ∧
    D_h_4c2c_moving_rooted_composition_and_coherence_v1 ∧
    J6eSharedBetaNaturalityAt Can β ∧
    D_9_12_original_selections_at_v2 P pick Can β ∧
    Thm912EveryRetainedRootAtV2 P pick Can β ∧
    J6eDesignatedPathNaturalityAt Can β ∧
    Thm912RetainedPathsAtV2 Can β ∧
    Thm912ConditionedRetainedPathsAtV1 Can β ∧
    Thm912ActualRealTopNormalizedAtV1 Can β ∧
    Thm912FixedGeometricRootAtV1 P pick Can β ∧
    Thm912GraphPathComparisonAtV1 Can β ∧
    Thm912CommonRegenerationAtV1 P pick Can β ∧
    ∀ {k : ℕ} {ι V E U C α γ₀ : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := γ₀) a Tin Rrad D L O sites),
      (HasH1FaithfulSeparatedGermAtV3 F ↔ IsH1SeparatedAtRetainedIncidenceV1 F) ∧
      (HasH1FaithfulSeparatedGermAtV3 F →
        H4WholeIncidenceMovingAtV1 F ∧ Thm912LorentzWithSharedRootsAtV2 P pick Can β F) ∧
      let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
      let Λ := fun p : H1PassiveParameterV1 k => L p.1 p.2
      ∃ (Ω : Set (H1PassiveParameterV1 k)) (r d s w : ℝ)
        (G N E₀ : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
        (φ ψ : H1PassiveParameterV1 k × Point → Point),
        IsOpen Ω ∧ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ Ω ⊆ F.param ∧ 0 < r ∧
        Ω ×ˢ Metric.ball (0 : Point) r ⊆ F.skyParent ∧
        Thm912ParameterTaylorOnV1 Ω Λ ∧
        (∀ i j, Thm912PointTaylorOnV1 Ω r (fun q => G q i j)) ∧
        (∃ B : ℝ, 0 < B ∧ ∀ q ∈ Ω ×ˢ Metric.ball (0 : Point) r,
          (G q).det ≠ 0 ∧ ∀ i j, G q i j = G q j i ∧ ‖G q i j‖ ≤ B ∧ ‖(G q)⁻¹ i j‖ ≤ B) ∧
        Thm912ComplexNormalWindowV1 Ω Λ r d s w G N E₀ φ ψ ∧
        Thm912RegenerationOnV1 P pick Can β K Ω Λ G ∧
        (HasH1FaithfulSeparatedGermAtV3 F →
          Thm912ComplexSkyChartsOnV1 F Ω r d s w G N E₀ φ ψ) ∧
        ∀ p ∈ Ω,
          let Q := O p.1 p.2
          let g : MetricField := fun x => G (p, x)
          CalibratedAffineRecovers (opToCalibratedAffine Q) g ∧
          (∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine Q) g' →
            Thm912MatrixGermJetsV1 g g') ∧
          ∃ (hQ : IsIndependentOperatorObjectV2 (Λ p) Q) (hg : IsMarkedEinsteinGerm (Λ p) g),
            let M := Can (Λ p) g hg
            Thm912SameCanonicalFieldsV1 M g (fun x => N (p, x)) (fun x => E₀ (p, x))
              (fun x => φ (p, x)) (fun x => ψ (p, x)) ∧
            (∀ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
              let B := β (Λ p) Q root hQ
              Thm912MatrixGermJetsV1 g B.gE ∧ M = Can (Λ p) B.gE B.hgE) ∧
            (p ∈ K →
              (∃ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
                h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) root) ∧
              ∀ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
                h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, 0) root →
                thm912RetainedAtV2 P pick Can β (Λ p) Q root hQ g hg)

end ProjectiveTwistorEinsteinGerms.Cards
end
