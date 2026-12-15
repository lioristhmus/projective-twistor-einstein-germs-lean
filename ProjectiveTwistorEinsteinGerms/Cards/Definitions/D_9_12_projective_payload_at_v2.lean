module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_v2_payload_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

/-! Family predicates on actual projective intersections. The fields and
quantifier order are carried over without adding generation assumptions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section

-- Source declarations from D_9_12_v2_payload_at_v1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

open scoped Topology BigOperators Matrix Classical

def D_9_12_v2_payload_at_v1_projective_v1
    (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
    D_9_12_v1_payload_at_v1_projective_v1 P pick ∧
    D_h_4c2c_moving_rooted_composition_and_coherence_v1 ∧
    J6eSharedBetaNaturalityAt Can β ∧
    D_9_12_original_selections_at_v2_projective_v1 P pick Can β ∧
    Thm912EveryRetainedRootAtV2Projective P pick Can β ∧
    J6eDesignatedPathNaturalityAt Can β ∧
    Thm912RetainedPathsAtV2Projective Can β ∧
    Thm912ConditionedRetainedPathsAtV1Projective Can β ∧
    Thm912ActualRealTopNormalizedAtV1Projective Can β ∧
    Thm912FixedGeometricRootAtV1 P pick Can β ∧
    Thm912GraphPathComparisonAtV1Projective Can β ∧
    Thm912CommonRegenerationAtV1 P pick Can β ∧
    ∀ {k : ℕ} {ι V E U C α γ₀ : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites),
      (HasH1FaithfulSeparatedGermAtV3Projective F ↔ IsH1SeparatedAtRetainedIncidenceV1Projective F) ∧
      (HasH1FaithfulSeparatedGermAtV3Projective F →
        H4WholeIncidenceMovingAtV1Projective F ∧ Thm912LorentzWithSharedRootsAtV2Projective P pick Can β F) ∧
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
        (HasH1FaithfulSeparatedGermAtV3Projective F →
          Thm912ComplexSkyChartsOnV1Projective F Ω r d s w G N E₀ φ ψ) ∧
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

end

end ProjectiveTwistorEinsteinGerms.Cards
end
