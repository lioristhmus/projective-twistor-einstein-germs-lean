module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_option_b2_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

/-- The actual re-hit basepoint of two successive corrected finite witnesses
of the same construction agrees through the lower degree on each compact sky
germ, both in the raw source and in the physical hit hyperplane. The two
selected normal coordinate maps also agree to this order. -/
def T_9_7_selected_actual_adjacent_rehit_germs_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E₀ E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)) (δ R : ℕ → ℝ)
    (F : FiniteGenerationNormalization k) (W : CartanGenerationWitness k) (J : CartanMetricJets k)
    (N : ℕ) (p : GenerationParam k) (L L' : FiniteSourceMetricLift)
    (A A' : FinitePhysicalRayFlow) (S S' : ℂ → RayTuple K5Chart) (Y Y' : ℂ → StoredRayTuple ℂ),
    IsGenerationPresentation P → IsP59RepairPresentation P → IsGenerationInput a →
    HasCanonicalReadoutTranscriptOn P a U E₀ →
    HasFixedRuleSec5Transcript P a E₀ → HasFixedRuleSec5Transcript P a E →
    E = p59ShrinkTranscriptTubes E₀ δ R → F.nearby ⊆ U →
    IsFullFiniteSourceNormalizationV2 P a E F → p ∈ F.nearby →
    IsCartanGenerationWitness P a W → IsCartanMetricJets a W J →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    IsFiniteSixComponentProlongationWitness P a E F (N + 1) p L' A' S' Y' →
    (∀ x ∈ ball (0 : MPt) (E.readout (N + 1) p).pointRadius, ∀ i : K5Chart,
      ∀ q ∈ ball (0 : K5Dir) (E.readout (N + 1) p).directionRadius,
        restriction N ((E.stage (N + 1) p).graph i x q) = (E.stage N p).graph i x q) →
    (∀ x : MPt, restriction N ((E.stage (N + 1) p).density x) = (E.stage N p).density x) →
    AnalyticAt ℂ (fun w : ℂ × MPt => L.toNormal w.1 w.2) (0,0) →
    AnalyticAt ℂ (fun w : ℂ × MPt => L'.toNormal w.1 w.2) (0,0) →
    (∀ i, ∀ z ∈ (E.stage N p).chart i,
      AnalyticAt ℂ (fun ε => L.physicalHitTime ε i z) 0 ∧ L.physicalHitTime 0 i z = 0) →
    (∀ i, ∀ z ∈ (E.stage (N + 1) p).chart i,
      AnalyticAt ℂ (fun ε => L'.physicalHitTime ε i z) 0 ∧ L'.physicalHitTime 0 i z = 0) →
    (∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ ball (0 : MPt) ρ,
      L.toNormal 0 x = x ∧ L'.toNormal 0 x = x ∧
      jetTruncVec N (fun ε => L.toNormal ε x) = jetTruncVec N (fun ε => L'.toNormal ε x)) ∧
    ∀ i z, CompactModelSky z → ∀ᶠ y in 𝓝 z,
      (jetTruncVec N (fun ε => L.rayPoint ε i y (L.physicalHitTime ε i y)) =
        jetTruncVec N (fun ε => L'.rayPoint ε i y (L'.physicalHitTime ε i y))) ∧
      jetTruncVec N (fun ε => hitBase (P.physicalChart i) (L.chartToPhysical ε i y)) =
        jetTruncVec N (fun ε => hitBase (P.physicalChart i) (L'.chartToPhysical ε i y))

end ProjectiveTwistorEinsteinGerms.Cards

end
