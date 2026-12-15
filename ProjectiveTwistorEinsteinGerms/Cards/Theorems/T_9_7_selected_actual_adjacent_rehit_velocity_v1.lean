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

/-- The same two selected finite re-hits agree through the lower degree
in their raw and developed velocities, physical chart points and velocity
scales, on transverse sky germs. The source angles and signed affine
slopes are read at the actual clock of each stage. -/
def T_9_7_selected_actual_adjacent_rehit_velocity_v1 : Prop :=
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
      L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      L.physicalHitTime 0 i z = 0 ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0,z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2) (0,z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.projectedVelocityScale v.1 i v.2) (0,z)) →
    (∀ i, ∀ z ∈ (E.stage (N + 1) p).chart i,
      L'.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      L'.physicalHitTime 0 i z = 0 ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.physicalHitTime v.1 i v.2) (0,z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.chartToPhysical v.1 i v.2) (0,z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.projectedVelocityScale v.1 i v.2) (0,z)) →
    ∀ i z, CompactModelSky z → ∀ᶠ y in 𝓝 z,
      let τ := fun (M : FiniteSourceMetricLift) ε => M.physicalHitTime ε i y
      let X := fun (M : FiniteSourceMetricLift) ε => M.rayPoint ε i y (τ M ε)
      let V := fun (M : FiniteSourceMetricLift) ε => deriv (M.rayPoint ε i y) (τ M ε)
      let Q := fun (M : FiniteSourceMetricLift) ε =>
        ![(M.rayDir ε i y (τ M ε)).1,(M.rayDir ε i y (τ M ε)).2]
      let q : K5Dir := ![y 2,y 4]
      let u := fun (M : FiniteSourceMetricLift) ε => fderiv ℂ (M.toNormal ε) (X M ε) (V M ε)
      jetTruncVec N (Q L) = jetTruncVec N (fun _ => q) ∧
      jetTruncVec (N + 1) (Q L') = jetTruncVec (N + 1) (fun _ => q) ∧
      jetTruncVec N (V L) = jetTruncVec N (V L') ∧
      jetTruncVec N (u L) = jetTruncVec N (u L') ∧
      jetTruncVec N (fun ε => L.chartToPhysical ε i y) =
        jetTruncVec N (fun ε => L'.chartToPhysical ε i y) ∧
      jetTrunc N (fun ε => L.projectedVelocityScale ε i y) =
        jetTrunc N (fun ε => L'.projectedVelocityScale ε i y) ∧
      jetTrunc N (fun ε => L.affineSlope ε i y) =
        jetTrunc N (fun ε => L'.affineSlope ε i y)

end ProjectiveTwistorEinsteinGerms.Cards

end
