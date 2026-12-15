module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- The two actual adjacent raw-to-normalized contact maps and their
multipliers agree through degree N on each transverse sky germ. The
inverse Moser slots are compared with the same analytic storage. -/
def T_9_7_selected_actual_adjacent_vertex_contact_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (B : AnalyticGenerationNormalization k)
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N))
    (N : ℕ) (p : GenerationParam k) (L L' : FiniteSourceMetricLift)
    (A A' : FinitePhysicalRayFlow) (S S' : ℂ → RayTuple K5Chart) (Y Y' : ℂ → StoredRayTuple ℂ),
    let C := E.stage N p
    let D := F.domain N p
    let C' := E.stage (N+1) p
    let D' := F.domain (N+1) p
    let Z := fun i ε w => storedMoser (Y ε) i true (L.chartToPhysical ε i w)
    let Z' := fun i ε w => storedMoser (Y' ε) i true (L'.chartToPhysical ε i w)
    let c := fun i ε w => generationHilbertFrameSign i /
      (L.affineSlope ε i w * Y ε (.moserMultiplier i false) (Z i ε w))
    let c' := fun i ε w => generationHilbertFrameSign i /
      (L'.affineSlope ε i w * Y' ε (.moserMultiplier i false) (Z' i ε w))
    HasFixedRuleSec5Transcript P a E →
    IsFullFiniteSourceNormalizationV2 P a E F →
    IsStoredJetExtension F B X →
    p ∈ storedJetComparisonBase F B →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    IsFiniteSixComponentProlongationWitness P a E F (N+1) p L' A' S' Y' →
    (∀ i, ∀ z ∈ C.chart i,
      let x := ft2RayBase i z
      z ∈ D.chart i ∧
      x ∈ ball (0 : MPt) D.pointRadius ∧
      L.physicalHitTime 0 i z = 0 ∧
      L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.projectedVelocityScale v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2) (0, x) ∧
      L.toNormal 0 x = x ∧
      (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.metric v.1 v.2 b c) (0, x) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt => A.frame v.1 v.2 b c) (0, x)) ∧
      L.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y 0) i false) →
    (∀ i, ∀ z ∈ C'.chart i,
      let x := ft2RayBase i z
      z ∈ D'.chart i ∧
      x ∈ ball (0 : MPt) D'.pointRadius ∧
      L'.physicalHitTime 0 i z = 0 ∧
      L'.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.physicalHitTime v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.chartToPhysical v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.affineSlope v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L'.projectedVelocityScale v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => L'.toNormal v.1 v.2) (0, x) ∧
      L'.toNormal 0 x = x ∧
      (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L'.metric v.1 v.2 b c) (0, x) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt => A'.frame v.1 v.2 b c) (0, x)) ∧
      L'.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y' 0) i false) →
    (∀ i z, CompactModelSky z → ∀ᶠ y in 𝓝 z,
      jetTruncVec N (fun ε => L.chartToPhysical ε i y) =
        jetTruncVec N (fun ε => L'.chartToPhysical ε i y)) →
    ∀ i z, CompactModelSky z → ∀ᶠ y in 𝓝 z,
      jetTruncVec N (fun ε => Z i ε y) = jetTruncVec N (fun ε => Z' i ε y) ∧
      jetTrunc N (fun ε => c i ε y) = jetTrunc N (fun ε => c' i ε y) ∧
      ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = y →
        let Φ := fun ε => f1ContactSymplect (Z i ε) (c i ε) q
        let Φ' := fun ε => f1ContactSymplect (Z' i ε) (c' i ε) q
        (∀ b : Fin 3, jetTrunc N (fun ε => (Φ ε).1 b) = jetTrunc N (fun ε => (Φ' ε).1 b)) ∧
        (∀ b : Fin 3, jetTrunc N (fun ε => (Φ ε).2 b) = jetTrunc N (fun ε => (Φ' ε).2 b))

end ProjectiveTwistorEinsteinGerms.Cards

end
