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

/-- The prescribed finite contact and Liouville frame changes on the same
physical re-hit witnesses of the fixed-rule finite source. -/
def T_9_7_actual_finite_rehit_phase_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (N : ℕ) (p : GenerationParam k) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (S : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
    let C := E.stage N p
    let D := F.domain N p
    let Z := fun i ε w => storedMoser (Y ε) i true (L.chartToPhysical ε i w)
    let c := fun i ε w => generationHilbertFrameSign i /
      (L.affineSlope ε i w * Y ε (.moserMultiplier i false) (Z i ε w))
    HasFixedRuleSec5Transcript P a E →
    IsFullFiniteSourceNormalizationV2 P a E F →
    p ∈ F.nearby →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    (∀ i, ∀ z ∈ C.chart i,
      let x := ft2RayBase i z
      z ∈ D.chart i ∧
      x ∈ ball (0 : MPt) D.pointRadius ∧
      L.physicalHitTime 0 i z = 0 ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.projectedVelocityScale v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2) (0, x) ∧
      L.toNormal 0 x = x ∧
      (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.metric v.1 v.2 b c) (0, x) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt => A.frame v.1 v.2 b c) (0, x)) ∧
      L.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y 0) i false) →
    ∀ i, ∀ z ∈ C.chart i,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Z i v.1 v.2) (0, z) ∧
      Z i 0 =ᶠ[𝓝 z] id ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => c i v.1 v.2) (0, z) ∧ c i 0 z = 1 ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), Z i ε z ∈ D.chart i ∧ ∀ᶠ w in 𝓝 z,
        L.chartToPhysical ε i w = storedMoser (Y ε) i false (Z i ε w)) ∧
      (∀ w : P9Pt, jetTrunc N (fun ε => k5Alpha (Z i ε z) (fderiv ℂ (Z i ε) z w)) =
        jetTrunc N (fun ε => c i ε z) * algebraMap ℂ (JetAlgebra N) (k5Alpha z w)) ∧
      ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
        let Φ := fun ε => f1ContactSymplect (Z i ε) (c i ε)
        AnalyticAt ℂ (fun v : ℂ × F1PhasePt => Φ v.1 v.2) (0, q) ∧
        (∀ᶠ ε in 𝓝 (0 : ℂ), Φ ε q ∈ f1ConicSector) ∧
        (∀ (ε a : ℂ), a ≠ 0 → Φ ε (q.1, a • q.2) = ((Φ ε q).1, a • (Φ ε q).2)) ∧
        ∀ v : F1PhasePt,
          jetTrunc N (fun ε => ∑ b : Fin 3, (Φ ε q).2 b * (fderiv ℂ (Φ ε) q v).1 b) =
            algebraMap ℂ (JetAlgebra N) (∑ b : Fin 3, q.2 b * v.1 b)

end ProjectiveTwistorEinsteinGerms.Cards

end
