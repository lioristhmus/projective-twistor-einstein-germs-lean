module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- The actual adjacent phases give compatible finite vertex units on a
common conic window for any of their indicated analytic local inverses. -/
def T_9_7_actual_adjacent_chosen_vertex_units_v1 : Prop :=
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
    ∀ i z, CompactModelSky z →
      ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
      let Φ := fun u : ℂ × F1PhasePt => f1ContactSymplect (Z i u.1) (c i u.1) u.2
      let Φ' := fun u : ℂ × F1PhasePt => f1ContactSymplect (Z' i u.1) (c' i u.1) u.2
      ∀ (U₀ : Set F1PhasePt) (Ψ Ψ' : ℂ × F1PhasePt → F1PhasePt) (r r' : ℝ),
        let IsWindow := fun (T K : ℂ × F1PhasePt → F1PhasePt) (t : ℝ) =>
          0 < t ∧ AnalyticOnNhd ℂ T (ball (0 : ℂ) t ×ˢ U₀) ∧
          AnalyticOnNhd ℂ K (ball (0 : ℂ) t ×ˢ U₀) ∧
          (∀ a ∈ ball (0 : ℂ) t, ∀ w ∈ U₀, K (a,T (a,w)) = w) ∧
          (∀ w ∈ U₀, T (0,w) = w ∧ K (0,w) = w)
        IsOpen U₀ → f1IsConic U₀ → q ∈ U₀ → IsWindow Φ Ψ r → IsWindow Φ' Ψ' r' →
        let H := fun (T K : ℂ × F1PhasePt → F1PhasePt) (a : ℂ) (w : F1PhasePt) =>
          let v := K (a,w)
          (-∑ m : Fin 3, (T (a,v)).2 m * (fderiv ℂ T (a,v) (1,0)).1 m)
        let b := fun (T K : ℂ × F1PhasePt → F1PhasePt) n =>
          f1OfDrop 1 (f1SkewLift (fun w => ampTaylorCoeff (fun a => H T K a w) n))
        let V := f4FiniteFundUnit N (b Φ Ψ)
        let V' := f4FiniteFundUnit (N+1) (b Φ' Ψ')
        (∀ n ≤ N, f1ZIsAnalytic N U₀ (f1JetCoeff N n V)) →
        ∃ U : Set F1PhasePt, IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ U ⊆ U₀ ∧
          f1JetEqOn N U (f1JetTrunc N V') V ∧
          f1JetEqOn N U (f1JetTrunc N (f1JetAdjoint (N+1) (N+1 : ℕ) V')) (f1JetAdjoint N N V)

end ProjectiveTwistorEinsteinGerms.Cards

end
