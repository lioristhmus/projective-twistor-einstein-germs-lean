module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1

/-!
# Block I-C Card C3b: Full v9 `IsFinitePhysicalRayTransport` Assembly (`T_5_9_finite_physical_transport_v1`)

Pure statement card (zero `T_*` / `C_*` imports).
Given the source-to-physical hit data produced by C3a together with the off-shell tractor
transport `A_tr`, `IsStrictSourceSelectedTractorV2`, `IsStrictSourceAffineOverlapV2`, and
exact-marked geodesic-normal development (`fromNormal`, `toNormal`, `rawGeodesic`), constructs
the jointly analytic canonical tractor bundle map `bundleToPhysical` and establishes ALL clauses
of the restored v9 `IsFinitePhysicalRayTransport P Λ C D L A R`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- Full v9 `IsFinitePhysicalRayTransport` assembly from C3a hit data and V2 strict canonical
source tractor data (Block I-C Card C3b). -/
def T_5_9_finite_physical_transport_v1 : Prop :=
  ∀ (N : ℕ) (Λ : ℂ) (P : GenerationPresentation)
    (C : GenerationStage N) (D : GenerationDomains) (R : SourceStageReadout)
    (η ρ₀ R_hit T_hit ρg Kg Tg δ_big R_big δ_sm R_sm rPt ρ_ray : ℝ)
    (g_off : ℂ → MetricField)
    (fromNormal toNormal : ℂ → MPt → MPt)
    (rawGeodesic : ℂ → Point → Point → ℂ → Point)
    (F_hit : ℂ → Point → Matrix Index Index ℂ)
    (γ_hit : ℂ → Point → Point → ℂ → Point)
    (A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (physicalHitTime : ℂ → K5Chart → P9Pt → ℂ)
    (chartToPhysical chartToSource : ℂ → K5Chart → P9Pt → P9Pt)
    (projectedVelocityScale affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ),
    IsGenerationPresentation P →
    IsFiniteContactStage C →
    IsSourceStageReadout C R →
    IsAnalyticSourceReadout C R →
    IsStrictSourceContactMultiplierV2 C R →
    IsStrictSourceSelectedTractorV2 Λ C R →
    IsStrictSourceAffineOverlapV2 Λ C R →
    0 < η → 0 < R_hit → 3 * R_hit ≤ T_hit → R_hit < ρ₀ →
    0 < ρg → D.pointRadius ≤ Kg → 1 < Tg → D.pointRadius ≤ ρ₀ →
    0 < rPt → rPt ≤ R.pointRadius → ρ₀ ≤ rPt →
    0 < ρ_ray → ρ_ray < T_hit →
    0 < δ_sm → δ_sm < δ_big → 1 < R_sm → R_sm < R_big → R_big < 2 →
    (∀ i, C.chart i ⊆ k5Tube δ_sm R_sm) →
    (∀ i j, C.overlap i j ⊆ supplementTubeOverlap δ_sm R_sm i j) →
    (∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧
      ‖ft2RayBase i w‖ < R_hit) →
    (∀ i, ∀ z ∈ C.chart i,
      Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
      ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ < R_hit) →
    (∀ i j, ∀ z ∈ C.overlap i j,
      R.lift.hitTime 0 i j z = ft2HitTime i j z ∧
      ‖ft2HitTime i j z‖ < min ρ_ray (T_hit / 4)) →
    (∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1) →
    (∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) ρ₀)) →
    AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀) →
    (∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit)) →
    AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit) →
    (∀ l m : Fin 6, AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => A_tr v.1 v.2.1 v.2.2.1 v.2.2.2 l m)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit)) →
    (∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x) →
    (∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1) →
    (∀ x ∈ Metric.ball (0 : Point) R_hit, ∀ v ∈ Metric.ball (0 : Point) 5,
      ∀ t ∈ Metric.ball (0 : ℂ) T_hit, γ_hit 0 x v t = x + t • v) →
    (∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsMarkedRadialNormalOn (g_off ε) ρ₀ ∧
      (∀ x ∈ Metric.ball (0 : MPt) ρ₀, ∀ a b : Index,
        ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) x a b =
          R.lift.rawMetric ε x a b) ∧
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε) ∧
      IsHitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart
        (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsGeodesicFlowOn (R.lift.rawMetric ε) ρg Kg Tg (rawGeodesic ε)) →
    (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ q : Index,
      jetTrunc N (fun ε => fromNormal ε x q) = jetTrunc N (fun ε => rawGeodesic ε 0 x 1 q) ∧
      jetTrunc N (fun ε => toNormal ε (fromNormal ε x) q) = algebraMap ℂ _ (x q) ∧
      jetTrunc N (fun ε => fromNormal ε (toNormal ε x) q) = algebraMap ℂ _ (x q)) →
    (∀ q : Index, jetTrunc N (fun ε => fromNormal ε 0 q) = 0 ∧
      jetTrunc N (fun ε => toNormal ε 0 q) = 0) →
    (∀ v : MPt, ∀ q : Index,
      jetTrunc N (fun ε => fderiv ℂ (fromNormal ε) 0 v q) = algebraMap ℂ _ (v q) ∧
      jetTrunc N (fun ε => fderiv ℂ (toNormal ε) 0 v q) = algebraMap ℂ _ (v q)) →
    (∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => chartToPhysical v.1 i v.2 q) (0, w)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => projectedVelocityScale v.1 i v.2) (0, w) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineSlope v.1 i v.2) (0, w) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineOrigin v.1 i v.2) (0, w) ∧
      physicalHitTime 0 i w = 0 ∧
      chartToPhysical 0 i w = generationFlatToPhysical w ∧
      projectedVelocityScale 0 i w = generationHilbertFrameSign i ∧
      affineSlope 0 i w = generationHilbertFrameSign i ∧
      affineOrigin 0 i w = 0) →
    (∀ i j, ∀ z ∈ C.overlap i j, ∀ q : Fin 5,
      jetTrunc N (fun ε => match R.lift.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) => chartToPhysical ε j (φ i j z) q) =
      jetTrunc N (fun ε =>
        hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart i j
          (chartToPhysical ε i z) q)) →
    (∀ i, ∀ z ∈ C.chart i,
      affineSlope 0 i z ≠ 0 ∧ projectedVelocityScale 0 i z ≠ 0 ∧
      jetTrunc N (fun ε => affineSlope ε i z) = jetTrunc N (fun ε =>
        sourceRayDensity R.lift ε i z (physicalHitTime ε i z) ^ 2 *
          projectedVelocityScale ε i z) ∧
      jetTrunc N (fun ε => affineOrigin ε i z) = jetTrunc N (fun ε =>
        -sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z) * affineSlope ε i z) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), physicalHitTime ε i z ∈ R.rayDomain i z) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), chartToPhysical ε i z ∈ canonChart R_hit (P.physicalChart i)) ∧
      (∀ q : Fin 5, jetTrunc N (fun ε => chartToSource ε i (chartToPhysical ε i z) q) =
        algebraMap ℂ _ (z q)) ∧
      (∀ a : Index, jetTrunc N (fun ε =>
        toNormal ε (R.lift.rayPoint ε i z (physicalHitTime ε i z)) a) =
        jetTrunc N (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a)) ∧
      (∀ a : Index, jetTrunc N (fun ε =>
        let t := physicalHitTime ε i z
        fderiv ℂ (toNormal ε) (R.lift.rayPoint ε i z t) (deriv (R.lift.rayPoint ε i z) t) a) =
        jetTrunc N (fun ε => projectedVelocityScale ε i z *
          canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a)) ∧
      (∀ q : Fin 2, jetTrunc N (fun ε =>
        let t := physicalHitTime ε i z
        ((R.lift.fundamental ε i t z).mulVec (finiteSourceState R.lift ε i z)) q) =
        jetTrunc N (fun ε => opticalCauchyJet (R.lift.density ε ∘ R.lift.rayPoint ε i z)
          (physicalHitTime ε i z) q)) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
        s 0 t ∈ Metric.ball (0 : ℂ) T_hit ∧
        AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
            jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
              (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
                (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε t) a)) →
    ∃ bundleToPhysical : ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ,
      let L : FiniteSourceMetricLift :=
        { toRawSourceOpticalLift := R.lift
          metric := g_off
          rawGeodesic := rawGeodesic
          fromNormal := fromNormal
          toNormal := toNormal
          chartToPhysical := chartToPhysical
          chartToSource := chartToSource
          bundleToPhysical := bundleToPhysical
          affineOrigin := affineOrigin
          affineSlope := affineSlope
          projectedVelocityScale := projectedVelocityScale
          physicalHitTime := physicalHitTime }
      let A : FinitePhysicalRayFlow :=
        { ambientRadius := ρ₀
          chartRadius := R_hit
          velocityBound := 5
          timeRadius := T_hit
          frame := F_hit
          geodesic := γ_hit
          parallelTractor := A_tr }
      IsFinitePhysicalRayTransport P Λ C D L A R

end ProjectiveTwistorEinsteinGerms.Cards

end
