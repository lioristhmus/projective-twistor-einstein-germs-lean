module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1

/-!
# Block I-C Card C3a: Source-to-Physical Hit Map, Inverse, and Geodesic Identification (`T_5_9_source_to_physical_hit_v1`)

Pure statement card (zero `T_*` / `C_*` imports).
Given a stage-`N` canonical source readout `(C, R)` and its developed off-shell metric/hit-flow
data `(g_off, toNormal, F_hit, γ_hit)` at a fixed parameter, constructs the six non-bundle restored
fields of `FiniteSourceMetricLift` (`physicalHitTime`, `chartToPhysical`, `chartToSource`,
`projectedVelocityScale`, `affineSlope`, `affineOrigin`), proves their joint analyticity in
`(ε, w)` with exact flat limits at `ε = 0`, establishes the overlap transition congruence
`chartToPhysical j (φ i j z) ≡ hitTransition i j (chartToPhysical i z)` and all scalar, position,
velocity, and Cauchy clauses of `IsFinitePhysicalRayTransport`, and provides the modulo-`ε^(N+1)`
geodesic pushforward identification along `ball 0 ρ_ray` used by C3b and C4.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- Source-to-physical hit time, hit-chart coordinate map, left inverse, affine calibration,
overlap transition congruence, and geodesic pushforward identification (Block I-C Card C3a). -/
def T_5_9_source_to_physical_hit_v1 : Prop :=
  ∀ (N : ℕ) (Λ : ℂ) (P : GenerationPresentation)
    (C : GenerationStage N) (R : SourceStageReadout)
    (η ρ₀ R_hit T_hit δ_big R_big δ_sm R_sm rPt ρ_ray : ℝ)
    (g_off : ℂ → MetricField)
    (toNormal : ℂ → MPt → MPt)
    (F_hit : ℂ → Point → Matrix Index Index ℂ)
    (γ_hit : ℂ → Point → Point → ℂ → Point),
    IsGenerationPresentation P →
    IsFiniteContactStage C →
    IsSourceStageReadout C R →
    IsAnalyticSourceReadout C R →
    IsSourceSelectedTractor Λ C R →
    IsStrictSourceContactMultiplierV2 C R →
    0 < η → 0 < R_hit → 3 * R_hit ≤ T_hit → R_hit < ρ₀ →
    0 < rPt → rPt ≤ R.pointRadius → ρ₀ ≤ rPt →
    0 < ρ_ray → ρ_ray < T_hit →
    0 < δ_sm → δ_sm < δ_big → 1 < R_sm → R_sm < R_big → R_big < 2 → R_sm ≤ R.directionRadius →
    (∀ i, C.chart i ⊆ k5Tube δ_sm R_sm) →
    (∀ i j, C.overlap i j ⊆ supplementTubeOverlap δ_sm R_sm i j) →
    (∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧
      ‖ft2RayBase i w‖ < R_hit ∧
      (∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i w t = ft2RayPoint i w t) ∧
      ∀ a b : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
        R.lift.fundamental v.1 i v.2.2 v.2.1 a b) (0, w, 0)) →
    (∀ i, ∀ z ∈ C.chart i,
      Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
      ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ < R_hit ∧
      ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
        jetTrunc N (fun ε =>
          metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
            (deriv (R.lift.rayPoint ε i z) t) (deriv (R.lift.rayPoint ε i z) t)) = 0 ∧
        ∀ m : Index, jetTrunc N (fun ε =>
          deriv (fun s => deriv (R.lift.rayPoint ε i z) s m) t +
            christoffelAction (R.lift.auxMetric ε) (R.lift.rayPoint ε i z t)
              (deriv (R.lift.rayPoint ε i z) t) (deriv (R.lift.rayPoint ε i z) t) m) = 0) →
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
      IsHitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart
        (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart)) →
    ∃ (physicalHitTime : ℂ → K5Chart → P9Pt → ℂ)
      (chartToPhysical chartToSource : ℂ → K5Chart → P9Pt → P9Pt)
      (projectedVelocityScale affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ),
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
        affineOrigin 0 i w = 0) ∧
      (∀ i j, ∀ z ∈ C.overlap i j, ∀ q : Fin 5,
        jetTrunc N (fun ε => match R.lift.raw ε with
          | (_, _, φ, _, _, _, _, _, _, _, _) => chartToPhysical ε j (φ i j z) q) =
        jetTrunc N (fun ε =>
          hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart i j
            (chartToPhysical ε i z) q)) ∧
      ∀ i, ∀ z ∈ C.chart i,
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
                  (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε t) a)

end ProjectiveTwistorEinsteinGerms.Cards

end
