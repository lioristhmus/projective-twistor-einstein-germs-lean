module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1

/-!
# Block I-C Card C4: Direct Raw-Stage Rehit Optical Comparison (`T_5_9_rehit_optical_comparison_v1`)

Pure statement card (zero `T_*` / `C_*` imports).
Given a fixed-parameter stage-`N` canonical source readout `(C, R)`, its off-shell metric and
normalized stored optics `(g_off, F, γ, I, E4, dens, M, Y_j, Z_j, F_0, Y_base)` from Block I-B
(B5b2/B5c), and its full v9 `IsFinitePhysicalRayTransport` lift `(L, A)` together with the C3a
modulo-`ε^(N+1)` geodesic pushforward identification and C1b joint `(ε, w, t)` analyticity of
`rayPoint` and `fundamental`, proves `IsFiniteRehitOpticalComparison C L Y normalized`
using `p59RehitTimeChange`, `p59RehitAngle`, and `p59UnitOrOne`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- Direct raw-stage rehit optical comparison (`IsFiniteRehitOpticalComparison`) at fixed stage `N`
and parameter (Block I-C Card C4). -/
def T_5_9_rehit_optical_comparison_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (N : ℕ) (Λ : ℂ) (C : GenerationStage N) (R : SourceStageReadout)
      (η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac r_ode ρE δ_sm R_sm rPt ρ_ray : ℝ)
      (g_off : ℂ → MetricField)
      (toNormal : ℂ → MPt → MPt)
      (F : ℂ × Point → Matrix Index Index ℂ)
      (γ : ℂ × (Point × Point × ℂ) → Point)
      (I E4 : ℂ × MPt → MPt)
      (dens : ℂ × MPt → ℂ)
      (M : K5Chart → ℂ × P9Pt → P9Pt)
      (Y_j Z_j F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (Y_base : ℂ → StoredRayTuple ℂ)
      (L : FiniteSourceMetricLift)
      (A : FinitePhysicalRayFlow),
      IsFiniteContactStage C →
      IsSourceStageReadout C R →
      IsAnalyticSourceReadout C R →
      IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain →
      IsStrictSourceContactMultiplierV2 C R →
      IsSourceSelectedTractor Λ C R →
      IsSourceAffineOverlap C R →
      0 < η_5b → 0 < R_hit → 3 * R_hit ≤ T_hit → R_hit < ρ₀ →
      0 < δ → 1 < Rd → 0 < r → r ≤ ρE / 100 → 0 < aff → 0 < m →
      0 < δ₁ → 1 < R₁ → R₁ ≤ 65 / 64 → 0 < η_ov → η_ov < 1 →
      0 < ρE → 0 < ρ_jac → ρ_jac ≤ T_hit → 0 < r_ode → r_ode ≤ ρ_jac / 2 →
      ρ = 200 * δ₁ → ρX = 600 * δ₁ → ρX ≤ ρ_jac → 300 * δ₁ ≤ r_ode →
      δ₁ ≤ R_hit → 18 * δ₁ < R_hit / 5 → 40 * δ₁ < R_hit →
      600 * δ₁ < T_hit → 5076 * δ₁ ≤ T_hit → 5084 * δ₁ < ρE →
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c) →
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) →
      0 < rPt → rPt ≤ R.pointRadius → ρ₀ ≤ rPt →
      0 < ρ_ray → ρ_ray < min δ₁ (T_hit / 4) →
      0 < δ_sm → δ_sm < min δ (min δ₁ (r / 4)) → 1 < R_sm → R_sm < Rd → R_sm < R₁ →
      R_sm ≤ R.directionRadius →
      (∀ i, C.chart i ⊆ k5Tube δ_sm R_sm) →
      (∀ i j, C.overlap i j ⊆ supplementTubeOverlap δ_sm R_sm i j) →
      (∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
        (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) ρ₀)) →
      AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
        (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀) →
      (∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1) →
      (∀ x ∈ ball (0 : MPt) ρ₀, ∀ a b : Index,
        jetTrunc N (fun ε => generationRicci (g_off ε) x a b) =
          jetTrunc N (fun ε => (ε * Λ) * g_off ε x a b)) →
      (∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1) →
      (∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit,
        γ (0, x, v, t) = x + t • v) →
      (∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
        (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit)) →
      AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit) →
      (∀ ε ∈ ball (0 : ℂ) η_5b,
        IsMarkedRadialNormalOn (g_off ε) ρ₀ ∧
        (∀ x ∈ ball (0 : MPt) ρ₀, ∀ a b : Index,
          ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) x a b =
            R.lift.rawMetric ε x a b) ∧
        IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit ∧
        IsHitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
          (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart)) →
      AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE) →
      AnalyticOnNhd ℂ dens (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE) →
      (∀ ε ∈ ball (0 : ℂ) η_5b, ∀ y ∈ ball (0 : MPt) ρE,
        I (ε, E4 (ε, y)) = y ∧ E4 (ε, I (ε, y)) = y ∧
        ‖E4 (ε, y)‖ ≤ 2 * ‖y‖ ∧ ‖dens (ε, y) ^ 2 - 1‖ < 1 / 2) →
      (∀ i, ∀ z ∈ k5Tube δ Rd, M i (0, z) = generationFlatToPhysical z) →
      (∀ i a' b', AnalyticOnNhd ℂ (fun v : (ℂ × P9Pt) × ℂ => ((Y_j i v)⁻¹ * Z_j i v) a' b')
        ((ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) ρ_jac)) →
      (∀ i a' b', AnalyticOnNhd ℂ (fun v : (ℂ × P9Pt) × ℂ => F_0 i v a' b')
        ((ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁) ×ˢ ball (0 : ℂ) r_ode)) →
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
      let X : ℂ → K5Chart → P9Pt → ℂ → MPt := fun ε =>
        an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX
      let τ : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
        an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε)
      let Fu : ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ := fun ε i _ z u =>
        !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i z)⁻¹] *
          F_0 i ((ε, M i (ε, z)), u / an20ChartUnit (Y_base ε) i z) *
          !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i z]
      let cu : ℂ → K5Chart → K5Chart → P9Pt → ℂˣ := fun ε i j z =>
        if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h
      let Y : ℂ → StoredRayTuple ℂ := fun ε => an17Optics (Y_base ε) (X ε) (τ ε) (Fu ε) (cu ε)
      let O₀ : ℂ → K5Chart → K5Chart → Set P9Pt := fun ε i j =>
        hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit
          (P.physicalChart i) (P.physicalChart j)
      let φ₀ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε =>
        hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let c₀ : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
        hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart (φ₀ ε)
      let Q₀ : ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt := fun ε =>
        skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let normalized : ℂ → RayTuple K5Chart := fun ε =>
        (D.chart, launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε),
          launchConjugateTransition (Y ε) (φ₀ ε), fun _ z => k5AlphaCLM z,
          an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε),
          an49MixSky D.pointRadius (launchPulledSky (Y ε) (Q₀ ε))
            (an49PulledSkyRep (Y ε) D.chart (O₀ ε) (φ₀ ε) (Q₀ ε)),
          fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
      let η_phys : K5Chart → (ℂ × P9Pt) → ℂ → Point := fun i q t =>
        γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)
      let Φ_phys : K5Chart → (ℂ × P9Pt) → ℂ → ℂ := fun i q t =>
        dens (q.1, E4 (q.1, η_phys i q t))
      let M_jac : K5Chart → (ℂ × P9Pt) → ℂ → Fin 2 → Fin 2 → ℂ :=
        fun i q t => (Y_j i (q, t))⁻¹ * Z_j i (q, t)
      L.toRawSourceOpticalLift = R.lift →
      L.metric = g_off →
      L.toNormal = toNormal →
      A.ambientRadius = ρ₀ →
      A.chartRadius = R_hit →
      A.velocityBound = 5 →
      A.timeRadius = T_hit →
      A.frame = (fun ε x => F (ε, x)) →
      A.geodesic = (fun ε x v t => γ (ε, x, v, t)) →
      IsFinitePhysicalRayTransport P Λ C D L A R →
      (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) →
      (∀ i, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
        (∀ t ∈ ball (0 : ℂ) ρ_jac,
          ‖η_phys i q t‖ < ρ₀ ∧ ‖η_phys i q t‖ < ρE ∧ ‖E4 (q.1, η_phys i q t)‖ < ρE ∧
          AnalyticAt ℂ (Φ_phys i q) t ∧ ‖(Φ_phys i q t) ^ 2 - 1‖ ≤ 1 / 2 ∧
          (Y_j i (q, t)).det ≠ 0 ∧ (matDeriv 1 (M_jac i q) t).det ≠ 0 ∧
          metricPair (g_off q.1 (η_phys i q t)) (deriv (η_phys i q) t) (deriv (η_phys i q) t) = 0 ∧
          opticalPotential (M_jac i q) t =
            (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (g_off q.1)
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g_off q.1))
              (η_phys i q t))) (deriv (η_phys i q) t) (deriv (η_phys i q) t)) ∧
        (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (r_u : ℝ),
          0 < r_u → r_u ≤ ‖a_u‖ * ρX / 2 →
          IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
            (opticalPotential (fun u => M_jac i q (an32Time (Φ_phys i q) ρX a_u u)))
            (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 i (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u]))) →
      (∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
        storedMoser (Y_base ε) i false z = M i (ε, z) ∧
        storedMoser (Y_base ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
        Y_base ε (.moserMultiplier i false) z ≠ 0 ∧
        Y_base ε (.moserMultiplier i false) z * Y_base ε (.moserMultiplier i true) z = 1) →
      (∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
        storedEval (Y_base ε) true x = I (ε, x) ∧
        storedEval (Y_base ε) false x = E4 (ε, x) ∧
        Y_base ε (.density false) x = dens (ε, x) ∧
        Y_base ε (.density true) x = (dens (ε, x))⁻¹) →
      (∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η_ov i j),
        (i.2 ≠ j.2 → 1 / 2 < ‖M i (ε, z) 3‖) ∧
        (i.1 ≠ j.1 → 1 / 2 < ‖M i (ε, z) 4‖) ∧
        Y_base ε (.multiplier i j false) z ≠ 0 ∧
        Y_base ε (.multiplier i j false) z * Y_base ε (.multiplier i j true) z = 1 ∧
        storedMoser (Y_base ε) j false (storedPoint (Y_base ε) i j z) =
          φ₀ ε i j (storedMoser (Y_base ε) i false z)) →
      (∀ ε ∈ ball (0 : ℂ) η_5b,
        let physical := generationPhysicalRay P Λ L A ε
        IsHoloAtlas 5 D.chart (launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε))
          (launchConjugateTransition (Y ε) (φ₀ ε)) ∧
        (∀ i j, launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε) i j ⊆
          launchOverlapCore δ Rd η_ov i j) ∧
        (∀ i j, ∀ z ∈ launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε) i j,
          launchConjugateTransition (Y ε) (φ₀ ε) i j z = storedPoint (Y ε) i j z ∧
          an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε) i j z = Y ε (.multiplier i j false) z) ∧
        IsPrescribedMoser P (generationRayForms physical) D (Y ε) ∧
        IsLaunchChartNormalization P D (Y ε) physical (normalized ε) ∧
        IsPrescribedAuxiliaryMetric D (Y ε) (g_off ε) ∧
        IsStoredRayGeometry D (Y ε) (normalized ε) ∧
        IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (g_off ε) ∧
        IsActualCentralStorage D (Y ε) (normalized ε) ∧
        IsPushedForwardSkies D (Y ε) physical (normalized ε) ∧
        IsConjugateNormalizedOverlaps D (Y ε) physical (normalized ε) ∧
        CentralDirectionStorage (Y ε) ∧
        CentralHitTimeStorage D (Y ε)) →
      (∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
        ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i w ∧
        ‖ft2RayBase i w‖ + (2 * ρ_ray) * ‖ft2RayDir i w‖ < R_hit ∧
        (∀ t ∈ ball (0 : ℂ) ρ_ray,
          (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
            R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
          R.lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
          ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
            R.lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, w) ∧
        (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2 q) (0, w)) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, w) ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineOrigin v.1 i v.2) (0, w) ∧
        L.physicalHitTime 0 i w = 0 ∧
        L.chartToPhysical 0 i w = generationFlatToPhysical w ∧
        L.affineSlope 0 i w = generationHilbertFrameSign i ∧
        L.affineOrigin 0 i w = 0) →
      (∀ i j, ∀ z ∈ C.overlap i j,
        R.lift.hitTime 0 i j z = ft2HitTime i j z ∧
        ‖ft2HitTime i j z‖ < min ρ_ray (T_hit / 4) ∧
        z ∈ launchOverlapCore δ Rd η_ov i j ∧
        k5Transition i j z ∈ k5Tube δ_sm R_sm) →
      (∀ i, ∀ z ∈ C.chart i,
        ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
        ‖ft2RayBase i z‖ < r / 4 ∧
        ∀ t ∈ ball (0 : ℂ) ρ_ray,
          let s := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z τ
          R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧
          s 0 t ∈ ball (0 : ℂ) T_hit ∧
          AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
          ∀ a : Index,
            jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
              jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
                canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), s ε t) a) ∧
            jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
              jetTrunc N (fun ε => deriv (s ε) t *
                deriv (fun u => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
                  canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), u))
                  (s ε t) a)) →
      IsFiniteRehitOpticalComparison C L Y normalized

end ProjectiveTwistorEinsteinGerms.Cards

end
