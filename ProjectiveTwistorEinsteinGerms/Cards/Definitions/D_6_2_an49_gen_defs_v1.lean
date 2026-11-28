module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_chart_defs_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1

/-!
# Generalized-Radius Core Interfaces for Proposition 6.2 Plan B (Track 6.2-U)

Pure definition card (zero proof terms) generalizing the hardcoded amplitude radii
`(3 / 2, 7 / 4, 2, 3)` in `D_6_2_an49_core_defs_v1`, `D_6_2_an49_ray_optics_defs_v1`, and
`D_6_2_an_chart_defs_v2` to arbitrary `1 < Tc < Tm < Tb < Tin`:

* `an49NormalizerGen`: `an49Normalizer` with arbitrary `Tc : ℝ`.
* `an49RayNormalizerGen`: `an49RayNormalizer` with arbitrary `Tc : ℝ`.
* `AN30ChartSupplyGen`: `AN30ChartSupply` parameterized by arbitrary `1 < Tm < Tb < Tin`.
* `AN38StoredSupplyGen`: `AN38StoredSupplyOnM` parameterized by arbitrary `1 < Tc < Tm < Tb < Tin`.
* `AN49CoreConstructionGen`: universal-witness (`∀ W, IsProp61AnalyticWitness P a Tb Tin W`)
  and arbitrary-radius (`1 < Tc < Tb < Tin`) counterpart of `AN49CoreConstructionOnM`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1226–1276).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Metric Filter
open scoped Topology BigOperators

/-- Generalized-radius counterpart of `an49Normalizer` taking an arbitrary output amplitude radius
`Tc : ℝ` in place of `3 / 2`. -/
def an49NormalizerGen {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (N : Set (GenerationParam k)) (Tc : ℝ) (D : GenerationDomains)
    (Y opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ)
    (Gt : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (Ht : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (It Xt Tt : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ))
    (comparison : GenerationParam k → ℂ → RayHom K5Chart K5Chart) :
    AnalyticGenerationNormalization k where
  nearby := N
  D := D
  Tc := Tc
  bound := bound
  Y := fun p ε => an49WithOptics (Y p ε) (opt p ε)
  ray := fun p ε => an49NormalizedRay D (an49WithOptics (Y p ε) (opt p ε)) (an49Overlap P W p ε)
    (an49Transition P W p ε) (an49Scale P W p ε) (an49PhysSky P W p ε) (Gt p ε) (Ht p ε) (It p ε)
    (Xt p ε) (Tt p ε)
  comparison := comparison

/-- Generalized-radius counterpart of `an49RayNormalizer` taking an arbitrary output amplitude
radius `Tc : ℝ` in place of `3 / 2`. -/
def an49RayNormalizerGen {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (N : Set (GenerationParam k)) (Tc : ℝ) (D : GenerationDomains)
    (Yd opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ) :
    AnalyticGenerationNormalization k :=
  an49NormalizerGen P W N Tc D Yd opt bound (an49Gt W Yd opt) (an49Ht W Yd opt) (an49It W Yd opt)
    (an49Xt W Yd opt) (an49Tt W Yd opt) (an49Cmp D W Yd opt)

/-- Generalized-radius chart-side supply (`AN30ChartSupply` with `(7 / 4, 2, 3) ↦ (Tm, Tb, Tin)`). -/
def AN30ChartSupplyGen (Tm Tb Tin : ℝ) : Prop :=
  1 < Tm → Tm < Tb → Tb < Tin →
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∀ W : CartanGenerationWitness k, IsCartanGenerationWitness P a W → W.Tb = Tb → W.Tin = Tin →
      (∀ p ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin,
        IsHitFlowData (W.metric p.1 p.2) (fun y => W.frame p.1 p.2 y)
          (fun x v t => W.geodesic p.1 p.2 x v t)
          W.radius W.chartRadius W.velocityBound W.timeRadius ∧
        IsHitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
          W.timeRadius W.chartRadius P.physicalChart
          (hitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
            W.timeRadius W.chartRadius P.physicalChart)) →
      (∀ i, AnalyticOnNhd ℂ (materialSkyBranch
          (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
          (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
            W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
          W.timeRadius W.chartRadius (P.physicalChart i))
        (materialSkyDomain (a.base ×ˢ Metric.ball (0 : ℂ) Tin) W.chartRadius)) →
      AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
          W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
        ((a.base ×ˢ Metric.ball (0 : ℂ) W.Tin) ×ˢ
          flowDom W.chartRadius W.velocityBound W.timeRadius) →
      ∀ (Ω : Set (GenerationParam k × ℂ)) (nR dR : ℝ)
        (M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
        (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ),
        IsOpen Ω → a.retained ×ˢ Metric.closedBall (0 : ℂ) Tm ⊆ Ω →
        Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin → 0 < nR → 1 < dR →
        (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR)) →
        (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
          M i (p, z) = generationFlatToPhysical z ∧
          fderiv ℂ (fun w => M i (p, w)) z = fderiv ℂ generationFlatToPhysical z) →
        (∀ i, ∀ z ∈ Ω ×ˢ k5Tube nR dR, μ i z ≠ 0 ∧ ∀ v : P9Pt,
          generationHilbertFrameSign i *
            hilbertForm (W.metric z.1.1 z.1.2) (fun y => W.frame z.1.1 z.1.2 y) P.physicalChart i
              (M i z) (fderiv ℂ (fun w => M i (z.1, w)) z.2 v) = μ i z * k5AlphaCLM z.2 v) →
        (∀ i, ContinuousOn (μ i) (Ω ×ˢ k5Tube nR dR)) →
        ∃ (A₀ : Set (GenerationParam k × ℂ)) (I E4 : (GenerationParam k × ℂ) × MPt → MPt)
          (ρE : ℝ),
          IsOpen A₀ ∧ a.retained ×ˢ Metric.closedBall (0 : ℂ) Tm ⊆ A₀ ∧ 0 < ρE ∧
          (∀ p ∈ A₀, ∀ y ∈ Metric.ball (0 : MPt) ρE,
            AnalyticAt ℂ I (p, y) ∧ AnalyticAt ℂ E4 (p, y) ∧
            AnalyticAt ℂ I (p, E4 (p, y)) ∧ AnalyticAt ℂ E4 (p, I (p, y)) ∧
            I (p, E4 (p, y)) = y ∧ E4 (p, I (p, y)) = y) ∧
          ∀ cap : ℝ, 0 < cap →
          ∃ (A : Set (GenerationParam k × ℂ)) (δ Rd r rg aff δ₁ R₁ η m : ℝ)
            (J : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
            (G : ((GenerationParam k × ℂ) × MPt → ℂ) → GenerationParam k × ℂ →
              StoredRayTuple ℂ),
            A ⊆ A₀ ∧ δ₁ ≤ cap ∧ 12 * δ₁ ≤ ρE ∧ δ₁ ≤ W.chartRadius ∧
            (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (q : GenerationParam k × ℂ)
                (x : MPt),
              storedEval (G dens q) true x = I (q, x) ∧
              storedEval (G dens q) false x = E4 (q, x)) ∧
            IsOpen A ∧ a.retained ×ˢ Metric.closedBall (0 : ℂ) Tm ⊆ A ∧ A ⊆ Ω ∧
            0 < δ ∧ δ ≤ nR ∧ 1 < Rd ∧ Rd ≤ dR ∧ Rd ≤ 5 / 4 ∧ 0 < r ∧ r ≤ rg ∧ 0 < aff ∧
            0 < m ∧ 0 < δ₁ ∧ 1 < R₁ ∧ η < 1 ∧ 3 / 4 < η - m ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (q : GenerationParam k × ℂ)
                (x : MPt),
              G dens q (.density false) x = dens (q, x) ∧
              G dens q (.density true) x = (dens (q, x))⁻¹) ∧
            (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart W.chartRadius c) ∧
            R₁ ≤ 1 + cap ∧ δ + m < nR ∧ Rd + m < dR ∧
            (∃ lam : ℝ, 0 < lam ∧ ∀ p ∈ A, ∀ i, ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
              lam < ‖μ i (p, z)‖) ∧
            (∀ p ∈ A, ∀ i j, ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
              (i.2 ≠ j.2 → 1 / 2 < ‖M i (p, z) 3‖) ∧ (i.1 ≠ j.1 → 1 / 2 < ‖M i (p, z) 4‖)) ∧
            (∀ p ∈ A, ∀ i j, ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
              M j (p, J j (p, hitTransition (fun y => W.frame p.1 p.2 y)
                (fun x v t => W.geodesic p.1 p.2 x v t) W.timeRadius W.chartRadius
                P.physicalChart i j (M i (p, z)))) =
              hitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
                W.timeRadius W.chartRadius P.physicalChart i j (M i (p, z))) ∧
            (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ₁ ∧ ∀ p ∈ A, ∀ (i : K5Chart) (y : P9Pt),
              ‖y 0‖ < δ' → ‖y 1‖ < δ' → ‖y 2‖ < δ' → ‖y 3‖ ≤ 1 → ‖y 4‖ ≤ 1 →
              ∃ z ∈ k5Tube δ Rd, M i (p, z) = y ∧ J i (p, y) = z) ∧
            ∀ p ∈ A,
              ((∀ z ∈ Metric.thickening m (k5Tube δ Rd), (p, z) ∈ Ω ×ˢ k5Tube nR dR) ∧
                (∀ i, ∀ w ∈ Metric.thickening m (launchPhysicalTube δ₁ R₁),
                  AnalyticAt ℂ (J i) (p, w)) ∧
                (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart),
                  ∀ x ∈ Metric.ball (0 : MPt) r, ∀ q : K5Dir, ‖q‖ < Rd + m →
                  AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
                    G dens w.1 (.graph i) w.2) (p, (x, q)) ∧
                  ∀ s, AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
                    G dens w.1 (.graphDirectionInverse i s) w.2) (p, (x, q))) ∧
                (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart),
                  ∀ x ∈ Metric.ball (0 : MPt) (2 * rg), ∀ q : K5Dir, ‖q‖ < Rd + m →
                  AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
                    G dens w.1 (.graphBeforeEvaluation i) w.2) (p, (x, q))) ∧
                (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i j : K5Chart) (inv : Bool)
                  (z : P9Pt), G dens p (.multiplier i j inv) z = 0) ∧
                (∀ i j, ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
                  AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt => J j (w.1,
                    hitTransition (fun y => W.frame w.1.1 w.1.2 y)
                      (fun x v t => W.geodesic w.1.1 w.1.2 x v t)
                      W.timeRadius W.chartRadius P.physicalChart i j (M i w))) (p, z) ∧
                  (p, J j (p, hitTransition (fun y => W.frame p.1 p.2 y)
                      (fun x v t => W.geodesic p.1 p.2 x v t)
                      W.timeRadius W.chartRadius P.physicalChart i j (M i (p, z)))) ∈
                    Ω ×ˢ k5Tube nR dR ∧
                  AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt => hitContactScale
                    (fun y => W.frame w.1.1 w.1.2 y) (fun x v t => W.geodesic w.1.1 w.1.2 x v t)
                    W.timeRadius P.physicalChart (hitTransition (fun y => W.frame w.1.1 w.1.2 y)
                      (fun x v t => W.geodesic w.1.1 w.1.2 x v t) W.timeRadius W.chartRadius
                      P.physicalChart) i j (M i w)) (p, z) ∧
                  hitContactScale (fun y => W.frame p.1 p.2 y)
                    (fun x v t => W.geodesic p.1 p.2 x v t) W.timeRadius P.physicalChart
                    (hitTransition (fun y => W.frame p.1 p.2 y)
                      (fun x v t => W.geodesic p.1 p.2 x v t) W.timeRadius W.chartRadius
                      P.physicalChart) i j (M i (p, z)) ≠ 0)) ∧
              (∀ i, ∀ z ∈ k5Tube δ Rd, J i (p, M i (p, z)) = z) ∧
              (∀ i, ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
                M i (p, z) ∈ launchPhysicalTube δ₁ R₁) ∧
              (∀ Y : GenerationParam k × ℂ → StoredRayTuple ℂ,
                (∀ e i z, storedMoser (Y e) i false z = M i (e, z)) →
                ∀ i j, launchConjugateOverlap (Y p) (fun _ => k5Tube δ Rd)
                    (fun i j => hitOverlap (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
                      W.chartRadius (P.physicalChart i) (P.physicalChart j))
                    (hitTransition (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
                      W.chartRadius P.physicalChart) i j ⊆
                  launchOverlapCore δ Rd η i j) ∧
              (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ y ∈ Metric.ball (0 : MPt) r,
                AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
                  storedEval (G dens w.1) true w.2) (p, y) ∧
                AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
                  storedEval (G dens w.1) false w.2) (p, y) ∧
                storedEval (G dens p) false (storedEval (G dens p) true y) = y) ∧
              ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ m' : ℝ, 0 < m' → m' ≤ m →
              ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), (∀ x, dens (p, x) ≠ 0) →
                dens (p, 0) = 1 →
              ∀ (μ' : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ)
                (φ₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt),
                AN12EvaluationBlock (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
                  (launchMoserFields M J μ' φ₀ (G dens p) p) ∧
                AN12GraphPart P W p.1 p.2 (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
                  (launchMoserFields M J μ' φ₀ (G dens p) p) ∧
                AN12SkyBlock P W p.1 p.2 (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
                  (launchMoserFields M J μ' φ₀ (G dens p) p)

/-- Generalized-radius stored supply (`AN38StoredSupplyOnM` with `(3/2, 7/4, 2, 3) ↦ (Tc, Tm, Tb, Tin)`). -/
def AN38StoredSupplyGen (Tc Tm Tb Tin : ℝ)
    (dom : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → GenerationDomains) : Prop :=
  1 < Tc → Tc < Tm → Tm < Tb → Tb < Tin →
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∀ W : CartanGenerationWitness k, IsCartanGenerationWitness P a W → W.Tb = Tb → W.Tin = Tin →
      (∀ p ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin,
        IsHitFlowData (W.metric p.1 p.2) (fun y => W.frame p.1 p.2 y)
          (fun x v t => W.geodesic p.1 p.2 x v t)
          W.radius W.chartRadius W.velocityBound W.timeRadius ∧
        IsHitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
          W.timeRadius W.chartRadius P.physicalChart
          (hitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
            W.timeRadius W.chartRadius P.physicalChart)) →
      (∀ i, AnalyticOnNhd ℂ (materialSkyBranch
          (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
          (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
            W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
          W.timeRadius W.chartRadius (P.physicalChart i))
        (materialSkyDomain (a.base ×ˢ Metric.ball (0 : ℂ) Tin) W.chartRadius)) →
      AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
          W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
        ((a.base ×ˢ Metric.ball (0 : ℂ) W.Tin) ×ˢ
          flowDom W.chartRadius W.velocityBound W.timeRadius) →
      ∀ (Ω : Set (GenerationParam k × ℂ)) (nR dR : ℝ)
        (M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
        (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ),
        IsOpen Ω → a.retained ×ˢ Metric.closedBall (0 : ℂ) Tb ⊆ Ω →
        Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin → 0 < nR → 1 < dR →
        (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR)) →
        (∀ i, AnalyticOnNhd ℂ (μ i) (Ω ×ˢ k5Tube nR dR)) →
        (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
          M i (p, z) = generationFlatToPhysical z ∧
          fderiv ℂ (fun w => M i (p, w)) z = fderiv ℂ generationFlatToPhysical z) →
        (∀ p ∈ Ω, AN9MoserFlowAt P W p (k5Tube nR dR) M μ) →
        ∃ (I E4 : (GenerationParam k × ℂ) × MPt → MPt) (ρE : ℝ), 0 < ρE ∧
        ∀ cap : ℝ, 0 < cap →
        ∃ (N : Set (GenerationParam k)) (δ Rd r rg aff δ₁ R₁ η m : ℝ)
          (J : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
          (G : ((GenerationParam k × ℂ) × MPt → ℂ) → GenerationParam k × ℂ →
            StoredRayTuple ℂ),
          δ₁ ≤ cap ∧ 12 * δ₁ ≤ ρE ∧ δ₁ ≤ W.chartRadius ∧
          (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y ∈ Metric.ball (0 : MPt) ρE,
            AnalyticAt ℂ I ((p, ε), y) ∧ AnalyticAt ℂ E4 ((p, ε), y) ∧
            AnalyticAt ℂ I ((p, ε), E4 ((p, ε), y)) ∧ AnalyticAt ℂ E4 ((p, ε), I ((p, ε), y)) ∧
            I ((p, ε), E4 ((p, ε), y)) = y ∧ E4 ((p, ε), I ((p, ε), y)) = y) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
            storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) true x =
              I ((p, ε), x) ∧
            storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) false x =
              E4 ((p, ε), x)) ∧
          0 < δ ∧ δ ≤ nR ∧ 1 < Rd ∧ Rd ≤ dR ∧ Rd ≤ 5 / 4 ∧ 0 < r ∧ r ≤ rg ∧ 0 < aff ∧
          0 < m ∧ 0 < δ₁ ∧ 1 < R₁ ∧ η < 1 ∧ 3 / 4 < η - m ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
            launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)
              (.density false) x = dens ((p, ε), x) ∧
            launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)
              (.density true) x = (dens ((p, ε), x))⁻¹) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y ∈ Metric.ball (0 : MPt) r,
            AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens w.1)
              w.1) true w.2)
              ((p, ε), y) ∧
            AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens w.1)
              w.1) false w.2)
              ((p, ε), y) ∧
            storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
              (G dens (p, ε)) (p, ε)) false (storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
              (G dens (p, ε)) (p, ε)) true y) = y) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
            m' ≤ rg → ∀ s, AN49SuppliedComponent s →
            StoredRayAnalyticOn N Tc (dom δ Rd r' rg aff δ₁ R₁ η m')
              (fun p ε => launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
                (G dens (p, ε)) (p, ε)) s) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
            m' ≤ rg → ∀ i j,
            (∀ q, StoredRayAnalyticOn N Tc (dom δ Rd r' rg aff δ₁ R₁ η m')
              (fun p ε => launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
                (G dens (p, ε)) (p, ε)) (.contact i j q)) ∧
            componentAnalyticOn (E := P9Pt) N Tc
              ((dom δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false))
              (fun p ε => an49NormalizedMultiplier (launchMoserFields M J μ
                (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε))
                (an49Transition P W p ε) (an49Scale P W p ε) i j) ∧
            ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ z : P9Pt,
              z ∈ (dom δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false) →
              an49NormalizedMultiplier (launchMoserFields M J μ
                (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε))
                (an49Transition P W p ε) (an49Scale P W p ε) i j z ≠ 0) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ i j,
            launchConjugateOverlap (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
                (G dens (p, ε)) (p, ε)) (fun _ => k5Tube δ Rd) (an49Overlap P W p ε)
                (an49Transition P W p ε) i j ⊆
              launchOverlapCore δ Rd η i j) ∧
          (∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ m' : ℝ, 0 < m' → m' ≤ m →
          ∀ dens : (GenerationParam k × ℂ) × MPt → ℂ, (∀ q x, dens (q, x) ≠ 0) →
            (∀ q, dens (q, 0) = 1) →
          ∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ)
            (Gt : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
            (Ht : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
            (It Xt Tt : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ))
            (comparison : GenerationParam k → ℂ → RayHom K5Chart K5Chart),
            AN49OuterClause a W (an49NormalizerGen P W N Tc (dom δ Rd r' rg aff δ₁ R₁ η m')
              (fun p ε => launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
                (G dens (p, ε)) (p, ε)) opt bound Gt Ht It Xt Tt comparison) ∧
            AN49NormalizerInputs P W (an49NormalizerGen P W N Tc (dom δ Rd r' rg aff δ₁ R₁ η m')
              (fun p ε => launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
                (G dens (p, ε)) (p, ε)) opt bound Gt Ht It Xt Tt comparison)) ∧
          R₁ ≤ 1 + cap ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i : K5Chart),
            ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
            storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i false z ∈ launchPhysicalTube δ₁ R₁) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i j : K5Chart),
            ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
            (i.2 ≠ j.2 → 1 / 2 < ‖storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i false z 3‖) ∧
            (i.1 ≠ j.1 → 1 / 2 < ‖storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i false z 4‖)) ∧
          (∃ lam : ℝ, 0 < lam ∧ ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i : K5Chart),
            ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
            lam < ‖(launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) (.moserMultiplier i false) z‖) ∧
          (∃ nJ dJ : ℝ, δ + m < nJ ∧ Rd + m < dJ ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
              ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i j : K5Chart),
              ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
              storedPoint (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i j z ∈ k5Tube nJ dJ ∧
              storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) j false (storedPoint (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i j z) =
                an49Transition P W p ε i j (storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i false z)) ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart) (q : Fin 5),
              componentAnalyticOn (E := P9Pt) N Tc (k5Tube nJ dJ)
                (fun p ε => (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) (.moser i false q))) ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart),
              componentAnalyticOn (E := P9Pt) N Tc (k5Tube nJ dJ)
                (fun p ε => (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) (.moserMultiplier i false))) ∧
            ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
              ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i : K5Chart), ∀ z ∈ k5Tube nJ dJ,
              (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) (.moserMultiplier i false) z ≠ 0) ∧
          (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ₁ ∧ ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i : K5Chart) (y : P9Pt),
            ‖y 0‖ < δ' → ‖y 1‖ < δ' → ‖y 2‖ < δ' → ‖y 3‖ ≤ 1 → ‖y 4‖ ≤ 1 →
            ∃ z ∈ k5Tube δ Rd, storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i false z = y ∧ storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i true y = z) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y : MPt,
            ‖y‖ < ρE → ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖) ∧
          r ≤ ρE ∧
          (∃ S : Set ((GenerationParam k × ℂ) × MPt), IsOpen S ∧
            (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc,
              ∀ x ∈ Metric.ball (0 : MPt) ρE, ((p, ε), x) ∈ S) ∧
            AnalyticOnNhd ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
              ∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
                ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
                  (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) S ∧
            (∀ w ∈ S, ‖(∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
                FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
                  (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) / 4 - 1‖ < 1 / 2) ∧
            (∀ w ∈ S, (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
                (W.metric w.1.1 w.1.2) w.2).det ≠ 0) ∧
            (∀ w ∈ S, w.2 = 0 → (∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
                FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
                  (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) = 4)) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc,
            ∀ x ∈ Metric.ball (0 : MPt) ρE, ‖I ((p, ε), x)‖ < W.chartRadius / 5) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y : MPt, ‖y‖ < ρE →
            ‖E4 ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧ ‖I ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
            ‖(∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
                ((ActualNonlinearMetricPullback.pullback (fun x => I ((p, ε), x))
                  (W.metric p ε) y)⁻¹) i j) / 4 - 1‖ ≤ ‖y‖ / ρE)

/-- Universal-witness, arbitrary-radius core construction on `dom`, matching
`AN49CoreConstructionOnM dom` with `∀ W, IsProp61AnalyticWitness P a Tb Tin W` and
`1 < Tc < Tb < Tin`. -/
def AN49CoreConstructionGen
    (dom : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → GenerationDomains) : Prop :=
  ∀ (Tc Tb Tin : ℝ), 1 < Tc → Tc < Tb → Tb < Tin →
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∀ (W : CartanGenerationWitness k), IsProp61AnalyticWitness P a Tb Tin W →
        ∃ (I E4 : (GenerationParam k × ℂ) × MPt → MPt) (ρE : ℝ), 0 < ρE ∧
        ∀ cap : ℝ, 0 < cap →
        ∃ (N : Set (GenerationParam k)) (δ Rd r rg aff δ₁ R₁ η m : ℝ)
          (Yd : ((GenerationParam k × ℂ) × MPt → ℂ) → GenerationParam k → ℂ →
            StoredRayTuple ℂ),
          δ₁ ≤ cap ∧ 12 * δ₁ ≤ ρE ∧ δ₁ ≤ W.chartRadius ∧
          (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y ∈ Metric.ball (0 : MPt) ρE,
            AnalyticAt ℂ I ((p, ε), y) ∧ AnalyticAt ℂ E4 ((p, ε), y) ∧
            AnalyticAt ℂ I ((p, ε), E4 ((p, ε), y)) ∧ AnalyticAt ℂ E4 ((p, ε), I ((p, ε), y)) ∧
            I ((p, ε), E4 ((p, ε), y)) = y ∧ E4 ((p, ε), I ((p, ε), y)) = y) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
            storedEval (Yd dens p ε) true x = I ((p, ε), x) ∧
            storedEval (Yd dens p ε) false x = E4 ((p, ε), x)) ∧
          0 < δ ∧ 1 < Rd ∧ Rd ≤ 5 / 4 ∧ 0 < r ∧ r ≤ rg ∧ 0 < aff ∧
          0 < m ∧ 0 < δ₁ ∧ 1 < R₁ ∧ η < 1 ∧ 3 / 4 < η - m ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
            Yd dens p ε (.density false) x = dens ((p, ε), x) ∧
            Yd dens p ε (.density true) x = (dens ((p, ε), x))⁻¹) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y ∈ Metric.ball (0 : MPt) r,
            AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (Yd dens w.1.1 w.1.2) true w.2)
              ((p, ε), y) ∧
            AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (Yd dens w.1.1 w.1.2) false w.2)
              ((p, ε), y) ∧
            storedEval (Yd dens p ε) false (storedEval (Yd dens p ε) true y) = y) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
            m' ≤ rg → ∀ s, AN49SuppliedComponent s →
            StoredRayAnalyticOn N Tc (dom δ Rd r' rg aff δ₁ R₁ η m')
              (Yd dens) s) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ)
              (i j : K5Chart) (z : P9Pt),
            Yd dens p ε (.multiplier i j false) z = an49NormalizedMultiplier (Yd dens p ε)
              (an49Transition P W p ε) (an49Scale P W p ε) i j z ∧
            Yd dens p ε (.multiplier i j true) z = (an49NormalizedMultiplier (Yd dens p ε)
              (an49Transition P W p ε) (an49Scale P W p ε) i j z)⁻¹) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
            m' ≤ rg → ∀ i j,
            (∀ q, StoredRayAnalyticOn N Tc (dom δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
              (.contact i j q)) ∧
            (∀ inv, StoredRayAnalyticOn N Tc (dom δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
              (.multiplier i j inv)) ∧
            ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ z : P9Pt,
              z ∈ (dom δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false) →
              an49NormalizedMultiplier (Yd dens p ε) (an49Transition P W p ε)
                (an49Scale P W p ε) i j z ≠ 0) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ)
              (i j : K5Chart) (z : P9Pt),
            storedPoint (Yd dens p ε) i j z =
              launchConjugateTransition (Yd dens p ε) (an49Transition P W p ε) i j z) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ i j,
            launchConjugateOverlap (Yd dens p ε) (fun _ => k5Tube δ Rd) (an49Overlap P W p ε)
                (an49Transition P W p ε) i j ⊆
              launchOverlapCore δ Rd η i j) ∧
          (∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ m' : ℝ, 0 < m' → m' ≤ m →
          ∀ dens : (GenerationParam k × ℂ) × MPt → ℂ, (∀ q x, dens (q, x) ≠ 0) →
            (∀ q, dens (q, 0) = 1) →
          ∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ)
            (Gt : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
            (Ht : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
            (It Xt Tt : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ))
            (comparison : GenerationParam k → ℂ → RayHom K5Chart K5Chart),
            AN49OuterClause a W (an49NormalizerGen P W N Tc (dom δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
              opt bound Gt Ht It Xt Tt comparison) ∧
            AN49NormalizerInputs P W (an49NormalizerGen P W N Tc (dom δ Rd r' rg aff δ₁ R₁ η m')
              (Yd dens) opt bound Gt Ht It Xt Tt comparison) ∧
            AN49LaunchCore P a W (an49NormalizerGen P W N Tc (dom δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
              opt bound Gt Ht It Xt Tt comparison)) ∧
          R₁ ≤ 1 + cap ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i : K5Chart),
            ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
            storedMoser (Yd dens p ε) i false z ∈ launchPhysicalTube δ₁ R₁) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i j : K5Chart),
            ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
            (i.2 ≠ j.2 → 1 / 2 < ‖storedMoser (Yd dens p ε) i false z 3‖) ∧
            (i.1 ≠ j.1 → 1 / 2 < ‖storedMoser (Yd dens p ε) i false z 4‖)) ∧
          (∃ lam : ℝ, 0 < lam ∧ ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i : K5Chart),
            ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
            lam < ‖(Yd dens p ε) (.moserMultiplier i false) z‖) ∧
          (∃ nJ dJ : ℝ, δ + m < nJ ∧ Rd + m < dJ ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
              ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i j : K5Chart),
              ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
              storedPoint (Yd dens p ε) i j z ∈ k5Tube nJ dJ ∧
              storedMoser (Yd dens p ε) j false (storedPoint (Yd dens p ε) i j z) =
                an49Transition P W p ε i j (storedMoser (Yd dens p ε) i false z)) ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart) (q : Fin 5),
              componentAnalyticOn (E := P9Pt) N Tc (k5Tube nJ dJ)
                (fun p ε => (Yd dens p ε) (.moser i false q))) ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart),
              componentAnalyticOn (E := P9Pt) N Tc (k5Tube nJ dJ)
                (fun p ε => (Yd dens p ε) (.moserMultiplier i false))) ∧
            ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
              ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i : K5Chart), ∀ z ∈ k5Tube nJ dJ,
              (Yd dens p ε) (.moserMultiplier i false) z ≠ 0) ∧
          (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ₁ ∧ ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i : K5Chart) (y : P9Pt),
            ‖y 0‖ < δ' → ‖y 1‖ < δ' → ‖y 2‖ < δ' → ‖y 3‖ ≤ 1 → ‖y 4‖ ≤ 1 →
            ∃ z ∈ k5Tube δ Rd, storedMoser (Yd dens p ε) i false z = y ∧ storedMoser (Yd dens p ε) i true y = z) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y : MPt,
            ‖y‖ < ρE → ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖) ∧
          r ≤ ρE ∧
          (∃ S : Set ((GenerationParam k × ℂ) × MPt), IsOpen S ∧
            (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc,
              ∀ x ∈ Metric.ball (0 : MPt) ρE, ((p, ε), x) ∈ S) ∧
            AnalyticOnNhd ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
              ∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
                ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
                  (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) S ∧
            (∀ w ∈ S, ‖(∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
                FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
                  (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) / 4 - 1‖ < 1 / 2) ∧
            (∀ w ∈ S, (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
                (W.metric w.1.1 w.1.2) w.2).det ≠ 0) ∧
            (∀ w ∈ S, w.2 = 0 → (∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
                FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
                  (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) = 4)) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc,
            ∀ x ∈ Metric.ball (0 : MPt) ρE, ‖I ((p, ε), x)‖ < W.chartRadius / 5) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ y : MPt, ‖y‖ < ρE →
            ‖E4 ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧ ‖I ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
            ‖(∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
                ((ActualNonlinearMetricPullback.pullback (fun x => I ((p, ε), x))
                  (W.metric p ε) y)⁻¹) i j) / 4 - 1‖ ≤ ‖y‖ / ρE)

end ProjectiveTwistorEinsteinGerms.Cards

end
