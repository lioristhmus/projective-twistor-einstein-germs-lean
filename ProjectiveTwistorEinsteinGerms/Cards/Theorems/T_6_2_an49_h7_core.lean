module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_core_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1

/-!
# Statement card: clause (7) (`h7`) ray equation from the AN7 core (Section 6.2, Supplier #9)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1266–1276.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- Supplier #9: clause (7) (`h7`) ray equation for `an20Ray` and the sky-swapped family
`an49MixSky` derived directly from `AN49LaunchCore`, `IsCartanGenerationWitness`, core reads,
and `5076 * δ₁ ≤ W.timeRadius`. -/
def T_6_2_an49_h7_core : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a₀ : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
    IsCartanGenerationWitness P a₀ W → AN49LaunchCore P a₀ W B →
  ∀ {p : GenerationParam k}, p ∈ B.nearby → ∀ {ε : ℂ}, ε ∈ Metric.closedBall (0 : ℂ) B.Tc →
  ∀ {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt},
    O₀ = (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      (P.physicalChart i) (P.physicalChart j)) →
    φ₀ = hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      P.physicalChart →
    Q₀ = skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart →
  ∀ {c₁ : K5Chart → K5Chart → P9Pt → ℂ} {G₁ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ}
    {H₁ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ} {I₁ X₁ T₁ : K5Chart → P9Pt → (Fin 6 → ℂ)},
    B.ray p ε = an49NormalizedRay B.D (B.Y p ε) O₀ φ₀ c₁ Q₀ G₁ H₁ I₁ X₁ T₁ →
  ∀ {ρX δ₁ R₁ : ℝ} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (I E4 : Q × MPt → MPt) (dens tr : Q × MPt → ℂ) (q : Q) (ρE : ℝ) {S : Set (Q × MPt)},
    (∀ x, storedEval (B.Y p ε) true x = I (q, x) ∧ storedEval (B.Y p ε) false x = E4 (q, x)) →
    (∀ x, (B.Y p ε) (.density false) x = dens (q, x)) → (∀ x, dens (q, x) ≠ 0) →
    (∀ y ∈ Metric.ball (0 : MPt) ρE, AnalyticAt ℂ I (q, y) ∧ AnalyticAt ℂ E4 (q, y) ∧
      AnalyticAt ℂ I (q, E4 (q, y)) ∧ AnalyticAt ℂ E4 (q, I (q, y)) ∧
      I (q, E4 (q, y)) = y ∧ E4 (q, I (q, y)) = y) →
    AnalyticOnNhd ℂ dens S → (∀ w ∈ S, 4 * dens w ^ 2 = tr w) →
    (∀ w ∈ S, ‖tr w / 4 - 1‖ < 1 / 2) → (∀ x ∈ Metric.ball (0 : MPt) ρE, (q, x) ∈ S) →
    (∀ y : MPt, ‖y‖ < ρE → ‖E4 (q, y)‖ ≤ 2 * ‖y‖) →
    (∀ l, ∀ y ∈ B.D.chart l, storedMoser (B.Y p ε) l false y ∈ launchPhysicalTube δ₁ R₁) →
    (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) →
    0 < δ₁ → 4 * δ₁ ≤ ρX → δ₁ ≤ W.chartRadius → R₁ ≤ 65 / 64 →
    ρX ≤ W.timeRadius → 2 * (δ₁ + 417 / 100 * ρX) < ρE →
    18 * δ₁ < W.chartRadius / 5 → 18 * δ₁ ≤ ρE → 5076 * δ₁ ≤ W.timeRadius →
    (∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart O₀ φ₀ i j,
      AnalyticAt ℂ (storedMoser (B.Y p ε) i false) z ∧
        AnalyticAt ℂ (storedMoser (B.Y p ε) i true) (storedMoser (B.Y p ε) i false z)) →
    ∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart O₀ φ₀ i j,
      ∀ (A Bb : Bool) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (M : ℂ → Fin 2 → Fin 2 → ℂ),
        P.physicalChart i = (!A, !Bb) →
        IsTangentSkyGraph O₀ φ₀ (generationRayForms (W.ray p ε)) Q₀ i
          (storedMoser (B.Y p ε) i false z) (!A) (!Bb)
          (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z) w₀ e₀ f₀
          (Metric.ball (0 : ℂ) (4 * δ₁)) M →
        (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁), ‖(w₀ t).1‖ < 5 / 4 ∧ ‖(w₀ t).2‖ < 5 / 4) →
        ∀ t ∈ Metric.ball (0 : ℂ) (2 * ‖an20ChartUnit (B.Y p ε) i z‖ * δ₁), ∀ v : MPt,
          metricPair (generationAuxMetric (B.Y p ε) (W.metric p ε)
              (an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) ρX i z t))
            (deriv (an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) ρX i z) t)
            v =
          skyKod (launchConjugateTransition (B.Y p ε) φ₀) (fun _ z' => k5AlphaCLM z')
            (an49MixSky B.D.pointRadius (launchPulledSky (B.Y p ε) Q₀)
              (an49PulledSkyRep (B.Y p ε) B.D.chart O₀ φ₀ Q₀))
            (an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) ρX i z t) v A Bb
            (-w₀ (an20ClockInv1 (an20Rate (B.Y p ε)
              (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z)) ρX
              (t / an20ChartUnit (B.Y p ε) i z)))
            i

end ProjectiveTwistorEinsteinGerms.Cards
