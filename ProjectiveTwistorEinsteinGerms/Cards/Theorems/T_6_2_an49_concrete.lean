module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1

/-!
# Statement card: concrete analytic optics facts from the per-point bundle (Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1266–1276.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

/-- Concrete analytic optics facts `AN17OpticsAnalyticFacts` for `an20Ray`, `an49HypHitTime`,
and `an49Fu` from the per-point bundle `AN49PointBundle`. -/
def T_6_2_an49_concrete : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
    IsCartanGenerationWitness P a W → AN49LaunchCore P a W B →
  ∀ {p : GenerationParam k}, p ∈ B.nearby → ∀ {ε : ℂ},
    ε ∈ Metric.closedBall (0 : ℂ) B.Tc →
  ∀ {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt}
    {Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt},
    O₀ = (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      (P.physicalChart i) (P.physicalChart j)) →
    φ₀ = hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      P.physicalChart →
    Q₀ = skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      P.physicalChart →
  ∀ {c₁ : K5Chart → K5Chart → P9Pt → ℂ} {G₁ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ}
    {H₁ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ} {I₁ X₁ T₁ : K5Chart → P9Pt → (Fin 6 → ℂ)},
    B.ray p ε = an49NormalizedRay B.D (B.Y p ε) O₀ φ₀ c₁ Q₀ G₁ H₁ I₁ X₁ T₁ →
  ∀ (Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt),
    Qout p ε = an49PulledSkyRep (B.Y p ε) B.D.chart O₀ φ₀ Q₀ →
  ∀ {ρX ρ δ₁ : ℝ}, 0 < δ₁ → 4 * δ₁ ≤ ρX →
  ∀ {X : K5Chart → P9Pt → ℂ → MPt} {τ : K5Chart → K5Chart → P9Pt → ℂ}
    {Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ} {cu : K5Chart → K5Chart → P9Pt → ℂˣ}
    {g : MetricField},
    X = (fun i z => an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) ρX i z) →
    τ = (fun i j z => an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) ρ (B.Y p ε) i j z) →
    Fm = (fun i _ z => an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) ρX (B.Y p ε) i z) →
    (∀ i j z, storedPoint (B.Y p ε) i j z = launchConjugateTransition (B.Y p ε) φ₀ i j z) →
    (∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart O₀ φ₀ i j,
      (cu i j z : ℂ) = an49NormalizedMultiplier (B.Y p ε) φ₀ c₁ i j z) →
    (∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart O₀ φ₀ i j,
      AN49PointBundle P W B p ε O₀ φ₀ Q₀ X τ g ρX ρ δ₁ i j z) →
    AN17OpticsAnalyticFacts P B.D (B.Y p ε) X τ Fm cu ((an49SwapSky B Qout).ray p ε) g

end ProjectiveTwistorEinsteinGerms.Cards
