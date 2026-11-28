module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an21_fundamental_v1

/-!
# Statement card: analytic optics facts of replaced normalizer from core and physical graph (Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1266–1276.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

/-- Analytic optics facts `AN17OpticsAnalyticFacts` of the sky-swapped normalizer from the
core, witness, physical tangent-sky graph, and remaining pointwise optics clauses. -/
def T_6_2_an49_facts_core_first : Prop :=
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
  ∀ {X : K5Chart → P9Pt → ℂ → MPt} {τ : K5Chart → K5Chart → P9Pt → ℂ}
    {Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ} {cu : K5Chart → K5Chart → P9Pt → ℂˣ}
    {g : MetricField},
      (∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart O₀ φ₀ i j,
        ∃ (A Bb : Bool) (w : ℂ → ℂ × ℂ) (Ub : Set ℂ)
          (x₀ : ℂ → MPt) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (Dp : Set ℂ)
          (M : ℂ → Fin 2 → Fin 2 → ℂ) (time σX : ℂ → ℂ) (m : ℂ),
          P.physicalChart i = (!A, !Bb) ∧
          IsTangentSkyGraph O₀ φ₀ (generationRayForms (W.ray p ε)) Q₀ i
            (storedMoser (B.Y p ε) i false z) (!A) (!Bb) x₀ w₀ e₀ f₀ Dp M ∧
          (∀ s ∈ Dp, opticalPotential M s = 0) ∧
          IsOpen Ub ∧ (0 : ℂ) ∈ Ub ∧ Set.MapsTo time Ub Dp ∧ DifferentiableOn ℂ time Ub ∧
          (∀ u ∈ Ub, deriv time u ≠ 0) ∧ m ≠ 0 ∧ time 0 = 0 ∧ σX 0 ≠ 0 ∧
          (∀ u ∈ Ub, AnalyticAt ℂ time u ∧ AnalyticAt ℂ σX u ∧ σX u ≠ 0 ∧
            ∀ᶠ s in 𝓝 u, HasDerivAt time ((m * σX s ^ 2)⁻¹) s) ∧
          IsOpen (B.D.chart i) ∧
          AnalyticAt ℂ (storedMoser (B.Y p ε) i false) z ∧
          AnalyticAt ℂ (storedMoser (B.Y p ε) i true) (storedMoser (B.Y p ε) i false z) ∧
          DifferentiableAt ℂ (fun z' : P9Pt => (B.Y p ε) (.moserMultiplier i false) z') z ∧
          DifferentiableAt ℂ (generationRayForms (W.ray p ε) i) (storedMoser (B.Y p ε) i false z) ∧
          DifferentiableOn ℂ (X i z) Ub ∧ DifferentiableOn ℂ w Ub ∧
          (∀ u ∈ Ub, storedEval (B.Y p ε) true (X i z u) = x₀ (time u)) ∧
          (∀ u ∈ Ub, w₀ (time u) = -w u) ∧
          (∀ u ∈ Ub, ‖x₀ (time u)‖ < W.chartRadius / 5) ∧
          (∀ u ∈ Ub, ‖(w u).1‖ < 5 / 4 ∧ ‖(w u).2‖ < 5 / 4) ∧
          Fm i j z = an21Fund σX time m ∧
          Convex ℝ Ub ∧ τ i j z ∈ Ub ∧
          storedEval (B.Y p ε) true (X i z 0) =
            hitBase (P.physicalChart i) (storedMoser (B.Y p ε) i false z) ∧
          storedEval (B.Y p ε) true (X i z (τ i j z)) = hitBase (P.physicalChart j)
            (storedMoser (B.Y p ε) j false (launchConjugateTransition (B.Y p ε) φ₀ i j z)) ∧
          (∀ t ∈ Ub, ∀ v : MPt,
            metricPair (generationAuxMetric (B.Y p ε) g (X i z t)) (deriv (X i z) t) v =
              skyKod (launchConjugateTransition (B.Y p ε) φ₀) (fun _ z' => k5AlphaCLM z')
                (an49MixSky B.D.pointRadius (launchPulledSky (B.Y p ε) Q₀)
                  (an49PulledSkyRep (B.Y p ε) B.D.chart O₀ φ₀ Q₀))
                (X i z t) v A Bb (w t) i) ∧
          (cu i j z : ℂ) = an49NormalizedMultiplier (B.Y p ε) φ₀ c₁ i j z ∧
          launchConjugateTransition (B.Y p ε) φ₀ i j z = storedPoint (B.Y p ε) i j z ∧
          (B.Y p ε) (.density false) (X i z 0) ≠ 0 ∧
          (B.Y p ε) (.density false) (X j (launchConjugateTransition (B.Y p ε) φ₀ i j z) 0) ≠ 0 ∧
          (‖storedEval (B.Y p ε) false
              (hitBase (P.physicalChart i) (storedMoser (B.Y p ε) i false z))‖ <
              B.D.pointRadius / 2 →
            ‖storedEval (B.Y p ε) false (hitBase (P.physicalChart j)
                (storedMoser (B.Y p ε) j false (launchConjugateTransition (B.Y p ε) φ₀ i j z)))‖ <
              B.D.pointRadius / 2 →
            ∃ U' : Set ℂ, IsOpen U' ∧ Convex ℝ U' ∧ (0 : ℂ) ∈ U' ∧ τ i j z ∈ U' ∧
              ∀ u ∈ U', X i z u ∈ Metric.ball (0 : MPt) B.D.pointRadius)) →
    AN17OpticsAnalyticFacts P B.D (B.Y p ε) X τ Fm cu ((an49SwapSky B Qout).ray p ε) g

end ProjectiveTwistorEinsteinGerms.Cards
