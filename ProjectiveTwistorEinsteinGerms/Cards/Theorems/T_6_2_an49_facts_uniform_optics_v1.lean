module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1

/-!
# Statement card: uniform-length fresh stored optics, potential bound `K`, and Grönwall matrix
norm bounds (`T_6_2_an49_facts_uniform_optics_v1`, Section 6.2, Track 6.2-N3)

N3 upgrade combining `T_6_2_an49_facts_of_reads` and `T_6_2_an49_facts_shrink`:
for any Cartan witness `W`, launch core `B`, point `(p, ε)` with uniform Moser multiplier bounds
`0 < lam < ‖μ_i(z)‖ ≤ Mμ`, and any shrunk domain `D` with `0 < D.pointRadius ≤ B.D.pointRadius`,
constructs `IsUniformLaunchFreshStoredOptics P D ℓ ℓMax K (an17Optics ...) ((an49SwapSky B Qout).ray p ε) g`
with explicit `(p, ε, i, j, z)`-uniform constants:
* `ℓ = min (lam * δ₁ / 2) (lam * D.pointRadius / 50)` (from quantitative `T_6_2_an39_conf_uniform_v1`),
* `ℓMax = 2 * Mμ * δ₁`,
* `K = 16 / (lam * δ₁) ^ 2` (from two-step 1-variable Cauchy estimates on the clocked density `σX`
  and the zero-physical-potential optical equation `σX'' + κ σX = 0`),
* `p57OpNorm (F u) ≤ exp (ℓMax * (1 + K))` and `p57OpNorm (F u)⁻¹ ≤ exp (ℓMax * (1 + K))` on `U`
  (from Grönwall's inequality on `Fin 2 → ℂ` with the `ℓ∞` norm).

Polymorphic in `(W, B.Tc, W.Tb, W.Tin)` for direct reuse in both Track 6.2-N3 and Track 6.2-U.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1271–1273).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

/-- Uniform-length fresh stored optics (including shrinking in `D.pointRadius`) with explicit
uniform ray disc margin `ℓ`, outer radius `ℓMax`, potential bound `K`, and Grönwall bounds
`exp (ℓMax * (1 + K))`. -/
def T_6_2_an49_facts_uniform_optics_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
    IsCartanGenerationWitness P a W → AN49LaunchCore P a W B →
    ∀ {p : GenerationParam k}, p ∈ B.nearby → ∀ {ε : ℂ},
      ε ∈ Metric.closedBall (0 : ℂ) B.Tc → p ∈ a.base → ε ∈ Metric.closedBall (0 : ℂ) W.Tb →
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
    ∀ {ρX ρ δ₁ δ R₁ ρE lam Mμ : ℝ} {cu : K5Chart → K5Chart → P9Pt → ℂˣ} {g : MetricField},
      (∀ i j z, storedPoint (B.Y p ε) i j z = launchConjugateTransition (B.Y p ε) φ₀ i j z) →
      (∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart O₀ φ₀ i j,
        (cu i j z : ℂ) = an49NormalizedMultiplier (B.Y p ε) φ₀ c₁ i j z) →
      (∀ l, ∀ y ∈ B.D.chart l, storedMoser (B.Y p ε) l false y ∈ launchPhysicalTube δ₁ R₁) →
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) →
      0 < lam → lam ≤ Mμ →
      (∀ l, ∀ y ∈ B.D.chart l,
        lam < ‖(B.Y p ε) (.moserMultiplier l false) y‖ ∧
        ‖(B.Y p ε) (.moserMultiplier l false) y‖ ≤ Mμ) →
      (∀ y ∈ Metric.ball (0 : MPt) ρE,
        storedEval (B.Y p ε) true (storedEval (B.Y p ε) false y) = y) →
      (∃ (E4 : (GenerationParam k × ℂ) × MPt → MPt) (dens tr : (GenerationParam k × ℂ) × MPt → ℂ)
          (S : Set ((GenerationParam k × ℂ) × MPt)),
        (∀ x, storedEval (B.Y p ε) false x = E4 ((p, ε), x)) ∧
        (∀ x, (B.Y p ε) (.density false) x = dens ((p, ε), x)) ∧ AnalyticOnNhd ℂ dens S ∧
        (∀ w ∈ S, 4 * dens w ^ 2 = tr w) ∧ (∀ w ∈ S, ‖tr w / 4 - 1‖ < 1 / 2) ∧
        (∀ x ∈ Metric.ball (0 : MPt) ρE, ((p, ε), x) ∈ S) ∧
        (∀ y ∈ Metric.ball (0 : MPt) ρE, AnalyticAt ℂ E4 ((p, ε), y)) ∧
        (∀ y : MPt, ‖y‖ < ρE → ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖)) →
      (∀ x : MPt, ‖x‖ < ρE → DifferentiableAt ℂ (storedEval (B.Y p ε) false) x) →
      (∀ (Γ : ℂ → MPt) (ρc : ℝ), (∀ t ∈ Metric.ball (0 : ℂ) ρc, ‖Γ t‖ < ρE / 600) →
        ∀ t ∈ Metric.ball (0 : ℂ) ρc,
          ‖(B.Y p ε) (.density false) (storedEval (B.Y p ε) false (Γ t)) ^ 2 - 1‖ ≤ 1 / 300) →
      (∀ y : MPt, ‖y‖ < B.D.pointRadius →
        ‖storedEval (B.Y p ε) false y - y‖ ≤ ‖y‖ / 100) →
      (∀ y : MPt, ‖y‖ < B.D.pointRadius →
        ‖storedEval (B.Y p ε) true y - y‖ ≤ ‖y‖ / 100) →
      (0 < δ₁ ∧ R₁ ≤ 65 / 64 ∧ δ₁ ≤ W.chartRadius ∧ 6 * δ₁ ≤ ρX ∧ 4 * δ₁ ≤ δ ∧
        18 * δ₁ < W.chartRadius / 5 ∧ 18 * δ₁ ≤ ρE ∧ 5 / 4 * δ₁ ≤ ρ ∧ ρ ≤ W.timeRadius ∧
        ρX ≤ W.timeRadius ∧ 2 * (δ₁ + 417 / 100 * ρX) < ρE ∧
        δ₁ + 417 / 100 * ρX < ρE / 600) →
      (∀ l, ∀ v ∈ B.D.chart l,
        storedMoser (B.Y p ε) l true (storedMoser (B.Y p ε) l false v) = v) →
      (∀ (l : K5Chart) (w : P9Pt), w ∈ launchPhysicalTube δ₁ R₁ →
        ∃ Yg Zg : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ t : ℂ, ‖t‖ < δ →
            (Yg t).det ≠ 0 ∧ opticalPotential (fun s => (Yg s)⁻¹ * Zg s) t = 0) ∧
          (4 * δ₁ ≤ δ → 18 * δ₁ < W.chartRadius / 5 →
            ‖hitBase (P.physicalChart l) w‖ < δ₁ → ‖w 3‖ ≤ 65 / 64 → ‖w 4‖ ≤ 65 / 64 →
            ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
              IsTangentSkyGraph
                (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
                  W.chartRadius (P.physicalChart i) (P.physicalChart j))
                (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
                  P.physicalChart)
                (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart)
                (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
                  P.physicalChart)
                l w (P.physicalChart l).1 (P.physicalChart l).2
                (W.geodesic p ε (hitBase (P.physicalChart l) w)
                  (canonDir (W.frame p ε) (P.physicalChart l) w))
                (an49Lab (W.frame p ε) (W.geodesic p ε) (P.physicalChart l) w)
                ef fr (Metric.ball 0 (4 * δ₁)) (fun u => (Yg u)⁻¹ * Zg u))) →
      (∀ i, IsOpen (B.D.chart i)) →
      (∀ s, StoredRayAnalyticOn B.nearby B.Tc B.D B.Y s) →
      (∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart O₀ φ₀ i j,
        (∀ q, z ∈ B.D.parent (.moser i false q)) ∧
        (∀ q, storedMoser (B.Y p ε) i false z ∈ B.D.parent (.moser i true q)) ∧
        z ∈ B.D.parent (.moserMultiplier i false)) →
      (∀ i, ∀ y ∈ launchPhysicalTube δ₁ R₁,
        AnalyticAt ℂ (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart i) y) →
      (∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart O₀ φ₀ i j,
        ∀ (A Bb : Bool) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (M : ℂ → Fin 2 → Fin 2 → ℂ),
          P.physicalChart i = (!A, !Bb) →
          IsTangentSkyGraph O₀ φ₀ (generationRayForms (W.ray p ε)) Q₀ i
            (storedMoser (B.Y p ε) i false z) (!A) (!Bb)
            (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z) w₀ e₀ f₀
            (Metric.ball (0 : ℂ) (4 * δ₁)) M →
          (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁), ‖(w₀ t).1‖ < 5 / 4 ∧ ‖(w₀ t).2‖ < 5 / 4) →
          ∀ t ∈ Metric.ball (0 : ℂ) (2 * ‖an20ChartUnit (B.Y p ε) i z‖ * δ₁), ∀ v : MPt,
            metricPair (generationAuxMetric (B.Y p ε) g
                (an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) ρX i z t))
                (deriv (an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) ρX i z) t)
                v =
              skyKod (launchConjugateTransition (B.Y p ε) φ₀) (fun _ z' => k5AlphaCLM z')
                (an49MixSky B.D.pointRadius (launchPulledSky (B.Y p ε) Q₀) (Qout p ε))
                (an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) ρX i z t) v A Bb
                (-w₀ (an20ClockInv1 (an20Rate (B.Y p ε)
                  (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) i z)) ρX
                  (t / an20ChartUnit (B.Y p ε) i z)))
                i) →
      ∀ D : GenerationDomains, 0 < D.pointRadius → D.pointRadius ≤ B.D.pointRadius →
        IsUniformLaunchFreshStoredOptics P D
          (min (lam * δ₁ / 2) (lam * D.pointRadius / 50))
          (2 * Mμ * δ₁)
          (16 / (lam * δ₁) ^ 2)
          (an17Optics (B.Y p ε)
            (fun i z => an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε) ρX i z)
            (fun i j z => an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) ρ (B.Y p ε) i j z)
            (fun i _ z => an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) ρX (B.Y p ε) i z)
            cu)
          ((an49SwapSky B Qout).ray p ε) g

end ProjectiveTwistorEinsteinGerms.Cards

end
