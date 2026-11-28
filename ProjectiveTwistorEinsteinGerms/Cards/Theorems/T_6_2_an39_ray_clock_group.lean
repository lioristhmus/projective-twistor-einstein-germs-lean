module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1

/-!
# Statement card: AN39 ray-clock differentiability and evaluation group (`an39_rayClockGroup`, Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1243, L1271–1275.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Differentiability and inverse-evaluation identity of `an20Ray` on the parameter disc
(`an39_rayClockGroup`). -/
def T_6_2_an39_ray_clock_group : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k},
    IsCartanGenerationWitness P a W →
    ∀ {p : GenerationParam k}, p ∈ a.base → ∀ {ε : ℂ}, ε ∈ Metric.closedBall (0 : ℂ) W.Tb →
    ∀ (Y : StoredRayTuple ℂ) {δ₁ R₁ ρX ρE : ℝ},
      0 < δ₁ → 4 * δ₁ ≤ ρX →
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) →
      δ₁ ≤ W.chartRadius → R₁ ≤ 65 / 64 → ρX ≤ W.timeRadius →
      2 * (δ₁ + 417 / 100 * ρX) < ρE →
      (∀ x : MPt, ‖x‖ < ρE → DifferentiableAt ℂ (storedEval Y false) x) →
    ∀ (i : K5Chart) {z : P9Pt},
      storedMoser Y i false z ∈ launchPhysicalTube δ₁ R₁ →
      Y (.moserMultiplier i false) z ≠ 0 →
      (∀ t ∈ Metric.ball (0 : ℂ) ρX, AnalyticAt ℂ (fun s => Y (.density false) (storedEval Y false
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s))) t) →
      (∀ t ∈ Metric.ball (0 : ℂ) ρX, ‖Y (.density false) (storedEval Y false (an20PhysRay
        P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t)) ^ 2 - 1‖ ≤ 1 / 2) →
      (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁), storedEval Y true (storedEval Y false (an20PhysRay
        P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t)) = an20PhysRay P.physicalChart
        (W.frame p ε) (W.geodesic p ε) Y i z t) →
      DifferentiableOn ℂ (an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) Y ρX i z)
          (Metric.ball (0 : ℂ) (2 * ‖an20ChartUnit Y i z‖ * δ₁)) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) (2 * ‖an20ChartUnit Y i z‖ * δ₁),
        storedEval Y true (an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) Y ρX i z u) =
          an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z
            (an32Time (fun t => Y (.density false) (storedEval Y false (an20PhysRay
              P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t))) ρX (an20ChartUnit Y i z) u)

end ProjectiveTwistorEinsteinGerms.Cards
