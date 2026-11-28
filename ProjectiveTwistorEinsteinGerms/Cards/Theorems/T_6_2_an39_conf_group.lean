module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

/-!
# Statement card: AN39 ray confinement group (`an39_confGroup`, Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Confinement group: convex open ray disc containing `0` and the hit time inside `ball 0 rP`
(`an39_confGroup`). -/
def T_6_2_an39_conf_group : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k},
    IsCartanGenerationWitness P a W →
    ∀ {p : GenerationParam k}, p ∈ a.base → ∀ {ε : ℂ}, ε ∈ Metric.closedBall (0 : ℂ) W.Tb →
    ∀ (Y : StoredRayTuple ℂ) {δ₁ R₁ ρX ρE ρ rP : ℝ},
      0 < δ₁ → 4 * δ₁ ≤ ρX →
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) →
      δ₁ ≤ W.chartRadius → R₁ ≤ 65 / 64 → ρX ≤ W.timeRadius →
      δ₁ + 417 / 100 * ρX < ρE / 600 →
      (∀ x : MPt, ‖x‖ < ρE → DifferentiableAt ℂ (storedEval Y false) x) →
      (∀ (Γ : ℂ → MPt) (ρc : ℝ), (∀ t ∈ Metric.ball (0 : ℂ) ρc, ‖Γ t‖ < ρE / 600) →
        ∀ t ∈ Metric.ball (0 : ℂ) ρc,
          ‖Y (.density false) (storedEval Y false (Γ t)) ^ 2 - 1‖ ≤ 1 / 300) →
      (∀ y : MPt, ‖y‖ < rP → ‖storedEval Y false y - y‖ ≤ ‖y‖ / 100) →
      (∀ y : MPt, ‖y‖ < rP → ‖storedEval Y true y - y‖ ≤ ‖y‖ / 100) →
    ∀ (i j : K5Chart) {z : P9Pt},
      storedMoser Y i false z ∈ launchPhysicalTube δ₁ R₁ →
      Y (.moserMultiplier i false) z ≠ 0 →
      (∀ t ∈ Metric.ball (0 : ℂ) ρX, AnalyticAt ℂ (fun s => Y (.density false) (storedEval Y false
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s))) t) →
      (∀ t ∈ Metric.ball (0 : ℂ) ρX, ‖Y (.density false) (storedEval Y false (an20PhysRay
        P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t)) ^ 2 - 1‖ ≤ 1 / 2) →
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z 0 =
        hitBase (P.physicalChart i) (storedMoser Y i false z) →
      storedEval Y true (storedEval Y false
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z 0)) =
        an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z 0 →
      (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
        an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
          (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈
        Metric.ball (0 : ℂ) (5 / 4 * δ₁) →
    ∀ {y₁ : MPt},
      an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z
        (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) = y₁ →
      storedEval Y true (storedEval Y false (an20PhysRay P.physicalChart (W.frame p ε)
        (W.geodesic p ε) Y i z (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0))) =
        an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z
          (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
            an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
              (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) →
      ‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ < rP / 2 →
      ‖storedEval Y false y₁‖ < rP / 2 →
      ∃ U' : Set ℂ, IsOpen U' ∧ Convex ℝ U' ∧ (0 : ℂ) ∈ U' ∧
        an20ChartUnit Y i z * an20Clock1 (an20Rate Y (an20PhysRay P.physicalChart (W.frame p ε)
          (W.geodesic p ε) Y i z))
          (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
            an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
              (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈ U' ∧
        ∀ u ∈ U', an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) Y ρX i z u ∈
          Metric.ball (0 : MPt) rP

end ProjectiveTwistorEinsteinGerms.Cards
