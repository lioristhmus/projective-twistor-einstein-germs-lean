module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1

/-!
# Statement card: analyticity and 1/2-bound of density along physical rays (Section 6.2, Supplier #14)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- Analyticity and 1/2-bound for the stored density squared along every concrete physical ray. -/
def T_6_2_an49_density_group : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k},
    IsCartanGenerationWitness P a W →
    ∀ {p : GenerationParam k}, p ∈ a.base → ∀ {ε : ℂ}, ε ∈ Metric.closedBall (0 : ℂ) W.Tb →
    ∀ (Y : StoredRayTuple ℂ) {δ₁ R₁ ρX ρE : ℝ},
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) → δ₁ ≤ W.chartRadius → R₁ ≤ 65 / 64 →
      ρX ≤ W.timeRadius → 2 * (δ₁ + 417 / 100 * ρX) < ρE →
    ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
      (q : Q) (E4 : Q × MPt → MPt) (dens tr : Q × MPt → ℂ) {S : Set (Q × MPt)},
      (∀ x, storedEval Y false x = E4 (q, x)) → (∀ x, Y (.density false) x = dens (q, x)) →
      AnalyticOnNhd ℂ dens S → (∀ w ∈ S, 4 * dens w ^ 2 = tr w) →
      (∀ w ∈ S, ‖tr w / 4 - 1‖ < 1 / 2) → (∀ x ∈ Metric.ball (0 : MPt) ρE, (q, x) ∈ S) →
      (∀ y ∈ Metric.ball (0 : MPt) ρE, AnalyticAt ℂ E4 (q, y)) →
      (∀ y : MPt, ‖y‖ < ρE → ‖E4 (q, y)‖ ≤ 2 * ‖y‖) →
    ∀ (l : K5Chart) {z : P9Pt}, storedMoser Y l false z ∈ launchPhysicalTube δ₁ R₁ →
      ∀ t ∈ Metric.ball (0 : ℂ) ρX,
        AnalyticAt ℂ (fun s => Y (.density false) (storedEval Y false
          (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y l z s))) t ∧
        ‖Y (.density false) (storedEval Y false
          (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y l z t)) ^ 2 - 1‖ ≤ 1 / 2

end ProjectiveTwistorEinsteinGerms.Cards
