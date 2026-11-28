module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1

/-!
# Statement card: AN39 geometry group (`an39_geomGroup`, Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Geometry group of the concrete ray endpoints and tangent-sky graph (`an39_geomGroup`). -/
def T_6_2_an39_geom_group : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k},
    IsCartanGenerationWitness P a W →
    ∀ {p : GenerationParam k}, p ∈ a.base → ∀ {ε : ℂ}, ε ∈ Metric.closedBall (0 : ℂ) W.Tb →
    ∀ (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt) {δ δ₁ R₁ ρE ρ : ℝ},
      (∀ l, ∀ y ∈ V l, storedMoser Y l false y ∈ launchPhysicalTube δ₁ R₁) →
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) →
      δ₁ ≤ W.chartRadius → R₁ ≤ 65 / 64 →
      (∀ l, ∀ v ∈ V l, storedMoser Y l true (storedMoser Y l false v) = v) →
      (∀ l, ∀ y ∈ V l, Y (.moserMultiplier l false) y ≠ 0) →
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
      4 * δ₁ ≤ δ → 18 * δ₁ < W.chartRadius / 5 →
      (∀ y ∈ Metric.ball (0 : MPt) ρE, storedEval Y true (storedEval Y false y) = y) →
      18 * δ₁ ≤ ρE → 5 / 4 * δ₁ ≤ ρ → ρ ≤ W.timeRadius →
    ∀ (i j : K5Chart) {z : P9Pt},
      z ∈ launchConjugateOverlap Y V
        (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          (P.physicalChart i) (P.physicalChart j))
        (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          P.physicalChart) i j →
      ∃ (A Bb : Bool) (w₀ : ℂ → ℂ × ℂ) (e₀ f₀ : Fin 2 → P9Pt) (M : ℂ → Fin 2 → Fin 2 → ℂ),
        P.physicalChart i = (!A, !Bb) ∧
        IsTangentSkyGraph
          (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
            (P.physicalChart i) (P.physicalChart j))
          (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
          (generationRayForms (W.ray p ε))
          (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
          i (storedMoser Y i false z) (!A) (!Bb)
          (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z)
          w₀ e₀ f₀ (Metric.ball (0 : ℂ) (4 * δ₁)) M ∧
        (∀ s ∈ Metric.ball (0 : ℂ) (4 * δ₁), opticalPotential M s = 0) ∧
        DifferentiableOn ℂ w₀ (Metric.ball (0 : ℂ) (4 * δ₁)) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁), ‖(w₀ t).1‖ < 5 / 4 ∧ ‖(w₀ t).2‖ < 5 / 4) ∧
        (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁),
          ‖an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t‖ <
            W.chartRadius / 5) ∧
        z ∈ V i ∧
        storedMoser Y i false z ∈ launchPhysicalTube δ₁ R₁ ∧
        Y (.moserMultiplier i false) z ≠ 0 ∧
        (∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁),
          storedEval Y true (storedEval Y false
            (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t)) =
          an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z t) ∧
        an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z 0 =
          hitBase (P.physicalChart i) (storedMoser Y i false z) ∧
        (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
          an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
            (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) ∈
          Metric.ball (0 : ℂ) (5 / 4 * δ₁) ∧
        an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z
          (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
            an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
              (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0) =
          hitBase (P.physicalChart j) (storedMoser Y j false (launchConjugateTransition Y
            (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
              P.physicalChart) i j z)) ∧
        launchConjugateTransition Y
          (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
            P.physicalChart) i j z ∈ V j ∧
        Y (.moserMultiplier j false) (launchConjugateTransition Y
          (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
            P.physicalChart) i j z) ≠ 0 ∧
        an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y j
          (launchConjugateTransition Y
            (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
              P.physicalChart) i j z) 0 =
          hitBase (P.physicalChart j) (storedMoser Y j false (launchConjugateTransition Y
            (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
              P.physicalChart) i j z)) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁),
          storedEval Y true (storedEval Y false (an20PhysRay P.physicalChart (W.frame p ε)
            (W.geodesic p ε) Y j (launchConjugateTransition Y
              (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
                P.physicalChart) i j z) t)) =
          an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y j
            (launchConjugateTransition Y
              (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
                P.physicalChart) i j z) t

end ProjectiveTwistorEinsteinGerms.Cards
