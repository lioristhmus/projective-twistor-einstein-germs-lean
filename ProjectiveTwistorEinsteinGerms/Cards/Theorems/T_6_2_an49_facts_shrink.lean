module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_generation_domains_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_conjugate_graph_clause_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an20_clock_ray_v1

/-!
# Statement card: shrinking fresh optics in `D.pointRadius` (Section 6.2, Supplier #11)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Shrinking `AN17OpticsAnalyticFacts` and `IsLaunchFreshStoredOptics` in `D.pointRadius`. -/
def T_6_2_an49_facts_shrink : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k},
    IsCartanGenerationWitness P a W →
    ∀ {p : GenerationParam k}, p ∈ a.base →
    ∀ {ε : ℂ}, ε ∈ Metric.closedBall (0 : ℂ) W.Tb →
    ∀ {D₁ : GenerationDomains} {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart}
      {O₀ : K5Chart → K5Chart → Set P9Pt} {φ₀ : K5Chart → K5Chart → P9Pt → P9Pt},
      O₀ = (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (P.physicalChart i) (P.physicalChart j)) →
      φ₀ = hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        P.physicalChart →
      S.2.1 = launchConjugateOverlap Y D₁.chart O₀ φ₀ →
      S.2.2.1 = launchConjugateTransition Y φ₀ →
    ∀ {ρX ρ δ₁ δ R₁ ρE : ℝ}
      {Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ}
      {cu : K5Chart → K5Chart → P9Pt → ℂˣ} {g : MetricField},
      (∀ l, ∀ y ∈ D₁.chart l, storedMoser Y l false y ∈ launchPhysicalTube δ₁ R₁) →
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) →
      (∀ l, ∀ y ∈ D₁.chart l, Y (.moserMultiplier l false) y ≠ 0) →
      (∀ y ∈ Metric.ball (0 : MPt) ρE, storedEval Y true (storedEval Y false y) = y) →
      (∃ (E4 : (GenerationParam k × ℂ) × MPt → MPt) (dens tr : (GenerationParam k × ℂ) × MPt → ℂ)
          (Sd : Set ((GenerationParam k × ℂ) × MPt)),
        (∀ x, storedEval Y false x = E4 ((p, ε), x)) ∧
        (∀ x, Y (.density false) x = dens ((p, ε), x)) ∧ AnalyticOnNhd ℂ dens Sd ∧
        (∀ w ∈ Sd, 4 * dens w ^ 2 = tr w) ∧ (∀ w ∈ Sd, ‖tr w / 4 - 1‖ < 1 / 2) ∧
        (∀ x ∈ Metric.ball (0 : MPt) ρE, ((p, ε), x) ∈ Sd) ∧
        (∀ y ∈ Metric.ball (0 : MPt) ρE, AnalyticAt ℂ E4 ((p, ε), y)) ∧
        (∀ y : MPt, ‖y‖ < ρE → ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖)) →
      (∀ x : MPt, ‖x‖ < ρE → DifferentiableAt ℂ (storedEval Y false) x) →
      (∀ (Γ : ℂ → MPt) (ρc : ℝ), (∀ t ∈ Metric.ball (0 : ℂ) ρc, ‖Γ t‖ < ρE / 600) →
        ∀ t ∈ Metric.ball (0 : ℂ) ρc,
          ‖Y (.density false) (storedEval Y false (Γ t)) ^ 2 - 1‖ ≤ 1 / 300) →
      (∀ y : MPt, ‖y‖ < D₁.pointRadius → ‖storedEval Y false y - y‖ ≤ ‖y‖ / 100) →
      (∀ y : MPt, ‖y‖ < D₁.pointRadius → ‖storedEval Y true y - y‖ ≤ ‖y‖ / 100) →
      (0 < δ₁ ∧ R₁ ≤ 65 / 64 ∧ δ₁ ≤ W.chartRadius ∧ 4 * δ₁ ≤ ρX ∧ 4 * δ₁ ≤ δ ∧
        18 * δ₁ < W.chartRadius / 5 ∧ 18 * δ₁ ≤ ρE ∧ 5 / 4 * δ₁ ≤ ρ ∧ ρ ≤ W.timeRadius ∧
        ρX ≤ W.timeRadius ∧ 2 * (δ₁ + 417 / 100 * ρX) < ρE ∧
        δ₁ + 417 / 100 * ρX < ρE / 600) →
      (∀ l, ∀ v ∈ D₁.chart l, storedMoser Y l true (storedMoser Y l false v) = v) →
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
                (fun t =>
                  ((W.frame p ε (W.geodesic p ε (hitBase (P.physicalChart l) w)
                      (canonDir (W.frame p ε) (P.physicalChart l) w) t))⁻¹.mulVec
                      (deriv (W.geodesic p ε (hitBase (P.physicalChart l) w)
                        (canonDir (W.frame p ε) (P.physicalChart l) w)) t)
                      (p1Other (P.physicalChart l).1, p1Hat (P.physicalChart l).2) /
                    (W.frame p ε (W.geodesic p ε (hitBase (P.physicalChart l) w)
                      (canonDir (W.frame p ε) (P.physicalChart l) w) t))⁻¹.mulVec
                      (deriv (W.geodesic p ε (hitBase (P.physicalChart l) w)
                        (canonDir (W.frame p ε) (P.physicalChart l) w)) t)
                      (p1Hat (P.physicalChart l).1, p1Hat (P.physicalChart l).2),
                   (W.frame p ε (W.geodesic p ε (hitBase (P.physicalChart l) w)
                      (canonDir (W.frame p ε) (P.physicalChart l) w) t))⁻¹.mulVec
                      (deriv (W.geodesic p ε (hitBase (P.physicalChart l) w)
                        (canonDir (W.frame p ε) (P.physicalChart l) w)) t)
                      (p1Hat (P.physicalChart l).1, p1Other (P.physicalChart l).2) /
                    (W.frame p ε (W.geodesic p ε (hitBase (P.physicalChart l) w)
                      (canonDir (W.frame p ε) (P.physicalChart l) w) t))⁻¹.mulVec
                      (deriv (W.geodesic p ε (hitBase (P.physicalChart l) w)
                        (canonDir (W.frame p ε) (P.physicalChart l) w)) t)
                      (p1Hat (P.physicalChart l).1, p1Hat (P.physicalChart l).2)))
                ef fr (Metric.ball 0 (4 * δ₁)) (fun u => (Yg u)⁻¹ * Zg u))) →
      let X : K5Chart → P9Pt → ℂ → MPt :=
        fun i z => an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) Y ρX i z
      let τ : K5Chart → K5Chart → P9Pt → ℂ :=
        fun i j z => an20ChartUnit Y i z *
          an20Clock1 (an20Rate Y
            (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z))
            (Classical.epsilon fun s : ℂ => s ∈ Metric.ball (0 : ℂ) ρ ∧
              an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) Y i z s
                (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0)
      AN17OpticsAnalyticFacts P D₁ Y X τ Fm cu S g →
      ∀ D : GenerationDomains, 0 < D.pointRadius → D.pointRadius ≤ D₁.pointRadius →
        AN17OpticsAnalyticFacts P D Y X τ Fm cu S g ∧
        IsLaunchFreshStoredOptics P D (an17Optics Y X τ Fm cu) S g

end ProjectiveTwistorEinsteinGerms.Cards
