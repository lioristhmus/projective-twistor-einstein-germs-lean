module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1

/-!
# Statement card: concrete optics `StoredRayAnalyticOn` bundle on the common base (Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1243–1276.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology

/-- All stored components of the concrete optics `an17Optics` are `StoredRayAnalyticOn N (3/2) D`
from chart, pair, and affine inputs on open sets `Ωc i` and `Ω i j`. -/
def T_6_2_an48_optics_bundle_base : Prop :=
  ∀ {k : ℕ} {N : Set (GenerationParam k)} {D : GenerationDomains}
    (e : K5Chart ≃ Bool × Bool) (Fr : GenerationParam k → ℂ → Point → Matrix Index Index ℂ)
    (γ : GenerationParam k → ℂ → Point → Point → ℂ → Point) {ρ ρX : ℝ},
    0 < ρ → 3 * ρ ≤ ρX →
  ∀ (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ),
    (∀ i inv s, StoredRayAnalyticOn N (3 / 2) D Yd (.moser i inv s)) →
    (∀ i inv, StoredRayAnalyticOn N (3 / 2) D Yd (.moserMultiplier i inv)) →
    (∀ i j s, StoredRayAnalyticOn N (3 / 2) D Yd (.contact i j s)) →
    (∀ i j inv, StoredRayAnalyticOn N (3 / 2) D Yd (.multiplier i j inv)) →
    (∀ i, StoredRayAnalyticOn N (3 / 2) D Yd (.graph i)) →
    (∀ i, StoredRayAnalyticOn N (3 / 2) D Yd (.graphBeforeEvaluation i)) →
    (∀ i s, StoredRayAnalyticOn N (3 / 2) D Yd (.graphDirectionInverse i s)) →
    (∀ inv s, StoredRayAnalyticOn N (3 / 2) D Yd (.evaluation inv s)) →
    (∀ inv, StoredRayAnalyticOn N (3 / 2) D Yd (.density inv)) →
    (∀ i j s, D.parent (.hit i j s) ⊆ D.parent (.contact i j s)) →
  ∀ (Ωc : K5Chart → Set (GenerationParam k × ℂ × P9Pt))
    (Ω : K5Chart → K5Chart → Set (GenerationParam k × ℂ × P9Pt)),
    (∀ i, IsOpen (Ωc i)) → (∀ i j, IsOpen (Ω i j)) → (∀ i j, Ω i j ⊆ Ωc i) →
    (∀ i b, N ×ˢ (closedBall (0 : ℂ) (3 / 2) ×ˢ D.parent (.cauchy i b)) ⊆ Ωc i) →
    (∀ i j, N ×ˢ (closedBall (0 : ℂ) (3 / 2) ×ˢ D.parent (.hitTime i j)) ⊆ Ω i j) →
    (∀ i j inv a b,
      N ×ˢ (closedBall (0 : ℂ) (3 / 2) ×ˢ D.parent (.optical i j inv a b)) ⊆ Ω i j) →
    (∀ i, AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        Yd v.1.1 v.1.2.1 (.density false) (storedEval (Yd v.1.1 v.1.2.1) false
          (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2)))
        (Ωc i ×ˢ ball (0 : ℂ) ρX)) →
    (∀ i, DifferentiableOn ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        an20Rate (Yd v.1.1 v.1.2.1)
          (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2) v.2)
        (Ωc i ×ˢ ball (0 : ℂ) ρX)) →
    (∀ i, ∀ q ∈ Ωc i, ∀ t ∈ ball (0 : ℂ) ρX,
      ‖an20Rate (Yd q.1 q.2.1)
          (an20PhysRay e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) i q.2.2) t - 1‖ ≤ 1 / 2) →
    (∀ i, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
        an20ChartUnit (Yd q.1 q.2.1) i q.2.2) (Ωc i)) →
    (∀ i, ∀ q ∈ Ωc i, an20ChartUnit (Yd q.1 q.2.1) i q.2.2 ≠ 0) →
    (∀ i j, AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2
          (p1Hat (e j).1, p1Hat (e j).2)) (Ω i j ×ˢ ball (0 : ℂ) ρ)) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
        canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
          (p1Hat (e j).1, p1Hat (e j).2)) (Ω i j)) →
    (∀ i j, ∀ q ∈ Ω i j, 1 / 50 <
        ‖canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
          (p1Hat (e j).1, p1Hat (e j).2)‖) →
    (∀ i j, ∀ q ∈ Ω i j, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => an20PhysRay e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) i q.2.2 s
          (p1Hat (e j).1, p1Hat (e j).2)) t -
        canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
          (p1Hat (e j).1, p1Hat (e j).2)‖ ≤ 1 / 100) →
    (∀ i j, ∀ q ∈ Ω i j, ‖an20PhysRay e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) i
        q.2.2 0 (p1Hat (e j).1, p1Hat (e j).2)‖ < ρ / 100) →
    (∀ i j, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      ((cu q.1 q.2.1 i j q.2.2 : ℂˣ) : ℂ)) (Ω i j)) →
    (∀ i j q, ∀ x : P9Pt × ℂ, x ∈ D.parent (.affine i j q) →
      (∀ r, x.1 ∈ D.parent (.contact i j r)) ∧ x.1 ∈ D.parent (.cauchy i 0) ∧
        x.1 ∈ D.parent (.optical i j false 0 1)) →
    (∀ i j q, ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ x : P9Pt × ℂ,
      x ∈ D.parent (.affine i j q) → (p, ε, storedPoint (Yd p ε) i j x.1) ∈ Ωc j) →
    ∀ s, StoredRayAnalyticOn N (3 / 2) D
      (fun p ε => an17Optics (Yd p ε) (fun i' z s => an20Ray e (Fr p ε) (γ p ε) (Yd p ε) ρX i' z s)
        (fun i' j' z => an49HypHitTime e (Fr p ε) (γ p ε) ρ (Yd p ε) i' j' z)
        (fun i' _ z => an49Fu e (Fr p ε) (γ p ε) ρX (Yd p ε) i' z) (cu p ε)) s

end ProjectiveTwistorEinsteinGerms.Cards
