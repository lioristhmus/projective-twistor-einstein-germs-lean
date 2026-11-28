module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Card 10 (Block E-1): Family-uniform short-flow classes, core times, and open hit class

Lifts `T_4_2_short_chart_class`, `T_4_2_short_flow_classes`, `T_4_2_short_core_times`, and
`T_4_2_short_open_hit_class` to the explicit uniform parent radius
`δ = min (min (T / 32) R) ((1 / 72) / (4 * ρ₀ / (T / 32) ^ 2 + 1))` and inner ball radius
`δ / 5` depending only on `(ρ₀, R, T)`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Topology Filter

def T_6_1_family_short_flow_classes_v1 : Prop :=
  ∀ (ρ₀ R K T : ℝ), 0 < R → 3 * R ≤ T → R < ρ₀ →
    let d := T / 32
    let C := 4 * ρ₀ / d ^ 2
    let δ := min (min d R) ((1 / 72) / (C + 1))
    0 < δ ∧ δ ≤ R ∧ δ ≤ T / 32 ∧ 0 < δ / 5 ∧ δ / 5 ≤ T / 32 ∧
    ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point),
      IsHitFlowData g F γ ρ₀ R K T →
      (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart δ c →
        let p := (p1Hat c.1, p1Hat c.2)
        let f := γ (hitBase c w) (canonDir F c w)
        ∃ θ : ℂ → ℂ, DifferentiableOn ℂ θ (ball 0 δ) ∧
          (∀ u ∈ ball 0 δ, ‖θ u‖ < T / 2 ∧ f (θ u) p = u) ∧
          ∀ r : ℝ, 0 < r → r ≤ δ / 5 →
            ∀ P ∈ shortGraphPlaque g r δ f θ, ∀ Q : ShortDirection g r,
              shortFlowRelated g γ r R K T P Q ↔ Q ∈ shortGraphPlaque g r δ f θ) ∧
      (∀ r : ℝ, 0 < r → r ≤ δ / 5 → ∀ P : ShortDirection g r,
        ∃ (x k : Point) (c : Bool × Bool) (z : ℂ × ℂ) (a : ℂˣ)
          (w : Fin 5 → ℂ) (s τ : ℂ) (θ : ℂ → ℂ),
          shortRep P x k ∧ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧
          k = (a : ℂ) • (F x).mulVec (nullDir c z) ∧ skyHits F γ T δ x c z w s τ ∧
          DifferentiableOn ℂ θ (ball 0 δ) ∧
          let f := γ (hitBase c w) (canonDir F c w)
          (∀ u ∈ ball 0 δ, ‖θ u‖ < T / 2 ∧ f (θ u) (p1Hat c.1, p1Hat c.2) = u) ∧
          ∀ Q : ShortDirection g r, shortFlowRelated g γ r R K T P Q ↔
            Q ∈ shortGraphPlaque g r δ f θ) ∧
      (∀ r : ℝ, 0 < r → r ≤ δ / 5 → ∀ (q : ShortNullCone g r) (Q : ShortDirection g r),
        shortFlowRelated g γ r R K T (Quotient.mk _ q) Q →
        ∃ (c : Bool × Bool) (z s : ℂ × ℂ), ‖z‖ ≤ 1 ∧ ‖s‖ ≤ T / 2 ∧
          let w := (skyBranch F γ T δ q.val.1 c z).1
          let f := γ (hitBase c w) (canonDir F c w)
          shortRep (Quotient.mk _ q) (f s.1) (deriv f s.1) ∧
          shortRep Q (f s.2) (deriv f s.2)) ∧
      (∀ r : ℝ, 0 < r → r ≤ δ / 5 → ∀ q : ShortNullCone g r,
        ∃ (c : Bool × Bool) (W : ShortNullCone g r → Fin 5 → ℂ), ContinuousAt W q ∧
        ∀ᶠ v in 𝓝 q, W v ∈ canonChart δ c ∧
          let f := γ (hitBase c (W v)) (canonDir F c (W v))
          ∃ θ : ℂ → ℂ,
            (∀ u ∈ ball 0 δ, ‖θ u‖ < T / 2 ∧ f (θ u) (p1Hat c.1, p1Hat c.2) = u) ∧
            ∀ P : ShortDirection g r, shortFlowRelated g γ r R K T (Quotient.mk _ v) P ↔
              P ∈ shortGraphPlaque g r δ f θ)

end ProjectiveTwistorEinsteinGerms.Cards
