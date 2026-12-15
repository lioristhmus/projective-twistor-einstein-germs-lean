module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Hits in the chart of the initial direction (manuscript 581, 596; definition
`IsCanonicalRayOf`, conjunct (12)). Assume: `F` is a radial frame of `g` on the ball of radius
`R > 0` whose entries and inverse entries are within `1/100` of the identity there; `γ` is
jointly analytic on `‖x‖ < R`, `‖k‖ < K`, `‖t‖ < T` (`3R ≤ T`, `5 ≤ K`), with `γ x k 0 = x`,
velocity within `1/100` of `k`, and `g(γ', γ')` conserved; `τ p x k` is a holomorphic zero of
`t ↦ γ x k t p` with `‖τ‖ ≤ 2‖x p‖/‖k p‖` wherever `‖k p‖ > 1/50` and
`2‖x p‖ < ‖k p‖ T`. Then there are hit chart points `hw c x z`, velocity factors `hs c x z`
and times `hτ c x z`, jointly holomorphic in `(x, z)` on `‖x‖ < R/5`, `|z₁|, |z₂| < 5/4`, such
that for every `0 < r ≤ R` and `3r ≤ Tm ≤ T`, if `‖x‖ < r/5`, the geodesic from `x` with
initial velocity `F(x)(λ_a(z₁) ⊗ π_b(z₂))` hits the chart point `hw c x z ∈ canonChart r c`
at time `hτ c x z` with velocity factor `hs c x z ≠ 0` (`canonHitAt`). -/
def T_4_2_chart_hit : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (R K T : ℝ) (τ : Index → Point → Point → ℂ),
    0 < R → 3 * R ≤ T → 5 ≤ K →
    IsRadialFrameOn g R F →
    AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T) →
    (∀ y : Point, ‖y‖ < R → ∀ a b : Index,
      ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
      ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100) →
    (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      γ x k 0 = x ∧ ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
      metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (g x) k k) →
    (∀ p : Index,
      DifferentiableOn ℂ (fun q : Point × Point => τ p q.1 q.2)
        {q | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧ 1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * T} ∧
      ∀ x k : Point, ‖x‖ < R → ‖k‖ < K → 1 / 50 < ‖k p‖ → 2 * ‖x p‖ < ‖k p‖ * T →
        ‖τ p x k‖ ≤ 2 * ‖x p‖ / ‖k p‖ ∧ γ x k (τ p x k) p = 0) →
    ∃ (hw : Bool × Bool → Point → ℂ × ℂ → (Fin 5 → ℂ))
      (hs hτ : Bool × Bool → Point → ℂ × ℂ → ℂ),
      (∀ c : Bool × Bool, DifferentiableOn ℂ
        (fun q : Point × (ℂ × ℂ) => (hw c q.1 q.2, hs c q.1 q.2, hτ c q.1 q.2))
        {q | ‖q.1‖ < R / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4}) ∧
      ∀ r Tm : ℝ, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
        ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ),
          ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          hw c x z ∈ canonChart r c ∧ hs c x z ≠ 0 ∧
          canonHitAt F γ Tm x ((F x).mulVec (nullDir c z)) c (hw c x z) (hs c x z)
            (hτ c x z)

end ProjectiveTwistorEinsteinGerms.Cards
