module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Geodesic flow and hit data of a marked Einstein germ (Proposition 4.2, manuscript 581,
587–590, 596), in the form used by `IsCanonicalRayOf`. For every marked Einstein germ `g` there
are a frame `F`, a flow `γ` and constants `ρ₀, R, K, T` (`0 < R`, `3R ≤ T`, `R < ρ₀`, `0 < K`)
such that:
* `g` is analytic, symmetric and nondegenerate on the ball of radius `ρ₀` (conjunct (2));
* for every `0 < r ≤ R` and `Tm ≤ T`: `IsRadialFrameOn g r F`, `IsGeodesicFlowOn g r K Tm γ`,
  `‖F(y)(λ ⊗ π)‖ < K` for `‖y‖ < r`, `|z₁|, |z₂| < 2`, and `‖γ x k t‖ < ρ₀` (conjuncts
  (3) without the tractor transport, (4), (5));
* `γ` is jointly analytic on `‖x‖ < R`, `‖k‖ < K`, `‖t‖ < T`; the entries of `F` and `F⁻¹` are
  within `1/100` of the identity on the ball of radius `R`; the velocity stays within `1/100`
  of `k` and `g(γ', γ')` is conserved;
* hit times: for every coordinate `p`, `t ↦ (γ x k t)^p` is injective on `‖t‖ < T` when
  `‖k^p‖ > 1/50`, and there is `τ p x k`, holomorphic in `(x, k)`, with `(γ x k τ)^p = 0` and
  `‖τ‖ ≤ 2‖x^p‖/‖k^p‖` when moreover `2‖x^p‖ < ‖k^p‖ T`;
* hits in the chart of the initial direction: holomorphic `hw, hs, hτ` with
  `canonHitAt F γ Tm x (F(x)(λ_a(z₁) ⊗ π_b(z₂))) c (hw c x z) (hs c x z) (hτ c x z)`,
  `hw c x z ∈ canonChart r c`, `hs c x z ≠ 0`, for `‖x‖ < r/5`, `|z₁|, |z₂| < 5/4`,
  `0 < r ≤ R`, `3r ≤ Tm ≤ T`. -/
def T_4_2_geodesic_hit_data : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ₀ R K T : ℝ),
      0 < R ∧ 3 * R ≤ T ∧ R < ρ₀ ∧ 0 < K ∧
      (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
        (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) ∧
      (∀ r Tm : ℝ, 0 < r → r ≤ R → Tm ≤ T →
        IsRadialFrameOn g r F ∧ IsGeodesicFlowOn g r K Tm γ ∧
        (∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
          ‖(F y).mulVec (nullDir d z)‖ < K) ∧
        (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ₀)) ∧
      AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T) ∧
      (∀ y : Point, ‖y‖ < R → ∀ a b : Index,
        ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
        ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
        ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
        metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (g x) k k) ∧
      (∃ τ : Index → Point → Point → ℂ, ∀ p : Index,
        DifferentiableOn ℂ (fun q : Point × Point => τ p q.1 q.2)
          {q | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧ 1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * T} ∧
        ∀ x k : Point, ‖x‖ < R → ‖k‖ < K → 1 / 50 < ‖k p‖ →
          (∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T → γ x k t p = γ x k t' p → t = t') ∧
          (2 * ‖x p‖ < ‖k p‖ * T →
            ‖τ p x k‖ ≤ 2 * ‖x p‖ / ‖k p‖ ∧ γ x k (τ p x k) p = 0)) ∧
      (∃ (hw : Bool × Bool → Point → ℂ × ℂ → (Fin 5 → ℂ))
        (hs hτ : Bool × Bool → Point → ℂ × ℂ → ℂ),
        (∀ c : Bool × Bool, DifferentiableOn ℂ
          (fun q : Point × (ℂ × ℂ) => (hw c q.1 q.2, hs c q.1 q.2, hτ c q.1 q.2))
          {q | ‖q.1‖ < R / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4}) ∧
        ∀ r Tm : ℝ, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
          ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ),
            ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
            hw c x z ∈ canonChart r c ∧ hs c x z ≠ 0 ∧
            canonHitAt F γ Tm x ((F x).mulVec (nullDir c z)) c (hw c x z) (hs c x z)
              (hτ c x z))

end ProjectiveTwistorEinsteinGerms.Cards
