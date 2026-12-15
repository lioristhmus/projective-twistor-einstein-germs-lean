module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- The short geodesic hit atlas on the regular domain, without
an Einstein assumption. The mark calibrates the radial frame. -/
def T_j_2_regular_hit_atlas_v6 : Prop :=
  ∀ (g : MetricField), ((∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) ∧ g 0 = metric) →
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
      ∧ IsHitFlowData g F γ ρ₀ R K T ∧
      ∀ r Tm : ℝ, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
        ∀ (ι : Type) (e : ι ≃ Bool × Bool),
          IsHitTransition F γ Tm r e (hitTransition F γ Tm r e) ∧
          ∀ φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ), IsHitTransition F γ Tm r e φ →
            IsHoloAtlas 5 (fun i => canonChart r (e i))
              (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ

end ProjectiveTwistorEinsteinGerms.Cards
