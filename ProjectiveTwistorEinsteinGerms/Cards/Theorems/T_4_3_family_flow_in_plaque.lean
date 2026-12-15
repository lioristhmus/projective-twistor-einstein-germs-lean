module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- On one common family of short affine time discs the actual geodesic
of the given metric lies in the given pregeodesic plaque. Its source
time is read directly from the chosen transverse marked component. -/
def T_4_3_family_flow_in_plaque : Prop :=
  ∀ (g : MetricField) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
    (∀ x : Point, ‖x‖ < ρ → (∀ i j, AnalyticAt ℂ (fun w => g w i j) x) ∧ (g x).det ≠ 0) →
    IsGeodesicFlowOn g R K T γ → 0 < T →
    ∀ (X : (Fin 5 → ℂ) → ℂ → Point) (k : (Fin 5 → ℂ) → Point) (p : Index) (y₀ : Fin 5 → ℂ),
      ContinuousAt (fun y => X y 0) y₀ → ContinuousAt k y₀ →
      (∀ᶠ u in 𝓝 (y₀,(0 : ℂ)), AnalyticAt ℂ (X u.1) u.2 ∧ X u.1 u.2 p = u.2 ∧
        ∃ b : ℂ, deriv (deriv (X u.1)) u.2 +
          christoffelAction g (X u.1 u.2) (deriv (X u.1) u.2) (deriv (X u.1) u.2) =
            b • deriv (X u.1) u.2) →
      (∀ᶠ y in 𝓝 y₀, ‖X y 0‖ < ρ ∧ ‖X y 0‖ < R ∧ ‖k y‖ < K ∧ deriv (X y) 0 ≠ 0 ∧
        ∃ a : ℂ, a ≠ 0 ∧ k y = a • deriv (X y) 0) →
      ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Metric.ball y₀ d, ∀ t ∈ Metric.ball (0 : ℂ) d,
        let f := γ (X y 0) (k y)
        f t = X y (f t p) ∧ deriv f t = (deriv f t p) • deriv (X y) (f t p)

end ProjectiveTwistorEinsteinGerms.Cards

