module

public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Filter
open scoped Topology BigOperators

/-- The time-one endpoint map supplies the geodesic equation on the complex
time disk wherever the complex-scaled launch velocity lies in its domain. -/
def T_4_2_complex_geodesic_endpoint : Prop :=
  ∀ (χ : Point → Point) (Γ : Point → Index → Index → Index → ℂ) (r : ℝ),
    AnalyticOnNhd ℂ χ (Metric.ball (0 : Point) r) →
    (∀ a b m, AnalyticAt ℂ (fun y => Γ y a b m) (χ 0)) →
    (∀ v ∈ Metric.ball (0 : Point) r, ∃ X V : ℝ → Point,
      (∀ᶠ s in 𝓝 (1 : ℝ), χ (((s : ℝ) : ℂ) • v) = X s) ∧
      ∀ᶠ s in 𝓝 (1 : ℝ), HasDerivAt X (V s) s ∧
        HasDerivAt V (fun m => -(∑ a : Index, ∑ b : Index,
          Γ (X s) a b m * V s a * V s b)) s) →
    ∀ (k : Point) (t : ℂ), t • k ∈ Metric.ball (0 : Point) r →
      let γ : ℂ → Point := fun z => χ (z • k)
      HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
        Γ (γ t) a b m * deriv γ t a * deriv γ t b)) t

end ProjectiveTwistorEinsteinGerms.Cards
