module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_2_regular_lt_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Use the parallelism of the specified section on arbitrarily short
null segments. Its upper-right block vanishes in selected scale.
The resulting infinitesimal equation tests the actual Schouten block.
Conversely the admitted constant pair is transported on the full window. -/
def T_j_2_regular_selected_ray_test_v6 : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ r K Tm : ℝ)
    (P : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
    IsHitFlowData g F γ ρ r K Tm → IsRadialFrameOn g ρ F →
    (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
        (fun t => j2RegularLTConnV6 g F (γ x k t) (deriv (γ x k) t)) (fun t => P x k t)) →
    ∀ ω : Point → ℂ,
    let L := normalProlongationLambda (normalRescaledMetric g ω) ω
    let Φ := j2SelectedCovV6 g ω
    ((∀ᶠ y in 𝓝 (0 : Point), Φ y = i3InfinityCov (L y / 6)) →
      (∀ᶠ x in 𝓝 (0 : Point), ∀ k : Point, ‖k‖ < K → metricPair (g x) k k = 0 →
        ∀ᶠ t in 𝓝 (0 : ℂ), Φ (γ x k t) = j3PullbackTwoForm (P x k t) (Φ x)) →
      ∀ᶠ x in 𝓝 (0 : Point), normalSchoutenSharp g x = (L x / 6) • (1 : Matrix Index Index ℂ)) ∧
    (∀ (Λ : ℂ), ∀ (x k : Point), ‖x‖ < r → ‖k‖ < K →
      (∀ t : ℂ, ‖t‖ < Tm →
        Φ (γ x k t) = i3InfinityCov (Λ / 6) ∧
        ∀ v : Point, j2RegularLTConnV6 g F (γ x k t) v =
          j6EinsteinLTConn Λ g F (γ x k t) v) →
      ∀ t : ℂ, ‖t‖ < Tm →
        Φ (γ x k t) = j3PullbackTwoForm (P x k t) (Φ x) ∧
        j3PullbackTwoForm (P x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
        j3PushforwardContraTwoForm (P x k t) (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6))

end ProjectiveTwistorEinsteinGerms.Cards

end
