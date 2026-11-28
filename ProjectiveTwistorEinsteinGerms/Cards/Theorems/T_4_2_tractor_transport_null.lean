module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- Transport of `I`, `θ(k)` and `X` along a null geodesic (manuscript 601: `D_k² X = 0`, the
selected `I` is parallel). Under the hypotheses of `T_4_2_tractor_transport_parallel`, if moreover
`g_x(k, k) = 0`, then on the time disc `‖t‖ < T`:
`P x k t I = I`, `P x k t θ(k) = θ(γ'(t))` and `P x k t X = X - t θ(γ'(t))`. -/
def T_4_2_tractor_transport_null : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T : ℝ),
    (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) →
    IsGeodesicFlowOn g R K T γ → IsTractorTransportOn Λ g R K T γ P →
    (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀) →
    ∀ (x k : Point), ‖x‖ < R → ‖k‖ < K → metricPair (g x) k k = 0 →
      ∀ t : ℂ, ‖t‖ < T →
        (P x k t).mulVec (trI Λ) = trI Λ ∧
        (P x k t).mulVec (trTheta k) = trTheta (deriv (γ x k) t) ∧
        (P x k t).mulVec trX = trX - t • trTheta (deriv (γ x k) t)

end ProjectiveTwistorEinsteinGerms.Cards
