module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- Parallel fields are transported by `P` (manuscript 600). Let `g` be analytic, symmetric and
nondegenerate on the ball of radius `ρ₀`, `γ` a geodesic flow and `P` a tractor transport on
`‖x‖ < R`, `‖k‖ < K`, `‖t‖ < T`, with the geodesic segments in the ball of radius `ρ₀`. For
`‖x‖ < R`, `‖k‖ < K`: `P x k tᵀ H_{γ(t)} P x k t = H_x` on the disc `‖t‖ < T`
(`H_y = trFormMatAt (g y)`), and for every open convex `D ∋ 0` inside the time disc and every
field `u` with `u' = -trConn(γ, γ', u)` on `D`: `P x k t u(0) = u(t)` on `D`. -/
def T_4_2_tractor_transport_parallel : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T : ℝ),
    (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) →
    IsGeodesicFlowOn g R K T γ → IsTractorTransportOn Λ g R K T γ P →
    (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀) →
    ∀ (x k : Point), ‖x‖ < R → ‖k‖ < K →
      (∀ t : ℂ, ‖t‖ < T →
        (P x k t).transpose * trFormMatAt (g (γ x k t)) * P x k t = trFormMatAt (g x)) ∧
      ∀ (D : Set ℂ) (u : ℂ → (Fin 6 → ℂ)), IsOpen D → Convex ℝ D → (0 : ℂ) ∈ D →
        (∀ t ∈ D, ‖t‖ < T) →
        (∀ t ∈ D, HasDerivAt u (-trConn Λ g (γ x k t) (deriv (γ x k) t) (u t)) t) →
        ∀ t ∈ D, (P x k t).mulVec (u 0) = u t

end ProjectiveTwistorEinsteinGerms.Cards
