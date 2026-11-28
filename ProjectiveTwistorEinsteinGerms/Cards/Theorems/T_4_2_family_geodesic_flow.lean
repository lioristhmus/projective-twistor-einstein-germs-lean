module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves

/-- For a jointly holomorphic metric family bounded together with its inverse,
one spatial launch ball and one complex time disk give the actual geodesic
flow and a prescribed uniform error in velocity. The radii are chosen from
the common metric domain, entry bounds, launch speed and error tolerance. -/
def T_4_2_family_geodesic_flow : Prop :=
  ∀ ρ₀ B K δ : ℝ, 0 < ρ₀ → 0 < K → 0 < δ →
    ∃ R T : ℝ, 0 < R ∧ R < ρ₀ ∧ 0 < T ∧
      ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
        (U : Set Q) (g : Q × Point → Matrix Index Index ℂ),
        IsOpen U →
        (∀ a b, AnalyticOnNhd ℂ (fun p => g p a b) (U ×ˢ Metric.ball (0 : Point) ρ₀)) →
        (∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ₀,
          (∀ a b, g p a b = g p b a) ∧ (g p).det ≠ 0 ∧
          ∀ a b, ‖g p a b‖ ≤ B ∧ ‖(g p)⁻¹ a b‖ ≤ B) →
        ∃ γ : Q × (Point × Point × ℂ) → Point,
          AnalyticOnNhd ℂ γ (U ×ˢ flowDom R K T) ∧
          ∀ q ∈ U,
            IsGeodesicFlowOn (fun x => g (q, x)) R K T (fun x k t => γ (q, x, k, t)) ∧
            ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
              ‖γ (q, x, k, t)‖ < ρ₀ ∧
              ‖deriv (fun s => γ (q, x, k, s)) t - k‖ ≤ δ

end ProjectiveTwistorEinsteinGerms.Cards
