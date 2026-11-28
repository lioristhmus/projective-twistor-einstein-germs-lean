module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The standard tractor connection preserves the tractor form (manuscript 538–548): in
coordinate components, with `H_y(u, u') = σρ' + ρσ' + g_y(μ, μ')` and `D_v u = v(u) + trConn`,
`∂_v (H(u, u')) = H(trConn_v u, u') + H(u, trConn_v u')` for constant `u, u'`
(entrywise `∂_v H = A(v)ᵀ H + H A(v)`), at every point where `g` is differentiable,
nondegenerate, and symmetric nearby. -/
def T_4_tractor_form_parallel : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (x : Point),
    (g x).det ≠ 0 → (∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) →
    (∀ a b, DifferentiableAt ℂ (fun y => g y a b) x) →
    ∀ (v : Point) (u u' : Fin 6 → ℂ),
      fderiv ℂ (fun y => u 0 * u' 5 + u 5 * u' 0 + metricPair (g y) (trMu u) (trMu u')) x v =
        (trConn Λ g x v u 0 * u' 5 + trConn Λ g x v u 5 * u' 0 +
          metricPair (g x) (trMu (trConn Λ g x v u)) (trMu u')) +
        (u 0 * trConn Λ g x v u' 5 + u 5 * trConn Λ g x v u' 0 +
          metricPair (g x) (trMu u) (trMu (trConn Λ g x v u')))

end ProjectiveTwistorEinsteinGerms.Cards
