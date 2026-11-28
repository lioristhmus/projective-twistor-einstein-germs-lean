module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- A regular holomorphic pregeodesic admits a normalized holomorphic affine clock.
The scalar of proportionality need only exist pointwise near the center. Both inverse
identities hold on neighborhoods and the clock differential stays nonzero. -/
def T_4_3_pregeodesic_clock : Prop :=
  ∀ (g : MetricField) (c : ℂ → Point) (s : ℂ),
    (∀ a b, AnalyticAt ℂ (fun x => g x a b) (c s)) → (g (c s)).det ≠ 0 →
    AnalyticAt ℂ c s → deriv c s ≠ 0 →
    (∀ᶠ r in 𝓝 s, ∃ a : ℂ, deriv (deriv c) r +
      christoffelAction g (c r) (deriv c r) (deriv c r) = a • deriv c r) →
    ∃ k τ σ : ℂ → ℂ, AnalyticAt ℂ k s ∧ AnalyticAt ℂ τ s ∧ AnalyticAt ℂ σ 0 ∧
      τ s = 0 ∧ deriv τ s = 1 ∧ σ 0 = s ∧
      (∀ᶠ r in 𝓝 s, σ (τ r) = r ∧ deriv τ r ≠ 0 ∧
        HasDerivAt (deriv τ) (k r * deriv τ r) r ∧
        deriv (deriv c) r + christoffelAction g (c r) (deriv c r) (deriv c r) =
          k r • deriv c r) ∧ (∀ᶠ t in 𝓝 (0 : ℂ), τ (σ t) = t)

end ProjectiveTwistorEinsteinGerms.Cards
