module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Descend the equality of the two pulled-back covectors through the
actual source transversal and canonical hit chart, retaining the nonzero
scale of the velocity. -/
def T_4_3_hilbert_contact_descent : Prop :=
  ∀ (c : Bool × Bool) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ)) (S : (Fin 5 → ℂ) → MPt × (ℂ × ℂ))
    (f : (Fin 5 → ℂ) → (Fin 5 → ℂ)) (y : Fin 5 → ℂ)
    (A B : (Fin 5 → ℂ) →L[ℂ] ℂ) (v : Point) (s μ : ℂ),
    DifferentiableAt ℂ q (S y) → DifferentiableAt ℂ S y → DifferentiableAt ℂ f y →
    (∀ᶠ w in 𝓝 y, q (S w) = w ∧ hitBase c (f w) = (S w).1) →
    s ≠ 0 → μ ≠ 0 → v = s • canonDir F c (f y) →
    (∀ u : MPt × (ℂ × ℂ), metricPair (g (S y).1) v u.1 = μ * A (fderiv ℂ q (S y) u)) →
    (∀ δ, B δ = metricPair (g (hitBase c (f y))) (canonDir F c (f y)) (hitBase c δ)) →
    ∀ δ, B (fderiv ℂ f y δ) = (μ / s) * A δ

end ProjectiveTwistorEinsteinGerms.Cards
