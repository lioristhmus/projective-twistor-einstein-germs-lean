module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_flat_contour

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Geometry of the flat incidence on the unit circle: (1) for `0 < δ`, `1 < ρ`, `‖x‖ < δ/2`
and `|ζ| = 1`, the point `(x^{A0'} + x^{A1'} ζ, ζ)` lies in the overlap of the standard
neighborhood `(δ, ρ)`; (2) the map `(x, ζ) ↦ (x^{A0'} + x^{A1'} ζ, ζ)` is complex
differentiable; (3) the set of `(x, ζ)` that it sends into the overlap is open. -/
def T_3_1_residue_flat_incidence_overlap : Prop :=
  (∀ δ ρ : ℝ, 0 < δ → 1 < ρ → ∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2),
    ∀ z : ℂ, ‖z‖ = 1 → (residueFlatIncidence x z, z) ∈ cechOverlapDomain δ ρ) ∧
  Differentiable ℂ (fun q : ResidueFlatPoint × ℂ => (residueFlatIncidence q.1 q.2, q.2)) ∧
  (∀ δ ρ : ℝ, IsOpen
    {q : ResidueFlatPoint × ℂ | (residueFlatIncidence q.1 q.2, q.2) ∈ cechOverlapDomain δ ρ})

end ProjectiveTwistorEinsteinGerms.Cards
