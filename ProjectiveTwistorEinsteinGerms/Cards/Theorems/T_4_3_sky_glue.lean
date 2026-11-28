module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Gluing a chart-independent quantity along a map of `ℙ¹ × ℙ¹` into an atlas (used for
`H⁰(ℙ¹ × ℙ¹, 𝒪(k, l))` arguments on a sky): let `q a b z i` be values in a complex normed space
`V`, attached to the points `σ a b z` of the four standard product charts and to bundle charts
`i` containing them. If every point has a chart `j` containing the images of a whole
neighborhood of `z`, in which `z' ↦ q a b z' j` is complex differentiable at `z`, and the value
does not depend on the chart containing the point, then there are four entire functions
`s a b : ℂ × ℂ → V` with `s a b z = q a b z i` for every chart `i` containing `σ a b z`.
The transition behaviour between the four product charts is not addressed. -/
def T_4_3_sky_glue : Prop :=
  ∀ (ι : Type) (n : ℕ) (O : ι → ι → Set (Fin n → ℂ))
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℂ V] (q : Bool → Bool → ℂ × ℂ → ι → V),
    (∀ (a b : Bool) (z : ℂ × ℂ), ∃ j : ι, (∀ᶠ z' in nhds z, AtlasInChart O (σ a b z') j) ∧
      DifferentiableAt ℂ (fun z' => q a b z' j) z) →
    (∀ (a b : Bool) (z : ℂ × ℂ) (i j : ι), AtlasInChart O (σ a b z) i →
      AtlasInChart O (σ a b z) j → q a b z i = q a b z j) →
    ∃ s : Bool → Bool → ℂ × ℂ → V, (∀ a b, Differentiable ℂ (s a b)) ∧
      ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (σ a b z) i → s a b z = q a b z i

end ProjectiveTwistorEinsteinGerms.Cards
