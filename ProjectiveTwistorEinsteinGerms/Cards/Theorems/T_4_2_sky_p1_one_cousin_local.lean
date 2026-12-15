module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_p1_one_cousin
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Over a neighborhood of the full fiber `{x₀} × ℙ¹`, an arbitrary open-cover holomorphic
one-cocycle with the `𝒪(1)` transition has a holomorphic primitive on the same open patches.
The output holds on the entire standard affine charts above a common parameter ball. -/
def T_4_2_sky_p1_one_cousin_local : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (ι : Type) (W : Bool → ι → Set (E × ℂ)) (c : Bool → ι → ι → E × ℂ → ℂ) (x₀ : E),
    (∀ s i, IsOpen (W s i)) →
    (∀ i (t : E) (z : ℂ), z ≠ 0 → ((t, z) ∈ W false i ↔ (t, z⁻¹) ∈ W true i)) →
    (∀ s (z : ℂ), ∃ i, (x₀, z) ∈ W s i) →
    (∀ s i j, DifferentiableOn ℂ (c s i j) (W s i ∩ W s j)) →
    (∀ s i j k, ∀ p ∈ W s i ∩ W s j ∩ W s k, c s i j p + c s j k p = c s i k p) →
    (∀ i j (t : E) (z : ℂ), z ≠ 0 → (t, z) ∈ W false i → (t, z) ∈ W false j →
      c false i j (t,z) = z * c true i j (t,z⁻¹)) →
    ∃ (r : ℝ) (d : Bool → ι → E × ℂ → ℂ), 0 < r ∧
      P1DegreeOneCousinPrimitive (Metric.ball x₀ r) W c d

end ProjectiveTwistorEinsteinGerms.Cards
