module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_p1_cousin
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Every holomorphic `𝒪(-1)` one-cocycle on an arbitrary open cover of `P × ℙ¹` has a
holomorphic primitive on the same open cover, jointly in the parameter and the projective point.
The cover and the sections are expressed in the north and south affine frames. -/
def T_4_2_sky_p1_cousin_global : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (ι : Type) (P : Set E) (W : Bool → ι → Set (E × ℂ)) (c : Bool → ι → ι → E × ℂ → ℂ),
    IsOpen P → (∀ s i, IsOpen (W s i)) →
    (∀ i (t : E) (z : ℂ), z ≠ 0 → ((t, z) ∈ W false i ↔ (t, z⁻¹) ∈ W true i)) →
    (∀ s t, t ∈ P → ∀ (z : ℂ), ∃ i, (t,z) ∈ W s i) →
    (∀ s i j, DifferentiableOn ℂ (c s i j) (W s i ∩ W s j)) →
    (∀ s i j k, ∀ p ∈ W s i ∩ W s j ∩ W s k, c s i j p + c s j k p = c s i k p) →
    (∀ i j (t : E) (z : ℂ), z ≠ 0 → (t, z) ∈ W false i → (t, z) ∈ W false j →
      c false i j (t,z) = z⁻¹ * c true i j (t,z⁻¹)) →
    ∃ d : Bool → ι → E × ℂ → ℂ, P1MinusOneCousinPrimitive P W c d

end ProjectiveTwistorEinsteinGerms.Cards
