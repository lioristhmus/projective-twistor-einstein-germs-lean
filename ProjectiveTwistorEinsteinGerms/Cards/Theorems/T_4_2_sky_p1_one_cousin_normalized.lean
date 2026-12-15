module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_p1_one_cousin

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For an arbitrary open cover of `ℂ × ℙ¹`, let `c` be a holomorphic `𝒪(1)` one-cocycle in
the projective factor. Prescribe holomorphic primitives `v` of its restrictions to the two
sections at the origins of the north and south affine coordinates. There is a holomorphic
primitive on the entire cover which agrees with both prescribed primitives on those sections. -/
def T_4_2_sky_p1_one_cousin_normalized : Prop :=
  ∀ (ι : Type) (W : Bool → ι → Set (ℂ × ℂ)) (c : Bool → ι → ι → ℂ × ℂ → ℂ)
    (v : Bool → ι → ℂ → ℂ),
    (∀ s i, IsOpen (W s i)) →
    (∀ i (t z : ℂ), z ≠ 0 → ((t,z) ∈ W false i ↔ (t,z⁻¹) ∈ W true i)) →
    (∀ s (t z : ℂ), ∃ i, (t,z) ∈ W s i) →
    (∀ s i j, DifferentiableOn ℂ (c s i j) (W s i ∩ W s j)) →
    (∀ s i j k, ∀ p ∈ W s i ∩ W s j ∩ W s k, c s i j p + c s j k p = c s i k p) →
    (∀ i j (t z : ℂ), z ≠ 0 → (t,z) ∈ W false i → (t,z) ∈ W false j →
      c false i j (t,z) = z * c true i j (t,z⁻¹)) →
    (∀ s i, DifferentiableOn ℂ (v s i) {t | (t,0) ∈ W s i}) →
    (∀ s i j (t : ℂ), (t,0) ∈ W s i → (t,0) ∈ W s j → c s i j (t,0) = v s j t - v s i t) →
    ∃ d : Bool → ι → ℂ × ℂ → ℂ, P1DegreeOneCousinPrimitive Set.univ W c d ∧
      ∀ s i (t : ℂ), (t,0) ∈ W s i → d s i (t,0) = v s i t

end ProjectiveTwistorEinsteinGerms.Cards
