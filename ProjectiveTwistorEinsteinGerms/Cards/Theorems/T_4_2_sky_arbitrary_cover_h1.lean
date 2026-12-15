module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Every holomorphic one-cocycle on an arbitrary open cover of `ℙ¹ × ℙ¹` with the
`𝒪(a,b)` transition is a holomorphic coboundary on that cover if `a = -1` or `b = -1`.
The open sets and functions are given in each affine chart. The north-to-south coordinate
changes invert one coordinate, with multiplier `t ^ a` in the first factor and `z ^ b`
in the second factor. -/
def T_4_2_sky_arbitrary_cover_h1 : Prop :=
  ∀ (ι : Type) (a b : ℤ) (W : Bool → Bool → ι → Set (ℂ × ℂ))
    (c : Bool → Bool → ι → ι → ℂ × ℂ → ℂ),
    (a = -1 ∨ b = -1) →
    (∀ u s i, IsOpen (W u s i)) →
    (∀ u s (t z : ℂ), ∃ i, (t,z) ∈ W u s i) →
    (∀ u i (t z : ℂ), z ≠ 0 → ((t,z) ∈ W u false i ↔ (t,z⁻¹) ∈ W u true i)) →
    (∀ s i (t z : ℂ), t ≠ 0 → ((t,z) ∈ W false s i ↔ (t⁻¹,z) ∈ W true s i)) →
    (∀ u s i j, DifferentiableOn ℂ (c u s i j) (W u s i ∩ W u s j)) →
    (∀ u s i j k, ∀ p ∈ W u s i ∩ W u s j ∩ W u s k,
      c u s i j p + c u s j k p = c u s i k p) →
    (∀ u i j (t z : ℂ), z ≠ 0 → (t,z) ∈ W u false i → (t,z) ∈ W u false j →
      c u false i j (t,z) = z ^ b * c u true i j (t,z⁻¹)) →
    (∀ s i j (t z : ℂ), t ≠ 0 → (t,z) ∈ W false s i → (t,z) ∈ W false s j →
      c false s i j (t,z) = t ^ a * c true s i j (t⁻¹,z)) →
    ∃ d : Bool → Bool → ι → ℂ × ℂ → ℂ,
      (∀ u s i, DifferentiableOn ℂ (d u s i) (W u s i)) ∧
      (∀ u s i j, ∀ p ∈ W u s i ∩ W u s j, c u s i j p = d u s j p - d u s i p) ∧
      (∀ u i (t z : ℂ), z ≠ 0 → (t,z) ∈ W u false i →
        d u false i (t,z) = z ^ b * d u true i (t,z⁻¹)) ∧
      (∀ s i (t z : ℂ), t ≠ 0 → (t,z) ∈ W false s i →
        d false s i (t,z) = t ^ a * d true s i (t⁻¹,z))

end ProjectiveTwistorEinsteinGerms.Cards
