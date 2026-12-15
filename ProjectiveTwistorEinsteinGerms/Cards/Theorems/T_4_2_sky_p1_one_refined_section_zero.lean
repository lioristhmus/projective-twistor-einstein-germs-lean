module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A degree-one holomorphic section on an arbitrary open refinement of the two standard affine
charts of `ℙ¹` is determined by its two values at the chart origins. If both values vanish, the
local functions vanish on every patch of the refinement. -/
def T_4_2_sky_p1_one_refined_section_zero : Prop :=
  ∀ (ι : Type) (U : Bool → ι → Set ℂ) (g : Bool → ι → ℂ → ℂ),
    (∀ s i, IsOpen (U s i)) →
    (∀ s z, ∃ i, z ∈ U s i) →
    (∀ i (z : ℂ), z ≠ 0 → (z ∈ U false i ↔ z⁻¹ ∈ U true i)) →
    (∀ s i, DifferentiableOn ℂ (g s i) (U s i)) →
    (∀ s i j, ∀ z ∈ U s i ∩ U s j, g s i z = g s j z) →
    (∀ i (z : ℂ), z ≠ 0 → z ∈ U false i → g false i z = z * g true i z⁻¹) →
    (∀ s i, (0 : ℂ) ∈ U s i → g s i 0 = 0) →
    ∀ s i, ∀ z ∈ U s i, g s i z = 0

end ProjectiveTwistorEinsteinGerms.Cards
