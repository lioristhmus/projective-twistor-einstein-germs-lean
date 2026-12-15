module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A section of `𝒪(-1)` on `ℙ¹`, given by compatible holomorphic functions on any open
refinement of the two standard affine charts, vanishes on every patch of the refinement.
The compatibility in a fixed affine frame is equality, and across the frames it is the
transition `g_N(z) = z⁻¹ g_S(z⁻¹)`. -/
def T_4_2_sky_p1_refined_section_zero : Prop :=
  ∀ (ι : Type) (U : Bool → ι → Set ℂ) (g : Bool → ι → ℂ → ℂ),
    (∀ s i, IsOpen (U s i)) →
    (∀ s z, ∃ i, z ∈ U s i) →
    (∀ i (z : ℂ), z ≠ 0 → (z ∈ U false i ↔ z⁻¹ ∈ U true i)) →
    (∀ s i, DifferentiableOn ℂ (g s i) (U s i)) →
    (∀ s i j, ∀ z ∈ U s i ∩ U s j, g s i z = g s j z) →
    (∀ i (z : ℂ), z ≠ 0 → z ∈ U false i → g false i z = z⁻¹ * g true i z⁻¹) →
    ∀ s i, ∀ z ∈ U s i, g s i z = 0

end ProjectiveTwistorEinsteinGerms.Cards
