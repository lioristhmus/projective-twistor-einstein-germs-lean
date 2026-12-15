module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A primitive in degree `-1` over a parameter domain `P`. The sets `W s i` are read in
the respective north and south projective charts. The functions `d s i` are holomorphic,
their differences give `c`, and they obey the line-bundle transition. -/
structure P1MinusOneCousinPrimitive {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Set E) (W : Bool → ι → Set (E × ℂ)) (c : Bool → ι → ι → E × ℂ → ℂ)
    (d : Bool → ι → E × ℂ → ℂ) : Prop where
  holo : ∀ s i, DifferentiableOn ℂ (d s i) (W s i ∩ (P ×ˢ Set.univ))
  delta : ∀ s i j, ∀ p ∈ W s i ∩ W s j ∩ (P ×ˢ Set.univ), c s i j p = d s j p - d s i p
  transition : ∀ i t (z : ℂ), t ∈ P → z ≠ 0 → (t,z) ∈ W false i →
    d false i (t,z) = z⁻¹ * d true i (t,z⁻¹)

end ProjectiveTwistorEinsteinGerms.Cards
