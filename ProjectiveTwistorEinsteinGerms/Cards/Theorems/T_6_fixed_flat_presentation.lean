module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_fixed_flat_presentation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves

/-- The concrete flat charts supply the geometric part of IsGenerationPresentation.
In either overlap orientation the transformed model point is the actual marked
flat hit when both chart points lie in the retained parents. The signed Hilbert
multiplier is the model multiplier. -/
def T_6_fixed_flat_presentation : Prop :=
  (∀ liftCorrection repair, IsGenerationPresentation (fixedFlatGenerationPresentation liftCorrection repair)) ∧
  (∀ z : P9Pt, generationFlatFromPhysical (generationFlatToPhysical z) = z ∧
    generationFlatToPhysical (generationFlatFromPhysical z) = z) ∧
  ∀ (i j : K5Chart) (z : P9Pt), z ∈ k5Overlap i j →
    let w := generationFlatToPhysical z
    let z' := k5Transition i j z
    let w' := generationFlatToPhysical z'
    let e := fixedFlatPhysicalChart
    let γ := fun x k : Point => fun t : ℂ => x + t • k
    let F := fun _ : Point => (1 : Matrix Index Index ℂ)
    let s := fixedFlatHitSpeed i j z
    let τ := fixedFlatHitTime i j z
    s ≠ 0 ∧ fixedFlatPosition j z' = fixedFlatPosition i z + τ • fixedFlatDirection i z ∧
    fixedFlatDirection i z = s • fixedFlatDirection j z' ∧
    (generationHilbertFrameSign j / generationHilbertFrameSign i) * s⁻¹ = k5Multiplier i j z ∧
    ∀ r Tm : ℝ, r ≤ Tm → w ∈ canonChart r (e i) →
      (w ∈ hitOverlap F γ Tm r (e i) (e j) ↔ w' ∈ canonChart r (e j)) ∧
      (w' ∈ canonChart r (e j) →
        canonHitAt F γ Tm (fixedFlatPosition i z) (fixedFlatDirection i z) (e j) w' s τ ∧
        hitTransition F γ Tm r e i j w = w' ∧
        hitContactScale F γ Tm e (hitTransition F γ Tm r e) i j w = s⁻¹)

end ProjectiveTwistorEinsteinGerms.Cards
