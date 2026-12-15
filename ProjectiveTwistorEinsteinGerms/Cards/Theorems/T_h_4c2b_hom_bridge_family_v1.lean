module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Once the actual overlap ratios form the Hom local system for each
parameter, their eight readings at the common bridge give a joint analytic
trivialization. A single analytic evaluation of that Hom at the retained
mark fixes the remaining base unit. -/
def T_h_4c2b_hom_bridge_family_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Set E)
    (c : E → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (markIndex : F1ConeCoverIdx) (imageAtMark targetMark : E → ℂ),
    let I₀ : F1ConeCoverIdx := ((false, false), false)
    let xStar : F1QuadricPt := (Complex.I, Complex.I, Complex.I, Complex.I)
    (∀ s ∈ S, f1IsConeLocalSystem (c s)) →
    (∀ I, AnalyticOnNhd ℂ (fun s => c s I I₀ xStar) S) →
    AnalyticOnNhd ℂ imageAtMark S → AnalyticOnNhd ℂ targetMark S →
    (∀ s ∈ S, imageAtMark s ≠ 0) → (∀ s ∈ S, targetMark s ≠ 0) →
    let b := fun I s => (c s I I₀ xStar)⁻¹
    let a := fun s => targetMark s / (b markIndex s * imageAtMark s)
    let scale := fun I s => a s * b I s
    (∀ I, AnalyticOnNhd ℂ (b I) S) ∧
    AnalyticOnNhd ℂ a S ∧
    (∀ I, AnalyticOnNhd ℂ (scale I) S) ∧
    (∀ s ∈ S, ∀ I, b I s ≠ 0 ∧ scale I s ≠ 0) ∧
    (∀ s ∈ S, ∀ I J, ∀ z ∈ f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J,
      b I s * c s I J z = b J s ∧ scale I s * c s I J z = scale J s) ∧
    (∀ s ∈ S, scale markIndex s * imageAtMark s = targetMark s)

end ProjectiveTwistorEinsteinGerms.Cards

end
