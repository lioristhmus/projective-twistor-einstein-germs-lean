module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_1_contact_section_push

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (Lemma 5.1). A repair equation on the open retained source overlaps gives the same
equation as a germ in the target frame. The backward flat transitions send
every sufficiently close target point to the three required source domains. -/
def T_5_1_repair_coboundary_target_germ : Prop :=
  ∀ (S : K5Chart → K5Chart → Set P9Pt),
    (∀ i j, IsOpen (S i j)) →
    (∀ i j, S i j ⊆ k5Overlap i j) →
    ∀ (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (b : K5Chart → K5Chart → P9Pt → ℂ),
    (∀ i j k x, x ∈ S i j → x ∈ S i k → k5Transition i j x ∈ S j k →
      let w := k5Transition i k x
      let y := k5Transition i j x
      b j k w + k5Multiplier j k y * b i j y - b i k w = h i j k w) →
    ∀ (i j k : K5Chart) (x : P9Pt),
    (x ∈ S i j) →
    (x ∈ S i k) →
    (k5Transition i j x ∈ S j k) →
    (k5Transition i k x ∈ S k i) →
    ((fun w => b j k w + contactSectionPush j k (b i j) w - b i k w) =ᶠ[𝓝 (k5Transition i k x)]
    h i j k)

end ProjectiveTwistorEinsteinGerms.Cards
