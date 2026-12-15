module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_sky_sup_v5

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open TopologicalSpace H3SkySup

/-- On a fixed spin-sky cover the additive coboundary of bounded holomorphic
sections has range the kernel of the next differential, even when the cover
has open overlaps with no prescribed boundary regularity. Prescribing the value
in one chart at one sky point makes the primitive unique. -/
def T_4_2_bounded_trivial_coboundary_v4 : Prop :=
  ∀ (I : Type) (U : I → Opens SkySpinPoint) (d : ℕ),
  (∀ x, ∃ i, x ∈ U i) → ∀ (i₀ : I) (x₀ : SkySpinPoint), x₀ ∈ U i₀ →
  let W := fun e : I × I => U e.1 ⊓ U e.2
  ∀ g : H3SkySup W d,
  (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    ev W d (i,j) x g + ev W d (j,k) x g = ev W d (i,k) x g) →
  ∃! f : H3SkySup U d, ev U d i₀ x₀ f = 0 ∧
    ∀ i j x, x ∈ U i → x ∈ U j →
      ev U d j x f - ev U d i x f = ev W d (i,j) x g

end ProjectiveTwistorEinsteinGerms.Cards
