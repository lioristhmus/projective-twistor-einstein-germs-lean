module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_contact_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The four product charts with the contact form `α = dw⁰ + ϱ dw¹ + s dζ` in every chart and
the multipliers `k5Multiplier` form a holomorphic contact structure in the sense of
`IsHoloContact` (charts all of `ℂ⁵`, overlaps `k5Overlap`, transitions `k5Transition`):
`𝓛` is a holomorphic line bundle with these transitions, `α` is holomorphic and nowhere zero,
`dα` is nondegenerate on `ker α`, and `φ^* α_{c'} = m · α_c` (manuscript 667–700). -/
def T_5_flat_charts_holo_contact : Prop :=
  IsHoloContact (fun _ : K5Chart => (Set.univ : Set P9Pt)) k5Overlap k5Transition
    (fun _ => k5AlphaCLM) k5Multiplier

end ProjectiveTwistorEinsteinGerms.Cards
