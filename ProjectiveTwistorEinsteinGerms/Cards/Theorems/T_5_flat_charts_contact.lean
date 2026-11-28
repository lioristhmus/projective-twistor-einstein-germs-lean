module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The transitions of the flat contact model are contact maps with the multiplier of `𝓛`
(manuscript 694–700): on the overlap of charts `c`, `c'` the transition `φ` is complex
differentiable and `α(φ x)(Dφ_x v) = k5Multiplier c c' x · α(x)(v)`, i.e.
`φ^* α_{c'} = m · α_c` with `m = ζ^{-[i ≠ i']} ϱ^{-[j ≠ j']}`. Also, in the graph coordinates
`u = w⁰ + ϱ w¹`, `p = (w¹, −s)`, `q = (ϱ, ζ)` (manuscript 768–771), `α = du − p dq`: for every
`v`, `α(x)(v) = du(v) − p_0 dq_0(v) − p_1 dq_1(v)` with `du(v) = v_0 + ϱ v_1 + w¹ v_2`. -/
def T_5_flat_charts_contact : Prop :=
  (∀ (c c' : K5Chart), ∀ x ∈ k5Overlap c c',
    DifferentiableAt ℂ (k5Transition c c') x ∧
      ∀ v : P9Pt, k5Alpha (k5Transition c c' x) (fderiv ℂ (k5Transition c c') x v) =
        k5Multiplier c c' x * k5Alpha x v) ∧
  (∀ x v : P9Pt, k5Alpha x v =
    (v 0 + x 2 * v 1 + x 1 * v 2) - k5GraphP x 0 * v 2 - k5GraphP x 1 * v 4)

end ProjectiveTwistorEinsteinGerms.Cards
