module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The Jacobi bracket of two contact-line sections is independent of the trivialization on
the four flat incidence charts (manuscript 694–712, 752–760). At every point of the actual
overlap, the contact multiplier `m` is nonzero. For local functions `h,k` differentiable at the
image point under the actual reference transition `φ`, the source bracket of `m⁻¹(h ∘ φ)` and
`m⁻¹(k ∘ φ)` is `m⁻¹({h,k} ∘ φ)`. Holomorphic local sections satisfy the differentiability
hypotheses at every point of their target domain. -/
def T_5_contact_bracket_chart_naturality : Prop :=
  ∀ (c c' : K5Chart) (h k : P9Pt → ℂ), ∀ x ∈ k5Overlap c c',
    DifferentiableAt ℂ h (k5Transition c c' x) →
    DifferentiableAt ℂ k (k5Transition c c' x) →
    k5Multiplier c c' x ≠ 0 ∧
      p9Bracket
        (fun y => (k5Multiplier c c' y)⁻¹ * h (k5Transition c c' y))
        (fun y => (k5Multiplier c c' y)⁻¹ * k (k5Transition c c' y)) x =
      (k5Multiplier c c' x)⁻¹ * p9Bracket h k (k5Transition c c' x)

end ProjectiveTwistorEinsteinGerms.Cards
