module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The four product charts of the flat contact model (manuscript 667–700): the transition
from a chart to itself is the identity with multiplier `1`; on an overlap the transition lands
in the reverse overlap and the reverse transition inverts it; on triple overlaps the
transitions compose and the contact multipliers satisfy the cocycle law of the line bundle `𝓛`;
the transitions preserve the zero sky `Q`; and every point of `Q` in any chart lies, in a
suitable chart, in the tube `k5Tube δ R` (`δ > 0`, `R > 1`). -/
def T_5_flat_charts_cocycle : Prop :=
  (∀ (c : K5Chart) (x : P9Pt),
    x ∈ k5Overlap c c ∧ k5Transition c c x = x ∧ k5Multiplier c c x = 1) ∧
  (∀ (c c' : K5Chart), ∀ x ∈ k5Overlap c c',
    k5Transition c c' x ∈ k5Overlap c' c ∧ k5Transition c' c (k5Transition c c' x) = x) ∧
  (∀ (c c' c'' : K5Chart) (x : P9Pt), x ∈ k5Overlap c c' →
    k5Transition c c' x ∈ k5Overlap c' c'' →
    x ∈ k5Overlap c c'' ∧ k5Transition c' c'' (k5Transition c c' x) = k5Transition c c'' x ∧
      k5Multiplier c' c'' (k5Transition c c' x) * k5Multiplier c c' x = k5Multiplier c c'' x) ∧
  (∀ (c c' : K5Chart), ∀ x ∈ k5Overlap c c', x ∈ k5Sky → k5Transition c c' x ∈ k5Sky) ∧
  (∀ (δ R : ℝ), 0 < δ → 1 < R → ∀ (c : K5Chart), ∀ x ∈ k5Sky,
    ∃ c' : K5Chart, x ∈ k5Overlap c c' ∧ k5Transition c c' x ∈ k5Tube δ R)

end ProjectiveTwistorEinsteinGerms.Cards
