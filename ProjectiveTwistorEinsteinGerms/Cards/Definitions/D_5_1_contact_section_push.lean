module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Transport of the section represented in chart `i` to chart `j`, using
the reverse flat point map and the forward contact-line multiplier. -/
def contactSectionPush (i j : K5Chart) (b : P9Pt → ℂ) (z : P9Pt) : ℂ :=
  k5Multiplier i j (k5Transition j i z) * b (k5Transition j i z)

end ProjectiveTwistorEinsteinGerms.Cards
