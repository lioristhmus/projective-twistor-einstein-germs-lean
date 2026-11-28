module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (Lemma 5.1). -/
def T_5_1_flat_transition_analytic_at : Prop :=
  ∀ (i j : K5Chart) {U : Set P9Pt},
    (IsOpen U) →
    (U ⊆ k5Overlap i j) →
    ∀ (x : P9Pt),
    (x ∈ U) →
    (AnalyticAt ℂ (k5Transition i j) x)

end ProjectiveTwistorEinsteinGerms.Cards
