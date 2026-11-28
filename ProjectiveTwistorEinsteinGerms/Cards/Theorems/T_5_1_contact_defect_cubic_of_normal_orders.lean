module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cubic_gauge

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (Lemma 5.1). The contact contraction of a highest displacement with the stated
normal orders is cubic on the actual target domain. -/
def T_5_1_contact_defect_cubic_of_normal_orders : Prop :=
  ∀ {U : Set P9Pt},
    (IsOpen U) →
    ∀ (V : P9Pt → P9Pt),
    ((fun x => V x 0) ∈ k5Ideal U 3) →
    ((fun x => V x 1) ∈ k5Ideal U 3) →
    ((fun x => V x 4) ∈ k5Ideal U 2) →
    ((fun x => -k5Alpha x (V x)) ∈ k5CubicGauge U)

end ProjectiveTwistorEinsteinGerms.Cards
