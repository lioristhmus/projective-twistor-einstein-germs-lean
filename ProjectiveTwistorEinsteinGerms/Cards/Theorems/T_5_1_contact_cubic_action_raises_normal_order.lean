module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cubic_gauge
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (Lemma 5.1). Acting by a cubic Hamiltonian raises the normal order of a spatial
function by two. This holds also at degree zero. -/
def T_5_1_contact_cubic_action_raises_normal_order : Prop :=
  ∀ {U : Set P9Pt},
    (IsOpen U) →
    ∀ (m : ℕ) (h f : P9Pt → ℂ),
    (h ∈ k5CubicGauge U) →
    (f ∈ k5Ideal U m) →
    ((fun z => p9ContactField h f z) ∈ k5Ideal U (m+2))

end ProjectiveTwistorEinsteinGerms.Cards
