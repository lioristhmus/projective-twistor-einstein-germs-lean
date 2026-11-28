module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cubic_gauge
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (Lemma 5.1). In the five coordinates of the source atlas, a cubic Hamiltonian moves
normal coordinates in cubic order and angles in quadratic order. -/
def T_5_1_contact_hamiltonian_normal_orders : Prop :=
  ∀ {U : Set P9Pt},
    (IsOpen U) →
    ∀ (h : P9Pt → ℂ),
    (h ∈ k5CubicGauge U) →
    ∀ (d : Fin 5),
    ((fun x => p81ContactVector h x d) ∈ k5Ideal U (if d ∈ k5NormalIdx then 3 else 2))

end ProjectiveTwistorEinsteinGerms.Cards
