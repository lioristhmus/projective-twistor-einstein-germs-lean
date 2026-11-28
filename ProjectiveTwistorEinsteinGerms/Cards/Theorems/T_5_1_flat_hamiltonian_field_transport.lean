module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (Lemma 5.1). Flat incidence coordinate changes carry the full five-component
Hamilton vector of a contact-line section to its target expression. This
compares the point correction on a triple intersection, including the
components invisible to the scalar contact form alone. -/
def T_5_1_flat_hamiltonian_field_transport : Prop :=
  ∀ (i j : K5Chart) (x : P9Pt),
    (x ∈ k5Overlap i j) →
    ∀ (h : P9Pt → ℂ),
    (DifferentiableAt ℂ h (k5Transition i j x)) →
    (let T := k5Transition i j
    let H := fun y => (k5Multiplier i j y)⁻¹ * h (T y)
    fderiv ℂ T x (p81ContactVector H x) = p81ContactVector h (T x))

end ProjectiveTwistorEinsteinGerms.Cards
