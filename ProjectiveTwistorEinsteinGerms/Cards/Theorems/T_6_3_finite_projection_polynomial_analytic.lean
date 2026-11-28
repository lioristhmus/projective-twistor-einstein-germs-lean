module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_finite_projection_polynomial
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- Internal auxiliary card (§6.3): if every component of a finite family of jets
`D : X → κ → A_N` is jet-holomorphic on an open set `U` of a finite-dimensional space, then the
coefficient-polynomial representative `finiteProjectionPolynomial N D` is analytic at every
`(ε, x)` with `x ∈ U`. -/
def T_6_3_finite_projection_polynomial_analytic : Prop :=
  ∀ {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [Fintype κ]
    (N : ℕ) (D : X → κ → JetAlgebra N) {U : Set X}, IsOpen U →
    (∀ j, JetHolomorphicOn N (fun x => D x j) U) → ∀ (x : X), x ∈ U → ∀ (ε : ℂ),
    AnalyticAt ℂ (finiteProjectionPolynomial N D) (ε,x)

end ProjectiveTwistorEinsteinGerms.Cards
