module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- The coefficient-polynomial representative of a finite spatial family of jets:
at `(ε, x)` it evaluates the polynomial lift of each component `D x j ∈ A_N` at `ε`. -/
def finiteProjectionPolynomial {X κ : Type} (N : ℕ) (D : X → κ → JetAlgebra N)
    (z : ℂ × X) : κ → ℂ :=
  fun j => jetLift N (D z.2 j) z.1

end ProjectiveTwistorEinsteinGerms.Cards
