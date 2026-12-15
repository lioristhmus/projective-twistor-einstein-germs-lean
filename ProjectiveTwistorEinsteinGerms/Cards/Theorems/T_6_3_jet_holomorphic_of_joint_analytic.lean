module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- Internal auxiliary card (§6.3): if `F : ℂ × X → ℂ` (with `X` finite-dimensional) is
analytic at `(0, p)` for every `p ∈ U`, then the spatial family of amplitude truncations
`p ↦ jetTrunc N (ε ↦ F (ε, p))` is jet-holomorphic on `U`. -/
def T_6_3_jet_holomorphic_of_joint_analytic : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (N : ℕ) (F : ℂ × X → ℂ) {U : Set X},
    (∀ p ∈ U, AnalyticAt ℂ F (0,p)) →
    JetHolomorphicOn N (fun p => jetTrunc N (fun ε => F (ε,p))) U

end ProjectiveTwistorEinsteinGerms.Cards
