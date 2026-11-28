module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Set Filter Complex Amplitude
open scoped Topology

/-- Division of a vanishing amplitude jet (`jet_vanishing_factor`). -/
def T_6_2_jet_vanishing_factor : Prop :=
  ∀ {E : Type}
    [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (N : ℕ)
    (F : ℂ × E → ℂ)
    (_ : AnalyticAt ℂ F (0, 0))
    (_ : ∀ᶠ x in 𝓝 (0 : E), jetTrunc N (fun ε => F (ε, x)) = 0),
    (∃ Q : ℂ × E → ℂ, AnalyticAt ℂ Q (0, 0) ∧
      ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : E)), F q = q.1 ^ (N + 1) * Q q)

end ProjectiveTwistorEinsteinGerms.Cards
