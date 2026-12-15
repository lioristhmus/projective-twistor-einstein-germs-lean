module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology BigOperators

/-- Internal auxiliary card (§6.3). Adding a pure highest-order increment to a moving direction changes the
actual finite projection by the vertical derivative at its residue. -/
def T_6_3_highest_direction_variation : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (F : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ) (v : ι → ℂ),
    (AnalyticAt ℂ Y 0) →
    (AnalyticAt ℂ F (0,Y 0)) →
    (jetTrunc (N + 1) (fun ε => F (ε,Y ε + ε ^ (N + 1) • v)) =
    jetTrunc (N + 1) (fun ε => F (ε,Y ε)) +
      fderiv ℂ F (0,Y 0) (0,v) • highestGenerator N)

end ProjectiveTwistorEinsteinGerms.Cards
