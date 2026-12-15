module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- A spatially constant flat coefficient makes the highest finite jet of a
composed normal metric independent of the highest displacement of its argument. -/
def T_9_7_flat_normal_metric_composition_jet_v1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ℕ) (F G : ℂ × (ι → ℂ) → ℂ)
    (u v : ℂ → ι → ℂ),
    AnalyticAt ℂ u 0 → AnalyticAt ℂ v 0 →
    AnalyticAt ℂ F (0, u 0) → AnalyticAt ℂ G (0, u 0) →
    (∀ᶠ x in 𝓝 (u 0), F (0, x) = F (0, u 0)) →
    (∀ᶠ x in 𝓝 (u 0),
      jetTrunc (N + 1) (fun ε => F (ε, x)) = jetTrunc (N + 1) (fun ε => G (ε, x))) →
    jetTruncVec N u = jetTruncVec N v →
    jetTrunc (N + 1) (fun ε => F (ε, u ε)) = jetTrunc (N + 1) (fun ε => G (ε, v ε))

end ProjectiveTwistorEinsteinGerms.Cards

end
