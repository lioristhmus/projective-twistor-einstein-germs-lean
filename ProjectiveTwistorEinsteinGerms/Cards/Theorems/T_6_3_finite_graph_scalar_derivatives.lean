module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (§6.3): for `F, G : ℂ × E → ℂ` analytic at `(0, Y 0)` (finite-dimensional
`E`, analytic moving point `Y`), if the `A_N` truncations of `F (·, p)` and `G (·, p)` agree for
`p` near `Y 0`, then the truncations agree at `Y ε`, and so do the truncations of every spatial
directional derivative at `Y ε`. -/
def T_6_3_finite_graph_scalar_derivatives : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : ℕ) (F G : ℂ × E → ℂ) (Y : ℂ → E), AnalyticAt ℂ Y 0 →
    AnalyticAt ℂ F (0,Y 0) → AnalyticAt ℂ G (0,Y 0) →
    (∀ᶠ p in 𝓝 (Y 0), jetTrunc N (fun ε => F (ε,p)) = jetTrunc N (fun ε => G (ε,p))) →
    jetTrunc N (fun ε => F (ε,Y ε)) = jetTrunc N (fun ε => G (ε,Y ε)) ∧
      ∀ v : E, jetTrunc N (fun ε => fderiv ℂ (fun p => F (ε,p)) (Y ε) v) =
        jetTrunc N (fun ε => fderiv ℂ (fun p => G (ε,p)) (Y ε) v)

end ProjectiveTwistorEinsteinGerms.Cards
