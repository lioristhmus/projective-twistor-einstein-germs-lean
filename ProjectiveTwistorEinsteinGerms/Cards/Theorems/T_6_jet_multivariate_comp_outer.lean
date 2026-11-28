module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Joint analytic outer maps whose amplitude coefficients through order `N` agree near the
base point have the same composition jet along any analytic moving argument based there. -/
def T_6_jet_multivariate_comp_outer : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (F G : ℂ × E → ℂ) (Y : ℂ → E),
    AnalyticAt ℂ Y 0 → AnalyticAt ℂ F (0, Y 0) → AnalyticAt ℂ G (0, Y 0) →
    (∀ᶠ x in 𝓝 (Y 0), ∀ k ≤ N,
      ampTaylorCoeff (fun ε => F (ε, x)) k = ampTaylorCoeff (fun ε => G (ε, x)) k) →
    jetTrunc N (fun ε => F (ε, Y ε)) = jetTrunc N (fun ε => G (ε, Y ε))

end ProjectiveTwistorEinsteinGerms.Cards
