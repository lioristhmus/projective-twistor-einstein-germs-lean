module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Simultaneously replacing the outer map and the moving argument by jointly analytic
representatives with the same amplitude jets preserves the amplitude jet of composition. -/
def T_6_jet_multivariate_comp_congruent : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ℕ) (F G : ℂ × (ι → ℂ) → ℂ) (Y Z : ℂ → ι → ℂ),
    AnalyticAt ℂ Y 0 → AnalyticAt ℂ Z 0 → AnalyticAt ℂ F (0, Y 0) → AnalyticAt ℂ G (0, Y 0) →
    (∀ᶠ x in 𝓝 (Y 0), jetTrunc N (fun ε => F (ε, x)) = jetTrunc N (fun ε => G (ε, x))) →
    jetTruncVec N Y = jetTruncVec N Z →
    jetTrunc N (fun ε => F (ε, Y ε)) = jetTrunc N (fun ε => G (ε, Z ε))

end ProjectiveTwistorEinsteinGerms.Cards
