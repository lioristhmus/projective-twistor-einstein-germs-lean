module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Composition of jointly analytic maps between finite complex coordinate spaces
preserves the componentwise amplitude jets of the outer map and its moving argument. -/
def T_6_jet_multivariate_comp_vec : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (N : ℕ)
    (F G : ℂ × (ι → ℂ) → κ → ℂ) (Y Z : ℂ → ι → ℂ),
    AnalyticAt ℂ Y 0 → AnalyticAt ℂ Z 0 → AnalyticAt ℂ F (0, Y 0) → AnalyticAt ℂ G (0, Y 0) →
    (∀ᶠ x in 𝓝 (Y 0), jetTruncVec N (fun ε => F (ε, x)) = jetTruncVec N (fun ε => G (ε, x))) →
    jetTruncVec N Y = jetTruncVec N Z →
    jetTruncVec N (fun ε => F (ε, Y ε)) = jetTruncVec N (fun ε => G (ε, Z ε))

end ProjectiveTwistorEinsteinGerms.Cards
