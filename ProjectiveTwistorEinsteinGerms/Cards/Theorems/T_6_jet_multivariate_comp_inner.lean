module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- With a jointly analytic outer map, the amplitude jet of composition at a moving
argument in a finite complex coordinate space depends only on the argument's amplitude jet. -/
def T_6_jet_multivariate_comp_inner : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ℕ)
    (F : ℂ × (ι → ℂ) → ℂ) (Y Z : ℂ → ι → ℂ),
    AnalyticAt ℂ Y 0 → AnalyticAt ℂ Z 0 → AnalyticAt ℂ F (0, Y 0) →
    jetTruncVec N Y = jetTruncVec N Z →
    jetTrunc N (fun ε => F (ε, Y ε)) = jetTrunc N (fun ε => F (ε, Z ε))

end ProjectiveTwistorEinsteinGerms.Cards
