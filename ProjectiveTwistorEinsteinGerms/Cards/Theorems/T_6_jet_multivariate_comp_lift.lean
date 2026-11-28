module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The actual composition jet is obtained by evaluating the polynomial representatives
of the input jet and the outer jet, then truncating at the same order `N`. -/
def T_6_jet_multivariate_comp_lift : Prop :=
  ∀ (ι : Type) [Fintype ι] (N : ℕ) (F : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ),
    AnalyticAt ℂ Y 0 → AnalyticAt ℂ F (0, Y 0) →
    jetTrunc N (fun ε => F (ε, Y ε)) = jetTrunc N (fun ε =>
      let y := fun i => jetLift N (jetTruncVec N Y i) ε
      jetLift N (jetTrunc N (fun δ => F (δ, y))) ε)

end ProjectiveTwistorEinsteinGerms.Cards
