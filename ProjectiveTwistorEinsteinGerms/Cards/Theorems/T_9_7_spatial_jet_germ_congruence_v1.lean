module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- On the same spatial germ, differentiation of jointly analytic
representatives preserves equality of their amplitude jets. -/
def T_9_7_spatial_jet_germ_congruence_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (F G : ℂ × E → ℂ) (x : E),
    AnalyticAt ℂ F (0, x) → AnalyticAt ℂ G (0, x) →
    (∀ᶠ y in 𝓝 x, jetTrunc N (fun ε => F (ε, y)) = jetTrunc N (fun ε => G (ε, y))) →
    ∀ v : E, jetTrunc N (fun ε => fderiv ℂ F (ε, x) (0, v)) =
      jetTrunc N (fun ε => fderiv ℂ G (ε, x) (0, v))

end ProjectiveTwistorEinsteinGerms.Cards

end
