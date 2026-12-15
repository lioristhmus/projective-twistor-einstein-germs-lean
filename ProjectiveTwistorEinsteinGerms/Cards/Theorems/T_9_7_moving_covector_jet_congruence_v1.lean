module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Equal finite covector fields on a common germ have equal finite
evaluations at the same moving point and moving tangent. -/
def T_9_7_moving_covector_jet_congruence_v1 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (N : ℕ)
    (F G : ℂ × (ι → ℂ) → (κ → ℂ) →L[ℂ] ℂ) (X : ℂ → ι → ℂ) (V : ℂ → κ → ℂ),
    AnalyticAt ℂ X 0 → AnalyticAt ℂ V 0 →
    (∀ v, AnalyticAt ℂ (fun p => F p v) (0, X 0)) →
    (∀ v, AnalyticAt ℂ (fun p => G p v) (0, X 0)) →
    (∀ᶠ w in 𝓝 (X 0), ∀ v, jetTrunc N (fun ε => F (ε, w) v) =
      jetTrunc N (fun ε => G (ε, w) v)) →
    jetTrunc N (fun ε => F (ε, X ε) (V ε)) =
      jetTrunc N (fun ε => G (ε, X ε) (V ε))

end ProjectiveTwistorEinsteinGerms.Cards

end
