module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Differentiate an amplitude-independent jet identity given on a spatial
neighborhood. A spatial derivative retains the full order. An amplitude
derivative uses one order. -/
def T_9_7_jet_germ_differentiation_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (F : ℂ × E → ℂ) (G : E → ℂ) (x : E),
    AnalyticAt ℂ F (0, x) → AnalyticAt ℂ G x →
    (∀ᶠ y in 𝓝 x, jetTrunc (N + 1) (fun ε => F (ε, y)) =
      algebraMap ℂ (JetAlgebra (N + 1)) (G y)) →
    jetTrunc N (fun ε => fderiv ℂ F (ε, x) (1, 0)) = 0 ∧
    ∀ v : E,
      jetTrunc (N + 1) (fun ε => fderiv ℂ F (ε, x) (0, v)) =
        algebraMap ℂ (JetAlgebra (N + 1)) (fderiv ℂ G x v)

end ProjectiveTwistorEinsteinGerms.Cards

end
