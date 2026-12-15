module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- A family of incidence coordinates that is the identity through order N
on a spatial germ pulls back its contact form to the identity through order N.
The derivative here is in the spatial variable, with amplitude held fixed. -/
def T_9_7_finite_incidence_contact_jet_v1 : Prop :=
  ∀ (N : ℕ) (J : ℂ × P9Pt → P9Pt) (w : P9Pt),
    AnalyticAt ℂ J (0, w) →
    (∀ᶠ z in 𝓝 w, ∀ s : Fin 5, jetTrunc N (fun ε => J (ε, z) s) =
      algebraMap ℂ (JetAlgebra N) (z s)) →
    ∀ v : P9Pt,
      jetTrunc N (fun ε => k5Alpha (J (ε, w))
        (fderiv ℂ (fun z => J (ε, z)) w v)) =
      algebraMap ℂ (JetAlgebra N) (k5Alpha w v)

end ProjectiveTwistorEinsteinGerms.Cards

end
