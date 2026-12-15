module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- On the incidence graph, the contact form evaluated on a varying point
and direction equals the derivative in the point slot alone. In particular
the identity applies when the point is the position at a moving re-hit. -/
def T_9_7_varying_incidence_contact_covector_v1 : Prop :=
  ∀ (f : MPt → K5Dir → ℂ) (X : P9Pt → MPt) (Q : P9Pt → K5Dir)
    (Z : P9Pt → P9Pt) (w : P9Pt),
    AnalyticAt ℂ (fun p : MPt × K5Dir => f p.1 p.2) (X w, Q w) →
    DifferentiableAt ℂ X w → DifferentiableAt ℂ Q w → DifferentiableAt ℂ Z w →
    (∀ᶠ u in 𝓝 w, Z u = k5Jet1 (f (X u)) (Q u)) →
    ∀ v : P9Pt, k5Alpha (Z w) (fderiv ℂ Z w v) =
      fderiv ℂ (fun x => f x (Q w)) (X w) (fderiv ℂ X w v)

end ProjectiveTwistorEinsteinGerms.Cards

end
