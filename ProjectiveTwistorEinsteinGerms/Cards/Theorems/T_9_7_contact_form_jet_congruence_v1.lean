module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Equality of finite contact-map jets on a spatial germ determines both
the pullback of the contact form and its multiplier through the same order. -/
def T_9_7_contact_form_jet_congruence_v1 : Prop :=
  ∀ (N : ℕ) (F G : ℂ → P9Pt → P9Pt) (z : P9Pt),
    AnalyticAt ℂ (fun p : ℂ × P9Pt => F p.1 p.2) (0, z) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => G p.1 p.2) (0, z) →
    (∀ᶠ w in 𝓝 z, jetTruncVec N (fun ε => F ε w) = jetTruncVec N (fun ε => G ε w)) →
    (∀ v : P9Pt,
      jetTrunc N (fun ε => k5Alpha (F ε z) (fderiv ℂ (F ε) z v)) =
        jetTrunc N (fun ε => k5Alpha (G ε z) (fderiv ℂ (G ε) z v))) ∧
    ∀ c d : ℂ → ℂ,
      (∀ v : P9Pt, jetTrunc N (fun ε => k5Alpha (F ε z) (fderiv ℂ (F ε) z v)) =
        jetTrunc N c * algebraMap ℂ (JetAlgebra N) (k5Alpha z v)) →
      (∀ v : P9Pt, jetTrunc N (fun ε => k5Alpha (G ε z) (fderiv ℂ (G ε) z v)) =
        jetTrunc N d * algebraMap ℂ (JetAlgebra N) (k5Alpha z v)) →
      jetTrunc N c = jetTrunc N d

end ProjectiveTwistorEinsteinGerms.Cards

end
