module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- The finite contact pullback law composes with the multiplier of the
second map evaluated at the same moving image of the first map. -/
def T_9_7_finite_contact_composition_v1 : Prop :=
  ∀ (N : ℕ) (A B : ℂ → P9Pt → P9Pt) (c d : ℂ → P9Pt → ℂ) (z : P9Pt),
    let w := A 0 z
    AnalyticAt ℂ (fun p : ℂ × P9Pt => A p.1 p.2) (0, z) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => B p.1 p.2) (0, w) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => c p.1 p.2) (0, z) →
    AnalyticAt ℂ (fun p : ℂ × P9Pt => d p.1 p.2) (0, w) →
    (∀ v : P9Pt, jetTrunc N (fun ε => k5Alpha (A ε z) (fderiv ℂ (A ε) z v)) =
      jetTrunc N (fun ε => c ε z) * algebraMap ℂ (JetAlgebra N) (k5Alpha z v)) →
    (∀ᶠ y in 𝓝 w, ∀ v : P9Pt, jetTrunc N (fun ε => k5Alpha (B ε y) (fderiv ℂ (B ε) y v)) =
      jetTrunc N (fun ε => d ε y) * algebraMap ℂ (JetAlgebra N) (k5Alpha y v)) →
    ∀ v : P9Pt,
      jetTrunc N (fun ε => k5Alpha (B ε (A ε z)) (fderiv ℂ (B ε ∘ A ε) z v)) =
        jetTrunc N (fun ε => d ε (A ε z) * c ε z) * algebraMap ℂ (JetAlgebra N) (k5Alpha z v)

end ProjectiveTwistorEinsteinGerms.Cards

end
