module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_1_contact_point_jet

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (Lemma 5.1). Equality of the five actual point jets on a neighborhood gives
equality of the pulled-back contact forms checked at that point. -/
def T_5_1_jet_pullback_eq_of_point_germ : Prop :=
  ∀ (N : ℕ) (F G : ℂ × P9Pt → P9Pt) (x v : P9Pt),
    (AnalyticAt ℂ F (0,x)) →
    (AnalyticAt ℂ G (0,x)) →
    ((fun z => jetTruncVec N (fun ε => F (ε,z))) =ᶠ[𝓝 x]
      (fun z => jetTruncVec N (fun ε => G (ε,z)))) →
    (contactJetPullback N F (fun _ => x) (fun _ => v) =
    contactJetPullback N G (fun _ => x) (fun _ => v))

end ProjectiveTwistorEinsteinGerms.Cards
