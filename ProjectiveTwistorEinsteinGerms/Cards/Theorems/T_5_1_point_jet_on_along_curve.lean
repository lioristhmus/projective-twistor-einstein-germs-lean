module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_1_contact_point_jet

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (Lemma 5.1). A single edge's actual pullback along a moving curve follows from its
fixed-point contact law and joint analyticity at the given overlap point. -/
def T_5_1_point_jet_on_along_curve : Prop :=
  ∀ (N : ℕ) (F : ℂ × P9Pt → P9Pt) {U : Set P9Pt},
    (IsOpen U) →
    (ContactPointJetOn N F U) →
    ∀ (Z : ℂ → P9Pt),
    (AnalyticAt ℂ Z 0) →
    (Z 0 ∈ U) →
    (AnalyticAt ℂ F (0,Z 0)) →
    (let c := contactJetPullback N F Z (fun _ => Pi.single 0 1)
    IsUnit c ∧ ∀ (V : ℂ → P9Pt), AnalyticAt ℂ V 0 →
      contactJetPullback N F Z V = c * jetTrunc N (fun e => k5Alpha (Z e) (V e)))

end ProjectiveTwistorEinsteinGerms.Cards
