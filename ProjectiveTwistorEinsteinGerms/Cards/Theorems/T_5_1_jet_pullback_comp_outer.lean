module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_1_contact_point_jet

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (Lemma 5.1). For the actual composition, a contact outer map multiplies the inner
map's pulled-back form. The multiplier follows the actual moving image. -/
def T_5_1_jet_pullback_comp_outer : Prop :=
  ∀ (N : ℕ) (F G : ℂ × P9Pt → P9Pt) (x : P9Pt) {U : Set P9Pt},
    (IsOpen U) →
    (ContactPointJetOn N F U) →
    (G (0,x) ∈ U) →
    (AnalyticAt ℂ G (0,x)) →
    (AnalyticAt ℂ F (0,G (0,x))) →
    (let H := fun p : ℂ × P9Pt => F (p.1,G p)
    let Y := fun ε => G (ε,x)
    let c := contactJetPullback N F Y (fun _ => Pi.single 0 1)
    IsUnit c ∧ ∀ v : P9Pt,
      contactJetPullback N H (fun _ => x) (fun _ => v) =
        c * contactJetPullback N G (fun _ => x) (fun _ => v))

end ProjectiveTwistorEinsteinGerms.Cards
