module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_1_contact_point_jet

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (Lemma 5.1). The actual stored reverse transition is contact using the contact law
of the forward orientation and the local identity of the composed point jets. -/
def T_5_1_point_jet_on_saved_inverse : Prop :=
  ∀ (N : ℕ) (F G : ℂ × P9Pt → P9Pt) {U V : Set P9Pt},
    (IsOpen V) →
    (ContactPointJetOn N F V) →
    (∀ x ∈ U, G (0,x) ∈ V) →
    (∀ x ∈ U, AnalyticAt ℂ G (0,x)) →
    (∀ y ∈ V, AnalyticAt ℂ F (0,y)) →
    (∀ x ∈ U, ∀ᶠ z in 𝓝 x,
      jetTruncVec N (fun ε => F (ε,G (ε,z))) = jetTruncVec N (fun _ => z)) →
    (ContactPointJetOn N G U)

end ProjectiveTwistorEinsteinGerms.Cards
