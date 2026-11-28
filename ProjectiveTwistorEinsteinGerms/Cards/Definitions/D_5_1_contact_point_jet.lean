module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- The polynomial or jointly analytic family acts on a frame vector at
the varying spatial point, before truncation in the same amplitude. -/
def contactJetPullback (N : ℕ) (F : ℂ × P9Pt → P9Pt) (Z V : ℂ → P9Pt) : JetAlgebra N :=
  jetTrunc N (fun e => k5Alpha (F (e,Z e)) (fderiv ℂ (fun y => F (e,y)) (Z e) (V e)))

/-- The fixed-point contact condition for a single family on its own
retained open overlap. The multiplier is its value on the source Reeb vector. -/
def ContactPointJetOn (N : ℕ) (F : ℂ × P9Pt → P9Pt) (U : Set P9Pt) : Prop :=
  ∀ x ∈ U,
    let c := contactJetPullback N F (fun _ => x) (fun _ => Pi.single 0 1)
    IsUnit c ∧ ∀ v : P9Pt,
      contactJetPullback N F (fun _ => x) (fun _ => v) = c * algebraMap ℂ _ (k5Alpha x v)

end ProjectiveTwistorEinsteinGerms.Cards
