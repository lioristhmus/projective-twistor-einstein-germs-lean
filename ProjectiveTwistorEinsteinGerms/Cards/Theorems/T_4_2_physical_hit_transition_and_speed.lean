module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_physical_hit_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (moser-field, Checks.CanonicalHitCoordinates.physicalHitTransitionAndSpeed): if the N-jets of the hit points and frame velocities of two valid analytic families agree, so do the N-jets of the five chart coordinates and of the speed. -/
def T_4_2_physical_hit_transition_and_speed : Prop :=
  ∀ (N : ℕ) (d : Bool × Bool) (F G : ℂ → PhysicalHitReadout),
    (∀ᶠ e in 𝓝 0, (F e).valid d) →
    (∀ᶠ e in 𝓝 0, (G e).valid d) →
    (∀ i, AnalyticAt ℂ (fun e => (F e).velocity i) 0) →
    (∀ i, AnalyticAt ℂ (fun e => (G e).velocity i) 0) →
    (∀ i, jetTrunc N (fun e => (F e).point i) = jetTrunc N (fun e => (G e).point i)) →
    (∀ i, jetTrunc N (fun e => (F e).velocity i) = jetTrunc N (fun e => (G e).velocity i)) →
    ((∀ q, jetTrunc N (fun e => (F e).w q) = jetTrunc N (fun e => (G e).w q)) ∧
    jetTrunc N (fun e => (F e).speed) = jetTrunc N (fun e => (G e).speed))

end ProjectiveTwistorEinsteinGerms.Cards
