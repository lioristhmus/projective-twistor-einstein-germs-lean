module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set Filter
open scoped Topology

/-- Internal auxiliary card (§6.3). Compose the compared genuine fundamental matrices with their moving
auxiliary hit times, then use the actual endpoint contact multiplier. -/
def T_6_3_optical_hit_jets : Prop :=
  ∀ (N : ℕ) (U : Set ℂ),
    (IsOpen U) →
    ∀ (F H : ℂ × ℂ → Fin 2 → Fin 2 → ℂ) (τ ξ : ℂ → ℂ) (c d : ℂ → ℂˣ),
    (τ 0 ∈ U) →
    (AnalyticAt ℂ τ 0) →
    (AnalyticAt ℂ ξ 0) →
    (AnalyticAt ℂ F (0,τ 0)) →
    (AnalyticAt ℂ H (0,τ 0)) →
    (AnalyticAt ℂ (fun ε => (c ε : ℂ)) 0) →
    (AnalyticAt ℂ (fun ε => (d ε : ℂ)) 0) →
    (jetTrunc N τ = jetTrunc N ξ) →
    (jetTrunc N (fun ε => (c ε : ℂ)) = jetTrunc N (fun ε => (d ε : ℂ))) →
    (EqOn (fun t a b => jetTrunc N (fun ε => F (ε,t) a b))
      (fun t a b => jetTrunc N (fun ε => H (ε,t) a b)) U) →
    (∀ a b, jetTrunc N (fun ε => opticalHitMatrix (fun _ : Unit => c ε) (fun _ => τ ε)
    (fun t _ => F (ε,t)) () a b) =
    jetTrunc N (fun ε => opticalHitMatrix (fun _ : Unit => d ε) (fun _ => ξ ε)
      (fun t _ => H (ε,t)) () a b))

end ProjectiveTwistorEinsteinGerms.Cards
