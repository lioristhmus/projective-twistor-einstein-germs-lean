module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- `j_ε^N` is a ring homomorphism on functions analytic at `0`: it is additive,
multiplicative, and sends a constant `c` to `c ∈ A_N`. -/
def T_6_jet_trunc_ring_hom : Prop :=
  ∀ (N : ℕ) (f g : ℂ → ℂ), AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
    jetTrunc N (fun ε => f ε + g ε) = jetTrunc N f + jetTrunc N g ∧
    jetTrunc N (fun ε => f ε * g ε) = jetTrunc N f * jetTrunc N g ∧
    ∀ c : ℂ, jetTrunc N (fun _ => c) = algebraMap ℂ (JetAlgebra N) c

end ProjectiveTwistorEinsteinGerms.Cards
