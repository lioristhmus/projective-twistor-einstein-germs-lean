module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (§6.3). The finite transverse-clock equation follows by substituting the selected
finite clock in the actual vanishing coordinate and taking its jet. -/
def T_6_3_actual_moving_transverse_time_jets : Prop :=
  ∀ (N : ℕ) (c : Bool × Bool) (A B : ℂ × ℂ → Point) (τ θ : ℂ → ℂ),
    (τ 0 = θ 0) →
    (AnalyticAt ℂ τ 0) →
    (AnalyticAt ℂ θ 0) →
    (AnalyticAt ℂ A (0,τ 0)) →
    (AnalyticAt ℂ B (0,θ 0)) →
    (deriv (fun t => B (0,t) (p1Hat c.1,p1Hat c.2)) (θ 0) ≠ 0) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), A (ε,τ ε) (p1Hat c.1,p1Hat c.2) = 0) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), B (ε,θ ε) (p1Hat c.1,p1Hat c.2) = 0) →
    (∀ᶠ t in 𝓝 (τ 0),
      jetTruncVec N (fun ε => A (ε,t)) = jetTruncVec N (fun ε => B (ε,t))) →
    (jetTrunc N τ = jetTrunc N θ)

end ProjectiveTwistorEinsteinGerms.Cards
