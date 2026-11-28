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

/-- Internal auxiliary card (§6.3). Substitute two analytic moving clocks with the same amplitude jet into
actual time-dependent vector families. -/
def T_6_3_actual_moving_time_vector_jets : Prop :=
  ∀ (N : ℕ) (A B : ℂ × ℂ → Point) (τ θ : ℂ → ℂ),
    (AnalyticAt ℂ τ 0) →
    (AnalyticAt ℂ θ 0) →
    (AnalyticAt ℂ A (0,τ 0)) →
    (AnalyticAt ℂ B (0,τ 0)) →
    (∀ᶠ t in 𝓝 (τ 0),
      jetTruncVec N (fun ε => A (ε,t)) = jetTruncVec N (fun ε => B (ε,t))) →
    (jetTrunc N τ = jetTrunc N θ) →
    (jetTruncVec N (fun ε => A (ε,τ ε)) = jetTruncVec N (fun ε => B (ε,θ ε)))

end ProjectiveTwistorEinsteinGerms.Cards
