module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set Filter
open scoped Topology BigOperators

/-- Internal auxiliary card (§6.3). Once the same time parameter is used on the two genuine graph curves,
no separate comparison of time derivatives or optical potentials is needed. -/
def T_6_3_clocked_optical_potential_jets : Prop :=
  ∀ (N : ℕ) (G H : ℂ × ℂ → Fin 2 → Fin 2 → ℂ) {r : ℝ},
    (0 < r) →
    ∀ (U : Set ℂ),
    (IsOpen U) →
    ∀ (t : ℂ),
    (t ∈ U) →
    (AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ U)) →
    (AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r ×ˢ U)) →
    ((matDeriv 1 (fun u => G (0,u)) t).det ≠ 0) →
    (∀ u ∈ U, ∀ a b, jetTrunc N (fun ε => G (ε,u) a b) =
      jetTrunc N (fun ε => H (ε,u) a b)) →
    (jetTrunc N (fun ε => opticalPotential (fun u => G (ε,u)) t) =
    jetTrunc N (fun ε => opticalPotential (fun u => H (ε,u)) t))

end ProjectiveTwistorEinsteinGerms.Cards
