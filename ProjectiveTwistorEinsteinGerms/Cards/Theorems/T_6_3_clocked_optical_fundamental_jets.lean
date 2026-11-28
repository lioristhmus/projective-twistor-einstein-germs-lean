module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set Filter
open scoped Topology

/-- Internal auxiliary card (§6.3). The two actual tangent-graph curves are already in the common auxiliary
time. Their coefficient agreement implies that of the initialized optical
fundamental matrices at every fixed time on the common disk. -/
def T_6_3_clocked_optical_fundamental_jets : Prop :=
  ∀ (N : ℕ) {r : ℝ},
    (0 < r) →
    ∀ (U : Set ℂ),
    (IsOpen U) →
    (IsPreconnected U) →
    (0 ∈ U) →
    ∀ (G H F E : ℂ × ℂ → Fin 2 → Fin 2 → ℂ),
    (AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ U)) →
    (AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r ×ˢ U)) →
    (AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U)) →
    (AnalyticOnNhd ℂ E (Metric.ball (0 : ℂ) r ×ˢ U)) →
    (∀ t ∈ U, (matDeriv 1 (fun u => G (0,u)) t).det ≠ 0) →
    (∀ p ∈ Metric.ball (0 : ℂ) r ×ˢ U, (matDeriv 1 (fun t => G (p.1,t)) p.2).det ≠ 0) →
    (∀ p ∈ Metric.ball (0 : ℂ) r ×ˢ U, (matDeriv 1 (fun t => H (p.1,t)) p.2).det ≠ 0) →
    (∀ ε ∈ Metric.ball (0 : ℂ) r,
      IsOpticalFundamentalOn U (opticalPotential (fun t => G (ε,t))) (fun t => F (ε,t))) →
    (∀ ε ∈ Metric.ball (0 : ℂ) r,
      IsOpticalFundamentalOn U (opticalPotential (fun t => H (ε,t))) (fun t => E (ε,t))) →
    (∀ t ∈ U, ∀ a b, jetTrunc N (fun ε => G (ε,t) a b) =
      jetTrunc N (fun ε => H (ε,t) a b)) →
    (EqOn (fun t i j => jetTrunc N (fun ε => F (ε,t) i j))
    (fun t i j => jetTrunc N (fun ε => E (ε,t) i j)) U)

end ProjectiveTwistorEinsteinGerms.Cards
