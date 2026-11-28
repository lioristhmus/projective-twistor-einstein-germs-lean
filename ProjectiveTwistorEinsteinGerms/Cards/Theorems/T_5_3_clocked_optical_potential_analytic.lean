module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set Filter
open scoped Topology BigOperators

/-- Internal auxiliary card (§5.3). The constructed genuine graph curve gives a jointly analytic optical
coefficient near each point where its first time derivative is nonsingular. -/
def T_5_3_clocked_optical_potential_analytic : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × ℂ → Fin 2 → Fin 2 → ℂ) (p : E × ℂ),
    (AnalyticAt ℂ G p) →
    ((matDeriv 1 (fun t => G (p.1,t)) p.2).det ≠ 0) →
    (AnalyticAt ℂ (fun u : E × ℂ => opticalPotential (fun t => G (u.1,t)) u.2) p)

end ProjectiveTwistorEinsteinGerms.Cards
