module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_marked_initial_screen_basis

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Internal auxiliary card (Proposition 5.3, marked null screen frame): if all entries of
`A : E → Matrix` and the direction `z : E → ℂ × ℂ` are analytic at `p`, then every entry of
`u ↦ markedInitialScreenBasis (A u) c (z u)` is analytic at `p`. -/
def T_5_3_marked_initial_screen_basis_analytic : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E → Matrix Index Index ℂ) (z : E → ℂ × ℂ) (p : E),
    (∀ i j, AnalyticAt ℂ (fun u => A u i j) p) → AnalyticAt ℂ z p →
    ∀ (c : Bool × Bool) (i j : Index),
    AnalyticAt ℂ (fun u => markedInitialScreenBasis (A u) c (z u) i j) p

end ProjectiveTwistorEinsteinGerms.Cards
