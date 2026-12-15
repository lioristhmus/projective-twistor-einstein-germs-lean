module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_transverse_domain
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The actual buffered fixed hit and every direction in the same short ray
over the inner ball are in one short-flow class over a common larger ball. -/
def T_8_1_buffered_hit_join : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ), IsHitFlowData g F γ ρ R K T →
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ (j : Bool × Bool) (w : Fin 5 → ℂ),
      w ∈ canonChart R j →
      let L := Relation.EqvGen.setoid (shortFlowStep g γ r R K T)
      ∀ A : Quotient L, shortChartIncidence g F γ r R K T j w A →
        ∃ hit : ShortDirection g (40*r), shortRep hit (hitBase j w) (canonDir F j w) ∧
          ∀ (Q : ShortDirection g r) (y v : Point), Quotient.mk L Q = A → shortRep Q y v →
            ∃ Q' : ShortDirection g (40*r), shortRep Q' y v ∧
              shortFlowRelated g γ (40*r) R K T hit Q'

end ProjectiveTwistorEinsteinGerms.Cards
