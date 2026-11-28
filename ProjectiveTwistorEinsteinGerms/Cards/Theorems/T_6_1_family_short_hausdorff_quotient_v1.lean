module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Card 11 (Block E-2): Family-uniform closed relation, open projection, Hausdorff quotient,
and closed sky embeddings

Lifts `T_4_2_short_closed_relation`, `T_4_2_short_open_projection`,
`T_4_2_short_hausdorff_quotient`, and `T_4_2_short_sky_embedding` to the explicit uniform
inner ball radius `δ / 5` depending only on `(ρ₀, R, T)`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Topology WithLp

def T_6_1_family_short_hausdorff_quotient_v1 : Prop :=
  ∀ (ρ₀ R K T : ℝ), 0 < R → 3 * R ≤ T → R < ρ₀ →
    let d := T / 32
    let C := 4 * ρ₀ / d ^ 2
    let δ := min (min d R) ((1 / 72) / (C + 1))
    ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point),
      IsHitFlowData g F γ ρ₀ R K T →
      ∀ r : ℝ, 0 < r → r ≤ δ / 5 →
        let L := Relation.EqvGen.setoid (shortFlowStep g γ r R K T)
        IsClosed {b : ShortDirection g r × ShortDirection g r |
          shortFlowRelated g γ r R K T b.1 b.2} ∧
        IsOpenQuotientMap (Quotient.mk L) ∧
        T2Space (Quotient L) ∧
        ∀ (x : Point), ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
          let sky := {P : ShortDirection g r | ∃ k : Point, shortRep P x k}
          IsClosedEmbedding (fun P : sky => Quotient.mk L P.val)

end ProjectiveTwistorEinsteinGerms.Cards
