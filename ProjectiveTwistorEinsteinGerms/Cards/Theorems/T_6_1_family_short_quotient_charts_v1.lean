module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_transverse_domain
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Card 12 (Block E-3): Family-uniform short-flow quotient charts

Lifts `T_4_2_short_quotient_charts` (via uniform `short_transverse_map`,
`short_transverse_separation`, and `short_transverse_section`) to the explicit uniform
parent radius `δ` and inner ball radius `δ / 5` depending only on `(ρ₀, R, T)`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Topology

def T_6_1_family_short_quotient_charts_v1 : Prop :=
  ∀ (ρ₀ R K T : ℝ), 0 < R → 3 * R ≤ T → R < ρ₀ →
    let d := T / 32
    let C := 4 * ρ₀ / d ^ 2
    let δ := min (min d R) ((1 / 72) / (C + 1))
    ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point),
      IsHitFlowData g F γ ρ₀ R K T →
      ∀ r : ℝ, 0 < r → r ≤ δ / 5 →
        let L := Relation.EqvGen.setoid (shortFlowStep g γ r R K T)
        ∀ A : Quotient L, ∃ (c : Bool × Bool) (U : Set (Fin 5 → ℂ)) (a : U → Quotient L),
          IsOpen U ∧ U ⊆ shortTransverseDomain g F γ r R K T δ c ∧
          IsOpenEmbedding a ∧ A ∈ range a ∧
          ∀ (w : U) B, a w = B ↔ shortChartIncidence g F γ r R K T c w.val B

end ProjectiveTwistorEinsteinGerms.Cards
