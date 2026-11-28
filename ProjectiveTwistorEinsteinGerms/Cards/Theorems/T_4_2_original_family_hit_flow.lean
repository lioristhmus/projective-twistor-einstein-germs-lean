module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordOriginalField

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField

/-- The original bounded holomorphic records give marked normal Einstein
realizations, with the original free records in both chiralities and with
common hit-flow data. The entire given parameter set is retained. -/
def T_4_2_original_family_hit_flow : Prop :=
  ∀ r₀ M : ℝ, 0 < r₀ → 0 ≤ M →
    ∃ ρ₀ R T : ℝ, 0 < ρ₀ ∧ 0 < R ∧ R < ρ₀ ∧ 3 * R ≤ T ∧
      ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P]
        (Ω : Set P) (X : P → Record r₀),
        AnalyticOnNhd ℂ X Ω → (∀ q ∈ Ω, ‖X q‖ ≤ M) →
        ∃ (G F : P × Point → Matrix Index Index ℂ) (γ : P × (Point × Point × ℂ) → Point),
          (∀ a b, AnalyticOnNhd ℂ (fun p => G p a b) (Ω ×ˢ Metric.ball (0 : Point) ρ₀)) ∧
          (∀ a b, AnalyticOnNhd ℂ (fun p => F p a b) (Ω ×ˢ Metric.ball (0 : Point) R)) ∧
          AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R 5 T) ∧
          ∀ q ∈ Ω,
            IsMarkedNormalEinsteinOn (scalarField (toFamily r₀ (X q))) (fun x => G (q, x)) ρ₀ ∧
            IsHitFlowData (fun x => G (q, x)) (fun x => F (q, x))
              (fun x k t => γ (q, x, k, t)) ρ₀ R 5 T ∧
            ∀ r : ℕ,
              germPlusRecord (scalarField (toFamily r₀ (X q))) (fun x => G (q, x)) r =
                (freeFields (toFamily r₀ (X q)) r).1 ∧
              germMinusRecord (scalarField (toFamily r₀ (X q))) (fun x => G (q, x)) r =
                (freeFields (toFamily r₀ (X q)) r).2

end ProjectiveTwistorEinsteinGerms.Cards
