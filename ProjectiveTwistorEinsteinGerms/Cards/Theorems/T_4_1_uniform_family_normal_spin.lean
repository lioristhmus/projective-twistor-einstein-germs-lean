module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open scoped Topology BigOperators

/-- Proposition 4.1, third sentence, family form: for every bound `M` on original records of
radius `R` there is one radius `ρ > 0` such that every holomorphic family `X : P → Record R`
on a set `Ω` with `‖X y‖ ≤ M` has joint analytic marked normal Einstein realizations `G` and
radially parallel orthonormal frames `F` on `Ω × ball 0 ρ`, with the entire original free
record at every parameter. -/
def T_4_1_uniform_family_normal_spin : Prop :=
  ∀ R M : ℝ, 0 < R → 0 ≤ M →
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] (Ω : Set P) (X : P → Record R),
        AnalyticOnNhd ℂ X Ω → (∀ y ∈ Ω, ‖X y‖ ≤ M) →
        ∃ G F : P × Point → Matrix Index Index ℂ,
          (∀ i j, AnalyticOnNhd ℂ (fun p => G p i j) (Ω ×ˢ Metric.ball (0 : Point) ρ)) ∧
          (∀ i j, AnalyticOnNhd ℂ (fun p => F p i j) (Ω ×ˢ Metric.ball (0 : Point) ρ)) ∧
          ∀ y ∈ Ω,
            IsMarkedEinsteinGerm (scalarField (toFamily R (X y))) (fun x => G (y, x)) ∧
            IsMarkedNormalEinsteinOn (scalarField (toFamily R (X y))) (fun x => G (y, x)) ρ ∧
            IsRadialFrameOn (fun x => G (y, x)) ρ (fun x => F (y, x)) ∧
            ∀ r : ℕ,
              germPlusRecord (scalarField (toFamily R (X y))) (fun x => G (y, x)) r =
                (freeFields (toFamily R (X y)) r).1 ∧
              germMinusRecord (scalarField (toFamily R (X y))) (fun x => G (y, x)) r =
                (freeFields (toFamily R (X y)) r).2

end ProjectiveTwistorEinsteinGerms.Cards
