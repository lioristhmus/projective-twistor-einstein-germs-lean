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

/-- Proposition 4.1 (manuscript 471–473), the four sentences of the statement, as the conjunction
of the bodies of three cards (copied verbatim, so that this statement imports definitions only):
(1–2) the original analytic record and `Λ` determine a marked holomorphic Einstein germ whose
entire free record is the original one (`T_4_1_factorial_realization`); (3) for bounded
holomorphic input families its normal coordinates and radial spin frames have common positive
domains (`T_4_1_uniform_normal_spin_domains`); (4) the construction is unique up to fixed-mark
isometry (`T_4_1_marked_isometry_uniqueness`). -/
def T_4_1_cartan_realization_einstein_germ : Prop :=
  (∀ (Up : (r : ℕ) → Spinor.FreePlus ℂ r) (Um : (r : ℕ) → Spinor.FreeMinus ℂ r) (Λ : ℂ),
    ResidueFactorialPlus Up → ResidueFactorialMinus Um →
      ∃ g : MetricField, ∃ ρ : ℝ,
        IsMarkedEinsteinGerm Λ g ∧ IsMarkedNormalEinsteinOn Λ g ρ ∧
        (∀ b c : Index, fderiv ℂ (fun y => g y b c) 0 = 0) ∧
        germPlusRecord Λ g = Up ∧ germMinusRecord Λ g = Um) ∧
  (∀ R M : ℝ, 0 < R → 0 ≤ M →
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ X : Record R, ‖X‖ ≤ M →
        ∃ g : MetricField, ∃ F : Point → Matrix Index Index ℂ,
          IsMarkedEinsteinGerm (scalarField (toFamily R X)) g ∧
          IsMarkedNormalEinsteinOn (scalarField (toFamily R X)) g ρ ∧
          IsRadialFrameOn g ρ F ∧
          ∀ r : ℕ,
            germPlusRecord (scalarField (toFamily R X)) g r = (freeFields (toFamily R X) r).1 ∧
            germMinusRecord (scalarField (toFamily R X)) g r = (freeFields (toFamily R X) r).2) ∧
      (∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] (Ω : Set P) (X : P → Record R),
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
                (freeFields (toFamily R (X y)) r).2)) ∧
  (∀ (Λ : ℂ) (g h : MetricField), IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ h →
    germPlusRecord Λ g = germPlusRecord Λ h → germMinusRecord Λ g = germMinusRecord Λ h →
      FixedMarkIsometric g h)

end ProjectiveTwistorEinsteinGerms.Cards
