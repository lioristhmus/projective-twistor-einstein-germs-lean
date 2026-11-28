module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Unconditional `N = 0` Seed-Class Vanishing (M4 Milestone, FT13)

Statement card for `ft13_zero_seed_class`, discharging
`FT14ZeroSeedClassSpec P R_guard a` 100% unconditionally for any generation presentation `P`
with `P.repair 0 = 0` and any generation input `a` (definitionally equal by `rfl` to
`∀ {k} P R_guard a, IsGenerationPresentation P → P.repair 0 = 0 → IsGenerationInput a →
FT14ZeroSeedClassSpec P R_guard a` once `ft5RawOfAux` is used).
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

def T_5_ft13_zero_seed_class_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (R_guard : ℝ) (a : GenerationInput k),
    IsGenerationPresentation P → P.repair 0 = 0 → IsGenerationInput a →
    ∀ p ∈ a.base, ∀ (C : GenerationStage 0) (R : SourceStageReadout),
      IsFT14MoserStageInvariant P a p C R →
      ∀ (δ r : ℝ) (zeroLift trial : GenerationStage 1)
        (r_pt_t r_dir_t ρ₀_t : ℝ) (T : SourceStageReadout),
        0 < δ → 1 < r → r < R_guard →
        trial.chart = (fun _ => k5Tube δ r) →
        trial.overlap = supplementTubeOverlap δ r →
        (∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (trial.overlap j i)) →
        Sec5StepRepair P a p C
          ⟨{ trial with trialDefect := 0 }, sec5JunkReadout, zeroLift, trial,
            sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩ →
        FT14LightStageGraphHyp P trial r_pt_t r_dir_t ρ₀_t →
        (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_t,
          restriction 0 (trial.graph i x q) = C.graph i x q) →
        (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ a₁ b₁ : Bool,
          trial.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
        let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false))
          (ft4LiftedDensity C)
        FT14CanonicalReadoutData { trial with density := fun x => jetCoeffLift 0 (C.density x) }
          r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity C) ft14LightConstBundle T →
        (∀ m, 2 ≤ m →
          ft3TrialSchoutenReadout 0 g_trial m (ft3TrialSchoutenOf 0 g_trial m) ∧
          d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf 0 g_trial m) : D5Q m) = 0) →
        ∀ m : ℕ,
          -d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf 0 g_trial (m + 2)) : D5Q (m + 2)) +
            d5Iota (m + 2)
              ((generationPlus (a.input p) m, generationMinus (a.input p) m) -
                trialCoefficientRecord g_trial 1 m) = 0

end ProjectiveTwistorEinsteinGerms.Cards
