module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# Vacuum Growth and Corrected Contact Atlas Core from Optical Potential & Record Bound (`FT13VacuumGrowth`)

Statement card bundling `ft13_stepCorrectedAtlasCore_of_potential_and_record`: given
`HasVacuumOpticalPotential` and `HasTrialRecordFactorialBound` on the trial stage,
produces the shrunk corrected stage `D : GenerationStage (n + 1)` and optical contact
class `H` satisfying all clauses of `Sec5StepCorrectedAtlasCore`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set
open scoped NNReal

def T_5_ft13_vacuum_growth_v1 : Prop :=
  ∀ {k : ℕ} (n : ℕ)
    (P : GenerationPresentation) (a : GenerationInput k) (p : GenerationParam k)
    (prev : GenerationStage n) (trial : GenerationStage (n + 1))
    (schouten : (m : ℕ) → d5SymTF (m - 2))
    (record : (m : ℕ) → Spinor.FreePlus ℂ (m - 2) × Spinor.FreeMinus ℂ (m - 2)),
    IsGenerationPresentation P →
    ∀ (R : ℝ≥0) (lower : C1HomogeneousPartial),
    P.liftCorrection = (appendixCGuardedC1Presentation P lower R).liftCorrection →
    (∀ m, 2 ≤ m → P.liftCorrection m 0 = 0) →
    ∀ (δ r : ℝ), 0 < δ → 1 < r → r < R →
    IsGenerationInput a → p ∈ a.base →
    HasVacuumOpticalPotential
      { trial with
        trialSchouten := schouten,
        trialRecord := record,
        opticalClass := fun m => Submodule.Quotient.mk (schouten m) } →
    HasTrialRecordFactorialBound
      { trial with
        trialSchouten := schouten,
        trialRecord := record,
        opticalClass := fun m => Submodule.Quotient.mk (schouten m) } →
    IsFiniteContactStage trial →
    (∀ i j, sec5TubeOverlap δ r i j ⊆ trial.overlap i j) →
    (∀ i j w, w ∈ sec5TubeOverlap δ r i j →
      stagePointJetBody (n + 1) (trial.point i j w) = k5Transition i j w) →
    (∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ r i j,
      trial.point i j z = generationPointFromLog (n + 1) (trial.logCoeff i j) i j z) →
    (∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ r j i)) →
    (∀ i j, P.independent i j → ∀ z ∈ trial.overlap j i, ∀ m, m ≤ n →
      trial.logCoeff i j m z = prev.logCoeff i j m z) →
    (n = 0 →
      (∀ z ∈ trial.overlap (false, false) (true, false),
        trial.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
      (∀ z ∈ trial.overlap (false, false) (false, true),
        trial.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z)) →
    (n = 0 → ∀ m,
      -d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) +
        d5Iota (m + 2)
          ((generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) -
            record (m + 2)) = 0) →
    ∃ (e : ℝ) (D : GenerationStage (n + 1)) (H : K5Chart → K5Chart → P9Pt → ℂ),
      0 < e ∧ e ≤ δ ∧
      (∀ i, D.chart i = k5Tube e r) ∧
      (∀ i j, D.overlap i j = sec5TubeOverlap e r i j) ∧
      (∀ i j, D.overlap i j ⊆ trial.overlap i j) ∧
      (∀ i j, ∀ z ∈ D.overlap i j, (i.2 ≠ j.2 → r⁻¹ < ‖z 2‖) ∧ (i.1 ≠ j.1 → r⁻¹ < ‖z 4‖)) ∧
      (∀ i j z d, restriction n (D.point i j z d) = restriction n (trial.point i j z d)) ∧
      OpticalContactUpdateLawsIndependent n P trial D H ∧
      (∀ i j, H i j ∈ k5CubicGauge (D.overlap j i)) ∧
      (∀ i j, ∀ z ∈ D.overlap j i,
        HasSum
          (fun m : ℕ => P.liftCorrection (m + 2)
            (-d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) +
              d5Iota (m + 2)
                ((if n = 0 then
                  (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                  else 0) - record (m + 2))) i j z)
          (H i j z)) ∧
      (∀ i j, P.independent i j → ∀ z ∈ D.overlap j i,
        HasSum
          (fun m : ℕ => P.liftCorrection (m + 2)
            (-d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) +
              d5Iota (m + 2)
                ((if n = 0 then
                  (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                  else 0) - record (m + 2))) i j z)
          (D.logCoeff i j (n + 1) z - trial.logCoeff i j (n + 1) z)) ∧
      (∀ i j, P.independent i j → ∀ z ∈ D.overlap j i, ∀ m, m ≤ n →
        D.logCoeff i j m z = prev.logCoeff i j m z) ∧
      IsFiniteContactStage D ∧
      (∀ i j, P.independent i j → ∀ z ∈ D.overlap i j, ∀ q,
        D.point i j z q = generationPointFromLog (n + 1) (D.logCoeff i j) i j z q) ∧
      (∀ i j m, D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i)) ∧
      (n = 0 →
        (∀ z ∈ D.overlap (false, false) (true, false),
          D.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
        (∀ z ∈ D.overlap (false, false) (false, true),
          D.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z))

end ProjectiveTwistorEinsteinGerms.Cards
