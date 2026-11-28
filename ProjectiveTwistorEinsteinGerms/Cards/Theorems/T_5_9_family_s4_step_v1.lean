module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# Block I-A Card A6: Family-Uniform S-4 Optical Contact Correction Step (Section 5, Prop 5.9 / Option B-2, v1)

Pure statement card (zero `T_*` / `C_*` imports).
Combines Card A5a (`T_5_9_family_s4_uniform_sources_v1`) and Card A5b
(`T_5_9_family_s4_optical_bounds_v1`) to define ONE parameter-uniform shrunk tube radius
`e := (B_opt + 2)⁻¹ * δ_t` and the jointly `(p, w)`-holomorphic optical shift
`H p i j w := ∑' m, fixedOpticalWeight N a p (trial_filled p) P 3 m i j w`, returning the
corrected stage family `next` satisfying `IsFamilyUniformContactData P V' e r_t next` together
with fiberwise `Sec5StepTrialReadout`, `Sec5StepTrialCurvature`, `Sec5StepCorrectedAtlas`, and
the contact displacement / `HasSum` identities on `V'`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric MvPolynomial Set Filter
open scoped NNReal Topology BigOperators

def T_5_9_family_s4_step_v1 : Prop :=
  ∀ {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {zeroLift trial : GenerationParam k → GenerationStage (N + 1)}
    {D_trial : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
    IsP59RepairPresentation P →
    IsGenerationInput a →
    IsOpen V' → IsCompact (closure V') → closure V' ⊆ V →
    IsFamilyUniformStageData P a V δ R rPt rDir η S_prev →
    IsFamilyUniformGraphData P V δ_t r_t r_pt_t r_dir_t ρ₀_t trial →
    δ_t ≤ δ → r_t ≤ R → r_t < (3 : ℝ) → r_pt_t ≤ rPt →
    (∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) r_pt_t, ∀ i : K5Chart,
      ∀ q ∈ Metric.ball (0 : K5Dir) r_dir_t,
        restriction N ((trial p).graph i x q) = (S_prev p).1.graph i x q) →
    (∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i, ∀ t ≤ N,
      (trial p).logCoeff i j t z = (S_prev p).1.logCoeff i j t z) →
    (∀ p ∈ V,
      Sec5StepRepair P a p (S_prev p).1
        ⟨{ trial p with trialDefect := D_trial p }, sec5JunkReadout,
          zeroLift p, trial p, sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩) →
    (N = 0 → ∀ p ∈ V,
      D_trial p = 0 ∧
      (∀ z ∈ (trial p).overlap (false, false) (true, false),
        (trial p).logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
      (∀ z ∈ (trial p).overlap (false, false) (false, true),
        (trial p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z)) →
    let trial_d : GenerationParam k → GenerationStage (N + 1) := fun p =>
      { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
    let d_trial : GenerationParam k → ℂ → MPt → ℂ := fun p => ft4LiftedDensity (S_prev p).1
    let g_trial : GenerationParam k → ℂ → MetricField := fun p =>
      ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (d_trial p)
    let schouten : GenerationParam k → (m : ℕ) → d5SymTF (m - 2) := fun p =>
      ft3TrialSchoutenOf N (g_trial p)
    let record : GenerationParam k → (m : ℕ) → D5W m := fun p m =>
      trialCoefficientRecord (g_trial p) (N + 1) (m - 2)
    ∃ (e : ℝ)
      (next : GenerationParam k → GenerationStage (N + 1))
      (T_read : GenerationParam k → SourceStageReadout)
      (H : GenerationParam k → K5Chart → K5Chart → P9Pt → ℂ),
      0 < e ∧ e ≤ δ_t ∧
      IsFamilyUniformContactData P V' e r_t next ∧
      (∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (next p).overlap j i, ∀ t ≤ N,
        (next p).logCoeff i j t z = (S_prev p).1.logCoeff i j t z) ∧
      (∀ p ∈ V',
        (∀ i, (next p).chart i ⊆ (trial p).chart i) ∧
        (∀ i j, (next p).overlap i j ⊆ (trial p).overlap i j) ∧
        (next p).trialDefect = D_trial p ∧
        (∀ m, (next p).trialSchouten m = schouten p m ∧
          (next p).opticalClass m = Submodule.Quotient.mk (schouten p m) ∧
          (next p).trialRecord m = record p m) ∧
        FT14CanonicalReadoutData (trial_d p) r_pt_t r_dir_t ρ₀_t (d_trial p)
          ft14LightConstBundle (T_read p) ∧
        let trial1 : GenerationStage (N + 1) :=
          { trial_d p with
            cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState (T_read p).lift ε i z q) }
        Sec5StepRepair P a p (S_prev p).1
          ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p,
            sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
        Sec5StepTrialReadout (S_prev p).1
          ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p,
            sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
        Sec5StepTrialCurvature
          ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p,
            sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
        Sec5StepCorrectedAtlas P a p (S_prev p).1
          ⟨next p, sec5JunkReadout, zeroLift p, trial1, T_read p,
            sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
        (∀ i j, H p i j ∈ k5CubicGauge ((next p).overlap j i)) ∧
        (∀ i j, ∀ z ∈ (next p).overlap i j, ∀ d : Fin 5,
          (next p).point i j z d - (trial p).point i j z d =
            -(p81ContactVector (H p i j) (k5Transition i j z) d) • highestGenerator N) ∧
        (∀ i j, ∀ w ∈ (next p).overlap j i,
          HasSum
            (fun m : ℕ => P.liftCorrection (m + 2)
              (-d5L (m + 2) ((next p).opticalClass (m + 2)) +
                d5Iota (m + 2)
                  (((if N = 0 then (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) else 0) : D5W (m + 2)) -
                    (next p).trialRecord (m + 2))) i j w)
            (H p i j w)))

end ProjectiveTwistorEinsteinGerms.Cards

end
