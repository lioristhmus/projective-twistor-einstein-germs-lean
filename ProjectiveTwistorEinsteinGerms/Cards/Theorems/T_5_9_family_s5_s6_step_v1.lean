module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# Block I-A Card A7: Family-Uniform S-5 & S-6 Density, Optical Cancellation, and V2 Tractor Step (Section 5, Prop 5.9 / Option B-2, v1)

Pure statement card (zero `T_*` / `C_*` imports).
Given the stage-`N` family-uniform invariant `S_prev`, the trial graph family `trial` (from S-1 +
first Moser graph), the S-4 corrected contact family `next_c`, and the second Moser graph family
`next_g` over `V` (with precompact `V' ⊆ closure V' ⊆ V`), constructs the jointly `(p, ε, x)`-
analytic pre-constant density `d_pre` (via explicit `ft13Hess0PrimitivePoly` power series), the
holomorphic constant correction `c_corr p`, the corrected density `d_next`, and the V2 strict
canonical standard tractor readout `R_next`, producing a full step output `O : GenerationParam k →
Sec5StepOutput N` satisfying `IsFamilyUniformStageData` at order `N + 1` on `V'` together with
fiberwise `IsSec5Step`, `IsAnalyticSourceReadout` on trial and beforeConstant readouts,
`IsStrictSourceContactMultiplierV2` on beforeConstant, and domain equality between `beforeConstant`
and `next`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric MvPolynomial Set Filter
open scoped NNReal Topology BigOperators

def T_5_9_family_s5_s6_step_v1 : Prop :=
  ∀ {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)}
    {δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t δ_n r_n r_pt_n r_dir_n ρ₀_n : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {zeroLift trial next_g : GenerationParam k → GenerationStage (N + 1)}
    {T_read : GenerationParam k → SourceStageReadout}
    {H : GenerationParam k → K5Chart → K5Chart → P9Pt → ℂ},
    IsP59RepairPresentation P →
    IsGenerationInput a →
    IsOpen V' → IsCompact (closure V') → closure V' ⊆ V →
    IsFamilyUniformStageData P a V δ R rPt rDir η S_prev →
    IsFamilyUniformGraphData P V δ_t r_t r_pt_t r_dir_t ρ₀_t trial →
    IsFamilyUniformGraphData P V δ_n r_n r_pt_n r_dir_n ρ₀_n next_g →
    δ_n ≤ δ_t → δ_t ≤ δ → r_n ≤ r_t → r_t ≤ R → r_t < (3 : ℝ) →
    r_pt_n ≤ r_pt_t → r_pt_t ≤ rPt →
    (∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) r_pt_t, ∀ i : K5Chart,
      ∀ q ∈ Metric.ball (0 : K5Dir) r_dir_t,
        restriction N ((trial p).graph i x q) = (S_prev p).1.graph i x q) →
    (∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) r_pt_n, ∀ i : K5Chart,
      ∀ q ∈ Metric.ball (0 : K5Dir) r_dir_n,
        restriction N ((next_g p).graph i x q) = (S_prev p).1.graph i x q) →
    let trial_d : GenerationParam k → GenerationStage (N + 1) := fun p =>
      { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
    let d_trial : GenerationParam k → ℂ → MPt → ℂ := fun p => ft4LiftedDensity (S_prev p).1
    let g_trial : GenerationParam k → ℂ → MetricField := fun p =>
      ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (d_trial p)
    let schouten : GenerationParam k → (m : ℕ) → d5SymTF (m - 2) := fun p =>
      ft3TrialSchoutenOf N (g_trial p)
    let record : GenerationParam k → (m : ℕ) → D5W m := fun p m =>
      trialCoefficientRecord (g_trial p) (N + 1) (m - 2)
    (∀ p ∈ V,
      (∀ m, (next_g p).trialSchouten m = schouten p m ∧
        (next_g p).opticalClass m = Submodule.Quotient.mk (schouten p m) ∧
        (next_g p).trialRecord m = record p m) ∧
      FT14CanonicalReadoutData (trial_d p) r_pt_t r_dir_t ρ₀_t (d_trial p)
        ft14LightConstBundle (T_read p) ∧
      let trial1 : GenerationStage (N + 1) :=
        { trial_d p with
          cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState (T_read p).lift ε i z q) }
      Sec5StepRepair P a p (S_prev p).1
        ⟨next_g p, sec5JunkReadout, zeroLift p, trial1, T_read p,
          sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
      Sec5StepTrialReadout (S_prev p).1
        ⟨next_g p, sec5JunkReadout, zeroLift p, trial1, T_read p,
          sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
      Sec5StepTrialCurvature
        ⟨next_g p, sec5JunkReadout, zeroLift p, trial1, T_read p,
          sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
      Sec5StepCorrectedAtlas P a p (S_prev p).1
        ⟨next_g p, sec5JunkReadout, zeroLift p, trial1, T_read p,
          sec5JunkStage (N + 1), sec5JunkReadout⟩ ∧
      (∀ i j, H p i j ∈ k5CubicGauge ((next_g p).overlap j i)) ∧
      (∀ i j, ∀ z ∈ (next_g p).overlap i j, ∀ d : Fin 5,
        (next_g p).point i j z d - (trial p).point i j z d =
          -(p81ContactVector (H p i j) (k5Transition i j z) d) • highestGenerator N) ∧
      (∀ i j, ∀ w ∈ (next_g p).overlap j i,
        HasSum
          (fun m : ℕ => P.liftCorrection (m + 2)
            (-d5L (m + 2) ((next_g p).opticalClass (m + 2)) +
              d5Iota (m + 2)
                (((if N = 0 then (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) else 0) : D5W (m + 2)) -
                  (next_g p).trialRecord (m + 2))) i j w)
          (H p i j w))) →
    ∃ (O : GenerationParam k → Sec5StepOutput N) (rPt_out η_out : ℝ),
      0 < rPt_out ∧ rPt_out ≤ r_pt_n ∧ 0 < η_out ∧
      IsFamilyUniformStageData P a V' δ_n r_n rPt_out r_dir_n η_out
        (fun p => ((O p).next, (O p).nextReadout)) ∧
      ∀ p ∈ V',
        IsSec5Step P a p (S_prev p).1 (O p) ∧
        IsAnalyticSourceReadout (O p).trial (O p).trialReadout ∧
        IsAnalyticSourceReadout (O p).beforeConstant (O p).beforeConstantReadout ∧
        IsStrictSourceContactMultiplierV2 (O p).beforeConstant (O p).beforeConstantReadout ∧
        (∀ i, (O p).beforeConstant.chart i = (O p).next.chart i) ∧
        (∀ i j, (O p).beforeConstant.overlap i j = (O p).next.overlap i j)

end ProjectiveTwistorEinsteinGerms.Cards

end
