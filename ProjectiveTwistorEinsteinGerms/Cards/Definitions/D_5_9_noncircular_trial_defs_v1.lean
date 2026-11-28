module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_trial_defect_class_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_fixed_rule_uniform_defs_v1

/-!
# Non-Circular Theorem 5.5 Connection on Actual §5 Execution Stages (`D_5_9_noncircular_trial_defs_v1`)

Pure definition card (zero proof terms; zero `T_*`, `C_*`, or `S_*` imports) linking the
non-circular Theorem 5.5 optical-defect Čech class identification (`HasNonCircularTrialOpticalClass`
and `trialActualDefectCochain` of `D_5_5_trial_defect_class_defs_v1`) directly to every actual
trial stage `(E.trial N p, E.trialReadout N p)` and subsequent corrected stage `E.stage (N + 1) p`
of a §5 execution transcript `E`:

* `HasSec5StageTrialTheorem55Hyp`: bundles the exact nine applicability hypotheses of
  `T_5_5_actual_defect_to_schouten_class_v1` Clause (1) on a trial stage `(trial, T_read)`.
* `HasNonCircularSec5TrialStageAt`: certifies at order `N` and parameter `p` that
  `(E.trial N p, E.trialReadout N p)` satisfies `HasSec5StageTrialTheorem55Hyp` and
  `HasNonCircularTrialOpticalClass`, that for every weight `m = n + 2` the non-circular Čech class
  `E_iso([r_m])` extracted purely from `finiteSourceOpticalDefect` equals the optical class
  `(E.stage (N + 1) p).opticalClass m` (with `d5SymbolD m = 0`), and that substituting this
  non-circular class `E_iso([r_m])` directly into the step-`N` correction series yields the exact
  `HasSum` formula for `(E.stage (N + 1) p).logCoeff i j (N + 1) z - (E.trial N p).logCoeff i j (N + 1) z`.
* `HasNonCircularSec5TrialStages`: asserts `HasNonCircularSec5TrialStageAt P a E N p` for every
  parameter `p ∈ a.base` and every order `N : ℕ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- The exact nine applicability hypotheses of Theorem 5.5 Clause (1)
(`T_5_5_actual_defect_to_schouten_class_v1`) on a pre-correction trial stage `(trial, T_read)`
at order `N + 1`. -/
def HasSec5StageTrialTheorem55Hyp {N : ℕ} (P : GenerationPresentation)
    (trial : GenerationStage (N + 1)) (T_read : SourceStageReadout)
    (r_pt r_dir ρ₀ R : ℝ) (d_trial : ℂ → MPt → ℂ) : Prop :=
  IsGenerationPresentation P ∧
  FT14LightStageGraphHyp P trial r_pt r_dir ρ₀ ∧
  (∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (trial.overlap j i)) ∧
  FT14LightStageDensityHyp trial r_pt d_trial ∧
  (∀ x ∈ Metric.ball (0 : MPt) r_pt, d_trial 0 x = 1) ∧
  FT14CanonicalReadoutData trial r_pt r_dir ρ₀ d_trial ft14LightConstBundle T_read ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index,
    jetTrunc N (fun ε => generationTraceFreeSchouten (T_read.lift.rawMetric ε) x b c) = 0) ∧
  1 < R ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ i : K5Chart, k5Tube δ R ⊆ trial.chart i

/-- Non-circular Theorem 5.5 connection at stage `(N, p)` of an actual §5 execution transcript `E`:
1. the actual trial stage and readout `(E.trial N p, E.trialReadout N p)` satisfy all nine
   applicability hypotheses `HasSec5StageTrialTheorem55Hyp` of Theorem 5.5;
2. `HasNonCircularTrialOpticalClass R (E.trial N p) (E.trialReadout N p)` holds;
3. for every weight `m = n + 2`, the Čech 1-cocycle `r_m` extracted purely from
   `finiteSourceOpticalDefect` maps under every connecting isomorphism `E_iso` directly to the
   optical class `(E.stage (N + 1) p).opticalClass m` stored and used at step `N`, with
   `d5SymbolD m = 0`;
4. substituting `E_iso([r_m])` directly into the step-`N` correction series yields the exact
   `HasSum` formula for `(E.stage (N + 1) p).logCoeff i j (N + 1) z - (E.trial N p).logCoeff i j (N + 1) z`
   on every independent overlap `z ∈ (E.stage (N + 1) p).overlap j i`. -/
def HasNonCircularSec5TrialStageAt {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (N : ℕ) (p : GenerationParam k) : Prop :=
  ∃ (r_pt r_dir ρ₀ R : ℝ) (d_trial : ℂ → MPt → ℂ),
    HasSec5StageTrialTheorem55Hyp P (E.trial N p) (E.trialReadout N p) r_pt r_dir ρ₀ R d_trial ∧
    HasNonCircularTrialOpticalClass R (E.trial N p) (E.trialReadout N p) ∧
    (∀ n : ℕ,
      let m := n + 2
      let r_m := trialActualDefectCochain N
        (strictTrialRebundle (E.trial N p) (E.trialReadout N p)) m
      ∃ hr : WKernelZ1 R m r_m,
        ∀ E_iso : WWeightedH1 R m ≃ₗ[ℂ] D5Q m,
          (∀ (r : wKernelCocycles R m) (A : d5SymTF n) (u : WChart0),
            WConnects R m r A.1 u →
              E_iso (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) →
          E_iso (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R m)) =
            (E.stage (N + 1) p).opticalClass m ∧
          d5SymbolD m (E_iso (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R m))) = 0) ∧
    ∀ (E_iso : ∀ n : ℕ, WWeightedH1 R (n + 2) ≃ₗ[ℂ] D5Q (n + 2)),
      (∀ (n : ℕ) (r : wKernelCocycles R (n + 2)) (A : d5SymTF n) (u : WChart0),
        WConnects R (n + 2) r A.1 u →
          E_iso n (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) →
      ∀ (hr : ∀ n : ℕ, WKernelZ1 R (n + 2)
          (trialActualDefectCochain N
            (strictTrialRebundle (E.trial N p) (E.trialReadout N p)) (n + 2))),
        ∀ i j, P.independent i j → ∀ z ∈ (E.stage (N + 1) p).overlap j i,
          HasSum
            (fun n : ℕ =>
              let r_m := trialActualDefectCochain N
                (strictTrialRebundle (E.trial N p) (E.trialReadout N p)) (n + 2)
              let cls_nc : D5Q (n + 2) :=
                E_iso n (Submodule.Quotient.mk (⟨r_m, hr n⟩ : wKernelCocycles R (n + 2)))
              P.liftCorrection (n + 2)
                (-d5L (n + 2) cls_nc + d5Iota (n + 2)
                  ((if N = 0 then
                    (generationPlus (a.input p) (n + 2 - 2),
                     generationMinus (a.input p) (n + 2 - 2))
                    else 0) - (E.stage (N + 1) p).trialRecord (n + 2))) i j z)
            ((E.stage (N + 1) p).logCoeff i j (N + 1) z - (E.trial N p).logCoeff i j (N + 1) z)

/-- Non-circular Theorem 5.5 connection across every parameter `p ∈ a.base` and every order
`N : ℕ` of an actual §5 execution transcript `E`. -/
def HasNonCircularSec5TrialStages {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k) : Prop :=
  ∀ p ∈ a.base, ∀ N : ℕ, HasNonCircularSec5TrialStageAt P a E N p

end ProjectiveTwistorEinsteinGerms.Cards

end
