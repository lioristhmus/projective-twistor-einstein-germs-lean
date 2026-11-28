module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_trial_defect_class_defs_v1
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Non-Circular Inhomogeneous Trial Optical Ray ODE and Explicit `ε^(N + 1)`-Order Defect Formula (Section 5, Theorem 5.5, v1)

Pure statement card (zero `T_*` / `C_*` / `S_*` imports).
On a pre-correction trial stage `(trial_d, d_trial, T_read)` satisfying ONLY non-circular
hypotheses (`IsGenerationPresentation P`, `FT14LightStageGraphHyp`, `k5CubicGauge`,
`FT14LightStageDensityHyp`, `FT14CanonicalReadoutData ... ft14LightConstBundle T_read`, and
order-`N` vanishing `∀ᶠ x in 𝓝 0, ∀ b c, jetTrunc N (generationTraceFreeSchouten g_trial) = 0`
inherited from the previous corrected stage; NO `IsGenerationStep`, NO
`opticalClass = [trialSchouten]`):

For `T_strict := strictTrialRebundle trial_d T_read`:
1. `T_strict` satisfies `IsStrictSourceContactMultiplierV2 trial_d T_strict`;
2. `finiteSourceOpticalDefect T_strict.lift` vanishes modulo `ε^(N + 1)` on every overlap;
3. the `ε^(N + 1)`-order actual optical Cauchy defect `trialActualDefectAtOrder N T_strict i j z`
   is given by the explicit variation-of-constants integral along the flat reference ray
   `x₀(s) = ft2RayPoint i z s`, `v₀ = ft2RayDir i z`, `τ₀ = ft2HitTime i j z` of
   `Q_i(s) := d_trial 0 (x₀(s)) * ∑ b c, P^{trial,∘}_{(N+1)}(x₀(s))_{bc} * v₀ b * v₀ c`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter
open scoped Topology BigOperators

def T_5_5_trial_ray_ode_defect_v1 : Prop :=
  ∀ {N : ℕ} {P : GenerationPresentation} (trial_d : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ : ℝ} (d_trial : ℂ → MPt → ℂ) (T_read : SourceStageReadout),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P trial_d r_pt r_dir ρ₀ →
    (∀ i j m, trial_d.logCoeff i j m ∈ k5CubicGauge (trial_d.overlap j i)) →
    FT14LightStageDensityHyp trial_d r_pt d_trial →
    FT14CanonicalReadoutData trial_d r_pt r_dir ρ₀ d_trial ft14LightConstBundle T_read →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T_read.lift.rawMetric ε) x b c) = 0) →
    let T_strict := strictTrialRebundle trial_d T_read
    let g_trial := T_read.lift.rawMetric
    IsStrictSourceContactMultiplierV2 trial_d T_strict ∧
    (∀ i j, ∀ z ∈ trial_d.overlap i j, ∀ q : Fin 2,
      jetTrunc N (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z q) = 0) ∧
    ∀ i j, ∀ z ∈ trial_d.overlap i j,
      let τ₀ : ℂ := ft2HitTime i j z
      let v₀ : MPt := ft2RayDir i z
      let Q_i : ℂ → ℂ := fun s =>
        d_trial 0 (ft2RayPoint i z s) *
          ∑ b : Index, ∑ c : Index,
            ampTaylorCoeff
              (fun ε => generationTraceFreeSchouten (g_trial ε) (ft2RayPoint i z s) b c)
              (N + 1) * v₀ b * v₀ c
      trialActualDefectAtOrder N T_strict i j z 0 =
        ∫ u in (0 : ℝ)..1, (1 - (u : ℂ)) * τ₀ ^ 2 * Q_i ((u : ℂ) * τ₀) ∧
      trialActualDefectAtOrder N T_strict i j z 1 =
        k5Multiplier i j z * ∫ u in (0 : ℝ)..1, τ₀ * Q_i ((u : ℂ) * τ₀)

end ProjectiveTwistorEinsteinGerms.Cards

end
