module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_trial_defect_class_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_trial_ray_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# Non-Circular Identification of the Actual Optical Defect Čech Class with `[P^{trial,∘}]` (Section 5, Theorem 5.5, v1)

Pure statement card (zero `T_*` / `C_*` / `S_*` imports).
Bundles the three non-circular Theorem 5.5 direct-identification results on a pre-correction trial
stage (ZERO `IsGenerationStep` or `opticalClass = [trialSchouten]` hypotheses):

1. **Direct Čech class identification and symbol correction**: on any pre-correction trial stage
   `(trial_d, d_trial, T_read)` with flat density `d_trial 0 = 1` on `ball 0 r_pt` and order-`N`
   Schouten vanishing inherited from the previous corrected stage, the weight-`m = n + 2` Čech
   1-cochain `r_m := trialActualDefectCochain N (strictTrialRebundle trial_d T_read) m` extracted
   purely from `finiteSourceOpticalDefect` agrees identically on every overlap `p1p1Overlap R s t`
   with `wDelta (wTrialPrimitive (ft3TrialSchoutenOf N g_trial m).1) s t`, lies in
   `wKernelCocycles R m`, satisfies `E [r_m] = Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m)`
   and `d5SymbolD m (E [r_m]) = 0` under every connecting isomorphism `E`, feeds directly into
   `T_5_symbol_correction`, and satisfies local scalar-lift independence via
   `T_5_weighted_lift_comparison`.
2. **Conformal trial-density lift independence**: perturbing `d_trial` at order `ε^(N + 1)` by any
   analytic scalar `f` on `ball 0 r_pt` shifts `ft3TrialSchoutenOf` by `d5Hess0 f_{n+2}`, leaving
   both the Čech cohomology class (`WSameClass`) and the quotient class in `D5Q (n + 2)` invariant.
3. **Block I-A integration (`T_5_9_family_s4_uniform_sources_v1`)**: on the actual family-uniform
   trial stage constructed in Block I-A, `HasNonCircularTrialOpticalClass r_t (trial_d p) (T_read p)`
   holds for every `p ∈ V'`, identifying `(trial_filled p).opticalClass m` non-circularly with
   `E [r_m]`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter Set
open scoped Topology BigOperators

def T_5_5_actual_defect_to_schouten_class_v1 : Prop :=
  -- (1) Non-circular direct Čech class identification, symbol correction, and lift independence
  (∀ {N : ℕ} {P : GenerationPresentation} (trial_d : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ R : ℝ} (d_trial : ℂ → MPt → ℂ) (T_read : SourceStageReadout),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P trial_d r_pt r_dir ρ₀ →
    (∀ i j m, trial_d.logCoeff i j m ∈ k5CubicGauge (trial_d.overlap j i)) →
    FT14LightStageDensityHyp trial_d r_pt d_trial →
    (∀ x ∈ Metric.ball (0 : MPt) r_pt, d_trial 0 x = 1) →
    FT14CanonicalReadoutData trial_d r_pt r_dir ρ₀ d_trial ft14LightConstBundle T_read →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T_read.lift.rawMetric ε) x b c) = 0) →
    1 < R →
    (∃ δ : ℝ, 0 < δ ∧ ∀ i : K5Chart, k5Tube δ R ⊆ trial_d.chart i) →
    let T_strict := strictTrialRebundle trial_d T_read
    let g_trial := T_read.lift.rawMetric
    HasNonCircularTrialOpticalClass R trial_d T_read ∧
    ∀ n : ℕ,
      let m := n + 2
      let r_m := trialActualDefectCochain N T_strict m
      let A_m : d5SymTF n := ft3TrialSchoutenOf N g_trial m
      (∀ s t : P1P1Chart, ∀ p ∈ p1p1Overlap R s t,
        r_m s t p = wDelta (wTrialPrimitive A_m.1) s t p) ∧
      ∃ (hr : WKernelZ1 R m r_m) (E : WWeightedH1 R m ≃ₗ[ℂ] D5Q m),
        let cls : D5Q m := E (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R m))
        (∀ (r : wKernelCocycles R m) (A : d5SymTF n) (u : WChart0),
          WConnects R m r A.1 u → E (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) ∧
        WConnects R m r_m A_m.1 (wTrialPrimitive A_m.1) ∧
        cls = Submodule.Quotient.mk A_m ∧
        d5SymbolD m cls = 0 ∧
        (∀ Z : D5W m,
          d5Obstruction m (-d5L m cls + d5Iota m Z) = -cls ∧
          d5Record m (-d5L m cls + d5Iota m Z) = Z ∧
          (∀ c : D5C m, d5Obstruction m c = -cls → d5Record m c = Z →
            c = -d5L m cls + d5Iota m Z) ∧
          ∀ v : D5C m,
            -d5L m (cls + d5Obstruction m v) + d5Iota m (Z - d5Record m v) =
              (-d5L m cls + d5Iota m Z) - v) ∧
        (∀ (r' : WChart1) (v' : WChart0) (A' : d5SymTF n),
          WConnects R m r' A'.1 v' →
          (WSameClass R m r_m r' ↔ (Submodule.Quotient.mk A' : D5Q m) = cls))) ∧
  -- (2) Conformal trial-density lift independence at order `ε^(N + 1)`
  (∀ {N : ℕ} {P : GenerationPresentation} (trial_d : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ R : ℝ} (d₁ : ℂ → MPt → ℂ) (f : MPt → ℂ)
    (T₁ T₂ : SourceStageReadout) (den₂ : MPt → JetAlgebra (N + 1)),
    let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * f x
    let trial₂ : GenerationStage (N + 1) := { trial_d with density := den₂ }
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P trial_d r_pt r_dir ρ₀ →
    (∀ i j m, trial_d.logCoeff i j m ∈ k5CubicGauge (trial_d.overlap j i)) →
    FT14LightStageDensityHyp trial_d r_pt d₁ →
    (∀ x ∈ Metric.ball (0 : MPt) r_pt, d₁ 0 x = 1) →
    (∀ x ∈ Metric.ball (0 : MPt) r_pt, AnalyticAt ℂ f x) →
    FT14LightStageDensityHyp trial₂ r_pt d₂ →
    FT14CanonicalReadoutData trial_d r_pt r_dir ρ₀ d₁ ft14LightConstBundle T₁ →
    FT14CanonicalReadoutData trial₂ r_pt r_dir ρ₀ d₂ ft14LightConstBundle T₂ →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T₁.lift.rawMetric ε) x b c) = 0) →
    1 < R →
    (∃ δ : ℝ, 0 < δ ∧ ∀ i : K5Chart, k5Tube δ R ⊆ trial_d.chart i) →
    HasNonCircularTrialOpticalClass R trial_d T₁ ∧
    HasNonCircularTrialOpticalClass R trial₂ T₂ ∧
    ∀ n : ℕ,
      let m := n + 2
      let r₁ := trialActualDefectCochain N (strictTrialRebundle trial_d T₁) m
      let r₂ := trialActualDefectCochain N (strictTrialRebundle trial₂ T₂) m
      WSameClass R m r₁ r₂ ∧
      (Submodule.Quotient.mk (ft3TrialSchoutenOf N T₂.lift.rawMetric m) : D5Q m) =
        Submodule.Quotient.mk (ft3TrialSchoutenOf N T₁.lift.rawMetric m)) ∧
  -- (3) Block I-A integration (`T_5_9_family_s4_uniform_sources_v1` trial stage)
  (∀ {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {trial : GenerationParam k → GenerationStage (N + 1)},
    IsP59RepairPresentation P →
    IsGenerationInput a →
    IsOpen V' → IsCompact (closure V') → closure V' ⊆ V →
    IsFamilyUniformStageData P a V δ R rPt rDir η S_prev →
    IsFamilyUniformGraphData P V δ_t r_t r_pt_t r_dir_t ρ₀_t trial →
    r_t < (3 : ℝ) → r_pt_t ≤ rPt →
    (∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) r_pt_t, ∀ i : K5Chart,
      ∀ q ∈ Metric.ball (0 : K5Dir) r_dir_t,
        restriction N ((trial p).graph i x q) = (S_prev p).1.graph i x q) →
    let trial_d : GenerationParam k → GenerationStage (N + 1) := fun p =>
      { trial p with density := fun x => jetCoeffLift N ((S_prev p).1.density x) }
    let d_trial : GenerationParam k → ℂ → MPt → ℂ := fun p => ft4LiftedDensity (S_prev p).1
    let g_trial : GenerationParam k → ℂ → MetricField := fun p =>
      ft5RawOfAux (fun e => ft4GraphLift (trial p).graph e (false, false)) (d_trial p)
    let schouten : GenerationParam k → (m : ℕ) → d5SymTF (m - 2) := fun p =>
      ft3TrialSchoutenOf N (g_trial p)
    let record : GenerationParam k → (m : ℕ) → D5W m := fun p m =>
      trialCoefficientRecord (g_trial p) (N + 1) (m - 2)
    let trial_filled : GenerationParam k → GenerationStage (N + 1) := fun p =>
      { trial_d p with
        trialSchouten := schouten p
        opticalClass := fun m => Submodule.Quotient.mk (schouten p m)
        trialRecord := record p }
    ∃ (T_read : GenerationParam k → SourceStageReadout) (L_pot J_pot H_rec D_rec : ℝ),
      0 ≤ L_pot ∧ 0 ≤ J_pot ∧ 0 ≤ H_rec ∧ 0 ≤ D_rec ∧
      (∀ p ∈ V',
        FT14CanonicalReadoutData (trial_d p) r_pt_t r_dir_t ρ₀_t (d_trial p)
          ft14LightConstBundle (T_read p) ∧
        HasNonCircularTrialOpticalClass r_t (trial_d p) (T_read p) ∧
        ∀ n : ℕ,
          let m := n + 2
          let r_m := trialActualDefectCochain N (strictTrialRebundle (trial_d p) (T_read p)) m
          ∃ hr : WKernelZ1 r_t m r_m,
            ∀ E : WWeightedH1 r_t m ≃ₗ[ℂ] D5Q m,
              (∀ (r : wKernelCocycles r_t m) (A : d5SymTF n) (u : WChart0),
                WConnects r_t m r A.1 u → E (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) →
              E (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles r_t m)) =
                (trial_filled p).opticalClass m ∧
              d5SymbolD m (E (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles r_t m))) = 0) ∧
      (∀ p ∈ V', ∀ m : ℕ, ∃ h : d5SymTF (m + 2),
        d5Obstruction (m + 2) (Submodule.Quotient.mk h) = (trial_filled p).opticalClass (m + 2) ∧
        ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j,
          ‖MvPolynomial.eval x (h.1 i j)‖ ≤ L_pot * J_pot ^ m) ∧
      (∀ p ∈ V', ∀ m i j : ℕ,
        ‖residuePlusComp m ((trial_filled p).trialRecord (m + 2)).1 i j‖ ≤
          (m.factorial : ℝ) * H_rec * D_rec ^ m ∧
        ‖residueMinusComp m ((trial_filled p).trialRecord (m + 2)).2 i j‖ ≤
          (m.factorial : ℝ) * H_rec * D_rec ^ m) ∧
      (∀ (m : ℕ) (i j : K5Chart),
        DifferentiableOn ℂ
          (fun v : GenerationParam k × P9Pt =>
            fixedOpticalWeight N a v.1 (trial_filled v.1) P 3 m i j v.2)
          (V' ×ˢ supplementTubeOverlap δ_t r_t j i)))

end ProjectiveTwistorEinsteinGerms.Cards

end
