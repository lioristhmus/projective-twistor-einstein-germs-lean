module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# Block I-A Card A5a: Uniform-in-Parameter Trial Readout, Potential, Record, and Optical Weight Analyticity (Section 5, Prop 5.9 / Option B-2, v1)

Pure statement card (zero `T_*` / `C_*` imports).
Given a stage-`N` family-uniform invariant `S_prev` and a stage-`(N+1)` Moser-normalized trial
graph family `trial` over `V` (with precompact `V' ⊆ closure V' ⊆ V` and `r_t < 3`), builds the
trial canonical readout `T_read`, stored Schouten polynomials `schouten`, and free records `record`
satisfying:
1. fiberwise `FT14CanonicalReadoutData` (which includes `IsSourceStageReadout` on `trial_d` with
   updated `cauchy`), order-`N` vanishing, symmetry, flat limit, `ft3TrialSchoutenReadout`,
   `d5SymbolD = 0`, and trial record readout on `V'`;
2. parameter-uniform optical potential growth `(L_pot, J_pot)` on `V'`;
3. parameter-uniform trial record factorial growth `(H_rec, D_rec)` on `V'`;
4. joint `(p, w)`-holomorphicity of `fixedOpticalWeight N a p (trial_filled p) P 3 m i j w` on
   `V' ×ˢ supplementTubeOverlap δ_t r_t j i` for every `m, i, j`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric MvPolynomial Set Filter
open scoped NNReal Topology BigOperators

def T_5_9_family_s4_uniform_sources_v1 : Prop :=
  ∀ {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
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
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
          jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial p ε) x a₁ b₁) = 0) ∧
        (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
          g_trial p q.1 q.2 a₁ b₁ = g_trial p q.1 q.2 b₁ a₁) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), g_trial p 0 x = FixedTangent.metric) ∧
        (∀ m, 2 ≤ m →
          ft3TrialSchoutenReadout N (g_trial p) m (schouten p m) ∧
          d5SymbolD m (Submodule.Quotient.mk (schouten p m) : D5Q m) = 0) ∧
        (∀ r a₁ j : ℕ,
          residuePlusComp r (record p (r + 2)).1 a₁ j =
            ampTaylorCoeff (fun ε => residuePlusComp r
              (germPlusRecord (generationEinsteinTrace (g_trial p ε) 0)
                (g_trial p ε) r) a₁ j) (N + 1) ∧
          residueMinusComp r (record p (r + 2)).2 a₁ j =
            ampTaylorCoeff (fun ε => residueMinusComp r
              (germMinusRecord (generationEinsteinTrace (g_trial p ε) 0)
                (g_trial p ε) r) a₁ j) (N + 1))) ∧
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
          (V' ×ˢ supplementTubeOverlap δ_t r_t j i))

end ProjectiveTwistorEinsteinGerms.Cards

end
