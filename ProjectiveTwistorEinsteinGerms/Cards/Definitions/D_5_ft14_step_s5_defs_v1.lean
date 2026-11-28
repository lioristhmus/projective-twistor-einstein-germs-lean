module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model

/-!
# S-5 Core Contracts: Density/Schouten Cancellation & Optical Defect Cancellation (FT14)

Pure definition card (zero `C_*` imports) providing:
* `FT14StepS5DensitySpec` (with `lower : C1HomogeneousPartial` quantified universally,
  defeq by proof irrelevance to `C_5_poly_pderiv_hom`),
* `FT14StepS5OpticalSpec`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped NNReal Topology BigOperators

/-- **S-5 density & trace-free Schouten cancellation core contract**: given the S-4 corrected
stage `next` and trial stage `trial` with contact displacement `H` realizing `Δc`, produces
`(den_pre, d_pre)` extending `C_density` with zero value/gradient shift at `0` and vanishing
trace-free Schouten modulo `ε^(N + 2)` on `ball (0 : MPt) r_pt_n`. -/
def FT14StepS5DensitySpec : Prop :=
  ∀ {N : ℕ} (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (R_guard : ℝ≥0) (lower : C1HomogeneousPartial),
    P.liftCorrection = (appendixCGuardedC1Presentation P lower R_guard).liftCorrection →
    ∀ (C_density : MPt → JetAlgebra N) (d_t : ℂ → MPt → ℂ)
      (trial next : GenerationStage (N + 1))
      (H : K5Chart → K5Chart → P9Pt → ℂ)
      (Δc : (m : ℕ) → D5C (m + 2))
      (sch : (m : ℕ) → d5SymTF (m - 2))
      {e r_n r_pt_t r_dir_t ρ₀_t r_pt_n r_dir_n ρ₀_n : ℝ},
      0 < e → 1 < r_n → r_n < R_guard → r_pt_n ≤ r_pt_t →
      next.overlap = supplementTubeOverlap e r_n →
      (∀ i j, next.overlap i j ⊆ trial.overlap i j) →
      FT14LightStageGraphHyp P trial r_pt_t r_dir_t ρ₀_t →
      FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n →
      (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) (min r_dir_t r_dir_n),
        restriction N (next.graph i x q) = restriction N (trial.graph i x q)) →
      (∀ x ∈ ball (0 : MPt) r_pt_n,
        AnalyticAt ℂ (fun p : ℂ × MPt => d_t p.1 p.2) (0, x) ∧
        jetTrunc (N + 1) (fun ε => d_t ε x) = jetCoeffLift N (C_density x)) →
      (∀ᶠ x in 𝓝 (0 : MPt), residue N (C_density x) = 1) →
      let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false)) d_t
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
        jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b₁) = 0) →
      (∀ m, 2 ≤ m →
        (∀ a₁ b₁ : Index, ∀ v : MPt, MvPolynomial.eval v ((sch m).1 a₁ b₁) =
          ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
            generationTraceFreeSchouten (g_trial ε) (t • v) a₁ b₁) (m - 2)) (N + 1)) ∧
        d5SymbolD m (Submodule.Quotient.mk (sch m) : D5Q m) = 0) →
      (∀ m : ℕ, d5Obstruction (m + 2) (Δc m) = -(Submodule.Quotient.mk (sch (m + 2)) : D5Q (m + 2))) →
      (∀ i j, H i j ∈ k5CubicGauge (next.overlap j i)) →
      (∀ i j, ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
        next.point i j z d - trial.point i j z d =
          -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N) →
      (∀ i j, P.independent i j → ∀ w ∈ next.overlap j i,
        HasSum (fun m : ℕ => P.liftCorrection (m + 2) (Δc m) i j w) (H i j w)) →
      ∃ (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ),
        let before0 : GenerationStage (N + 1) := { next with density := den_pre }
        let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
        FT14LightStageDensityHyp before0 r_pt_n d_pre ∧
        (∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (den_pre x) = 1) ∧
        (∀ x ∈ ball (0 : MPt) r_pt_n, restriction N (den_pre x) = C_density x) ∧
        (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
          jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g_pre ε) x b c) = 0) ∧
        den_pre 0 = jetCoeffLift N (C_density 0) ∧
        ∀ v : MPt, generationJetDerivative (N + 1) den_pre 0 v =
          jetCoeffLift N (generationJetDerivative N C_density 0 v)

/-- **S-5 optical defect cancellation core contract**: whenever `(next, den_pre, d_pre)` has
vanishing trace-free Schouten modulo `ε^(N + 2)` on `ball (0 : MPt) r_pt_n`, any canonical
readout `K_base` admits a jointly analytic contact multiplier `c_pre` (`c_pre 0 = k5Multiplier`)
canceling `finiteSourceOpticalDefect` modulo `ε^(N + 2)` on every overlap. -/
def FT14StepS5OpticalSpec : Prop :=
  ∀ {N : ℕ} {P : GenerationPresentation} (next : GenerationStage (N + 1))
    {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n →
    let before0 : GenerationStage (N + 1) := { next with density := den_pre }
    let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
    FT14LightStageDensityHyp before0 r_pt_n d_pre →
    (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g_pre ε) x b c) = 0) →
    ∀ K_base : SourceStageReadout,
      FT14CanonicalReadoutData before0 r_pt_n r_dir_n ρ₀_n d_pre ft14LightConstBundle K_base →
      ∃ c_pre : ℂ → K5Chart → K5Chart → P9Pt → ℂ,
        (∀ i j, ∀ z ∈ next.overlap i j,
          AnalyticAt ℂ (fun v : ℂ × P9Pt => c_pre v.1 i j v.2) (0, z) ∧
          c_pre 0 i j z = k5Multiplier i j z) ∧
        let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := c_pre }
        let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
        ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
          jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
