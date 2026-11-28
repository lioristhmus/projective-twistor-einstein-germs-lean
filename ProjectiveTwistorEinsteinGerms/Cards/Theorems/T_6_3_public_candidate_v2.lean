module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_fixed_rule_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_trial_defect_class_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_trial_ray_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# Final Unified Public Candidate v2 (`T_6_3_public_candidate_v2`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports only pure definition cards).

Upgrades `T_6_3_public_candidate_v1` on ONE single fixed admissible presentation `P`
(`IsP59RepairPresentation P`) and ONE single `(E, F)` pair chosen *prior to* `(Tc, Tb, Tin, W)`
against `release/paper-v1.1/manuscript.md` (`paper-v1.1`, commit `a263eb1a61119465a932b333b7efd6197d31485e`,
SHA-256 `4656ea43e242db566847247a8a189417760055f0a0dd7f3efa2f71e8f3e4f379`) with two manuscript-alignment
closures on that exact same `(P, a, E, F, W, B)`:

1. **Non-circular Theorem 5.5 on EVERY actual Proposition 5.9 execution stage (`I-3d`)**:
   `HasNonCircularSec5TrialStages P a E` holds directly on the same `E` used in Proposition 5.9 and
   Theorem 6.3, proving for every `p ∈ a.base` and every `N : ℕ` that `(E.trial N p, E.trialReadout N p)`
   satisfies all nine Theorem 5.5 applicability hypotheses and `HasNonCircularTrialOpticalClass`, that
   the non-circular Čech class `E_iso([r_m])` extracted purely from `finiteSourceOpticalDefect` equals
   `(E.stage (N + 1) p).opticalClass m` (with `d5SymbolD m = 0`), and that substituting `E_iso([r_m])`
   directly into the step-`N` correction series yields the exact `HasSum` formula for
   `(E.stage (N + 1) p).logCoeff i j (N + 1) z - (E.trial N p).logCoeff i j (N + 1) z`.
2. **Analytic-side `B` six-component normal prolongation & direct finite-vs-analytic `(F, B)` comparison**:
   On the exact same `(P, a, E, F, W, B)` and a common marked ball, proves:
   - exact `HasSameAuxiliaryWholeSectionAt`, `selectedAuxiliaryTractor = normalProlongationI`,
     `normalProlongationLambda = ε * a.label p`, `normalTraceFreeHessianSchouten = 0`, inverse scale
     change `trI (ε * a.label p)`, 4-component gradient linked to `B.Y(.cauchy i 1)`, uniform joint
     analyticity, `ε = 1` convergence, and eq. (42) geometric Cauchy tail on the analytic side `B`;
   - direct modulo-`ε^(N+1)` agreement of physical metrics, auxiliary metrics, all six components of
     `normalProlongationI` and `selectedAuxiliaryTractor`, slot-by-slot prolongation fields
     (`σ`, `normalGradient`, `normalProlongationRho`, `normalProlongationLambda`), uniform
     retained-family eq. (42) Cauchy tail from the finite six-component jets `I_F` to `I_B p 1`,
     and ray-atlas rank-6 bundle & Cauchy storage comparison.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- Final unified public candidate v2 combining all clauses of `T_6_3_public_candidate_v1` with
`HasNonCircularSec5TrialStages P a E` (`I-3d`) and analytic-side / direct finite-vs-analytic
six-component normal tractor section comparison (`T_6_3_analytic_six_component_comparison_v1`) on
the exact same fixed `(P, a, E, F, W, B)` tuple. -/
def T_6_3_public_candidate_v2 : Prop :=
  -- Clause (1): Eq. (37) contact Poisson bracket normal-ideal filtration (L1164–1165)
  (∀ (U : Set P9Pt), IsOpen U → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ∀ f g : P9Pt → ℂ, f ∈ k5Ideal U a → g ∈ k5Ideal U b →
      p9Bracket f g ∈ k5Ideal U (a + b - 1)) ∧
  -- Single fixed admissible presentation `P` shared across Clauses (2), (3), (4), and (5)
  ∃ P : GenerationPresentation,
    IsP59RepairPresentation P ∧
    -- Clause (2): Filtration preservation of `P.liftCorrection` and tube-cocycle `P.repair` (L1168, L1174)
    ((∀ (m : ℕ), 2 ≤ m → ∀ (h : D5C m) (i j : K5Chart) (U : Set P9Pt),
        IsOpen U → AnalyticOnNhd ℂ (P.liftCorrection m h i j) U →
        P.liftCorrection m h i j ∈ k5Ideal U (m + 1)) ∧
     ∀ {r s R₀ δ : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ →
       ∃ δ'' : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧
         ∀ {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
         ∀ (d : ℕ) (r₁ r₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
           (∀ i j k, DifferentiableOn ℂ (r₁ i j k) (ft13TripleTube δ R₀ i j k)) →
           (∀ i j k, DifferentiableOn ℂ (r₂ i j k) (ft13TripleTube δ R₀ i j k)) →
           (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₁ i j k w‖ ≤ M₁) →
           (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₂ i j k w‖ ≤ M₂) →
           ft13IsK5CocycleOn δ R₀ r₁ → ft13IsK5CocycleOn δ R₀ r₂ →
           (∀ i j k, (fun z => r₁ i j k z - r₂ i j k z) ∈
             k5Ideal (ft13TripleTube δ R₀ i j k) (d + 1)) →
           ∀ i j, (fun z => P.repair r₁ i j z - P.repair r₂ i j z) ∈
             k5Ideal (ft13OverlapTube δ'' r j i) (d + 1)) ∧
    -- Clause (3): Single-tuple `(P, a, E, F)` unified execution, non-circular Theorem 5.5 (`I-3d`),
    -- finite & analytic 6-component prolongation, direct `(F, B)` 6-component comparison,
    -- radial spin-frame binding, Prop 6.1-B, Prop 6.2-B, and Theorem 6.3 comparison/convergence
    ((∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
        ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
          HasFamilyUniformSec5TranscriptV3 P a F.nearby E ∧
          HasFixedRuleSec5Transcript P a E ∧
          HasNonCircularSec5TrialStages P a E ∧
          IsFullFiniteSourceNormalizationV2 P a E F ∧
          HasFiniteSixComponentSectionProlongation P a E F ∧
          (∀ N p, p ∈ F.nearby →
            ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
              IsFinitePhysicalRayTransport P (a.label p) (E.stage N p) (F.domain N p) L A
                (E.readout N p) →
              ∀ᶠ ε in 𝓝 (0 : ℂ),
                ∃ (rSpin : ℝ) (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix),
                  0 < rSpin ∧ rSpin ≤ A.chartRadius ∧
                  IsInitializedRadialSpinFrameOn (L.metric ε) rSpin (A.frame ε) Sp Sm ∧
                  ∀ r : ℝ, 0 < r → r ≤ rSpin →
                    RayTupleEqOnDomain r
                      (generationRayTupleWithFrame P (ε * a.label p) (L.metric ε)
                        (spinInducedFrame (L.metric ε) Sp Sm) (A.geodesic ε) (A.parallelTractor ε)
                        r A.timeRadius)
                      (generationRayTupleWithFrame P (ε * a.label p) (L.metric ε)
                        (A.frame ε) (A.geodesic ε) (A.parallelTractor ε)
                        r A.timeRadius)) ∧
          ∀ (Tc Tb Tin : ℝ), 1 < Tc → Tc < Tb → Tb < Tin →
            (∃ W : CartanGenerationWitness k, IsProp61AnalyticWitness P a Tb Tin W) ∧
            ∀ (W : CartanGenerationWitness k), IsProp61AnalyticWitness P a Tb Tin W →
              (∀ K : Set (GenerationParam k), IsCompact K → K ⊆ a.base →
                ∃ (Ω : Set (GenerationParam k × ℂ)) (rSpin : ℝ)
                  (Sp Sm : (GenerationParam k × ℂ) × Point → SpinConnectionAlgebra.SpinMatrix),
                  IsOpen Ω ∧ K ×ˢ Metric.closedBall (0 : ℂ) Tb ⊆ Ω ∧
                  Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin ∧
                  0 < rSpin ∧ rSpin ≤ W.chartRadius ∧
                  (∀ i j, AnalyticOnNhd ℂ (fun v => Sp v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧
                  (∀ i j, AnalyticOnNhd ℂ (fun v => Sm v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧
                  ∀ p ε, (p, ε) ∈ Ω →
                    IsInitializedRadialSpinFrameOn (W.metric p ε) rSpin (W.frame p ε)
                      (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)) ∧
                    ∀ r : ℝ, 0 < r → r ≤ rSpin →
                      RayTupleEqOnDomain r
                        (generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε)
                          (spinInducedFrame (W.metric p ε)
                            (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)))
                          (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)
                        (generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε)
                          (W.frame p ε) (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)) ∧
              ∃ (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
                B.Tc = Tc ∧
                IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc ∧
                FNCUniformFreshOpticsShrinkable P W B ℓMax K ∧
                StoredTupleAgreementStrictV2 a F B ∧
                let χ_B : GenerationParam k → ℂ → MPt → MPt := fun p ε => storedEval (B.Y p ε) true
                let σ_B : GenerationParam k → ℂ → MPt → ℂ := fun p ε => B.Y p ε (.density false)
                let g_aux_B : GenerationParam k → ℂ → MetricField :=
                  fun p ε => generationAuxMetric (B.Y p ε) (W.metric p ε)
                let I_B : GenerationParam k → ℂ → MPt → Fin 6 → ℂ :=
                  fun p ε => normalProlongationI (g_aux_B p ε) (σ_B p ε)
                -- Analytic side `B` 6-component normal prolongation, uniform analyticity, and `ε = 1` tail
                ((∀ p ∈ B.nearby, ∃ rB : ℝ, 0 < rB ∧ rB ≤ B.D.pointRadius ∧
                    (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
                      σ_B p ε 0 = 1 ∧
                      (∀ x ∈ Metric.ball (0 : MPt) rB,
                        HasSameAuxiliaryWholeSectionAt (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x ∧
                        (∀ q : Fin 6,
                          selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x q =
                            I_B p ε x q) ∧
                        trMu (I_B p ε x) = normalGradient (g_aux_B p ε) (σ_B p ε) x ∧
                        (∀ v : MPt, metricPair (g_aux_B p ε x) v (trMu (I_B p ε x)) = fderiv ℂ (σ_B p ε) x v) ∧
                        normalProlongationLambda (g_aux_B p ε) (σ_B p ε) x = ε * a.label p ∧
                        (∀ a₁ b₁ : Index,
                          normalTraceFreeHessianSchouten (g_aux_B p ε) (σ_B p ε) x a₁ b₁ = 0) ∧
                        normalTractorScaleChange (g_aux_B p ε) (fun y => (σ_B p ε y)⁻¹) x (I_B p ε x) =
                          trI (ε * a.label p)) ∧
                      (∀ (i : K5Chart) (z : P9Pt) (x_ray : ℂ → MPt),
                        x_ray 0 ∈ Metric.ball (0 : MPt) rB →
                        DifferentiableAt ℂ x_ray 0 →
                        (fun q => B.Y p ε (.cauchy i q) z) = opticalCauchyJet (σ_B p ε ∘ x_ray) 0 →
                        B.Y p ε (.cauchy i 0) z = σ_B p ε (x_ray 0) ∧
                        B.Y p ε (.cauchy i 1) z =
                          metricPair (g_aux_B p ε (x_ray 0)) (deriv x_ray 0) (trMu (I_B p ε (x_ray 0))))) ∧
                    ∀ x ∈ Metric.ball (0 : MPt) rB, ∀ q : Fin 6,
                      AnalyticOnNhd ℂ (fun ε => I_B p ε x q) (Metric.closedBall (0 : ℂ) B.Tc) ∧
                      HasSum (ampTaylorCoeff (fun ε => I_B p ε x q)) (I_B p 1 x q)) ∧
                  ∃ (U_B : Set (GenerationParam k)) (rUnif M_I : ℝ),
                    IsOpen U_B ∧ a.retained ⊆ U_B ∧ U_B ⊆ B.nearby ∧
                    0 < rUnif ∧ rUnif ≤ B.D.pointRadius ∧ 0 ≤ M_I ∧
                    (∀ q : Fin 6, AnalyticOnNhd ℂ
                      (fun v : GenerationParam k × ℂ × MPt => I_B v.1 v.2.1 v.2.2 q)
                      (U_B ×ˢ (Metric.closedBall (0 : ℂ) B.Tc ×ˢ Metric.ball (0 : MPt) rUnif))) ∧
                    (∀ p ∈ U_B, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x ∈ Metric.ball (0 : MPt) rUnif,
                      HasSameAuxiliaryWholeSectionAt (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x ∧
                      (∀ q : Fin 6,
                        selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x q =
                          I_B p ε x q) ∧
                      normalProlongationLambda (g_aux_B p ε) (σ_B p ε) x = ε * a.label p) ∧
                    (∀ p ∈ a.retained, ∀ ε : ℂ, ‖ε‖ = B.Tc → ∀ x ∈ Metric.ball (0 : MPt) rUnif, ∀ q : Fin 6,
                      ‖I_B p ε x q‖ ≤ M_I) ∧
                    (∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc →
                      ∀ p ∈ a.retained, ∀ x ∈ Metric.ball (0 : MPt) rUnif, ∀ q : Fin 6,
                        HasSum (ampTaylorCoeff (fun ε => I_B p ε x q)) (I_B p 1 x q) ∧
                        ∀ N : ℕ,
                          ‖I_B p 1 x q - polynomialValueAtOne N (jetTrunc N (fun ε => I_B p ε x q))‖ ≤
                            M_I * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹))) ∧
                -- Direct finite-vs-analytic 6-component section comparison on this exact `(F, B)`
                (∀ p ∈ storedJetComparisonBase F B, ∀ N : ℕ,
                  ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
                    (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
                    IsFiniteSixComponentProlongationWitness P a E F N p L A normalized' Y →
                    let χ_F : ℂ → MPt → MPt := fun ε => storedEval (Y ε) true
                    let σ_F : ℂ → MPt → ℂ := fun ε => Y ε (.density false)
                    let g_aux_F : ℂ → MetricField := fun ε => generationAuxMetric (Y ε) (L.metric ε)
                    let I_F : ℂ → MPt → Fin 6 → ℂ := fun ε => normalProlongationI (g_aux_F ε) (σ_F ε)
                    ∃ rCommon : ℝ, 0 < rCommon ∧
                      rCommon ≤ (F.domain N p).pointRadius ∧ rCommon ≤ B.D.pointRadius ∧
                      ∀ x ∈ Metric.ball (0 : MPt) rCommon,
                        (∀ a₁ b₁ : Index,
                          jetTrunc N (fun ε => L.metric ε x a₁ b₁) =
                            jetTrunc N (fun ε => W.metric p ε x a₁ b₁) ∧
                          jetTrunc N (fun ε => g_aux_F ε x a₁ b₁) =
                            jetTrunc N (fun ε => g_aux_B p ε x a₁ b₁)) ∧
                        (∀ q : Fin 6,
                          jetTrunc N (fun ε => I_F ε x q) = jetTrunc N (fun ε => I_B p ε x q) ∧
                          jetTrunc N (fun ε =>
                            selectedAuxiliaryTractor (χ_F ε) (L.metric ε) (σ_F ε) (ε * a.label p) x q) =
                            jetTrunc N (fun ε =>
                              selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x q) ∧
                          jetTrunc N (fun ε => I_F ε x q) =
                            jetTrunc N (fun ε =>
                              selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x q)) ∧
                        (jetTrunc N (fun ε => σ_F ε x) = jetTrunc N (fun ε => σ_B p ε x) ∧
                         F.X N p (.density false) x = jetTrunc N (fun ε => σ_B p ε x) ∧
                         (∀ a₁ : Index,
                           jetTrunc N (fun ε => normalGradient (g_aux_F ε) (σ_F ε) x a₁) =
                             jetTrunc N (fun ε => normalGradient (g_aux_B p ε) (σ_B p ε) x a₁)) ∧
                         jetTrunc N (fun ε => normalProlongationRho (g_aux_F ε) (σ_F ε) x) =
                           jetTrunc N (fun ε => normalProlongationRho (g_aux_B p ε) (σ_B p ε) x) ∧
                         jetTrunc N (fun ε => normalProlongationLambda (g_aux_F ε) (σ_F ε) x) =
                           jetTrunc N (fun ε => normalProlongationLambda (g_aux_B p ε) (σ_B p ε) x)) ∧
                        (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
                          HasSameAuxiliaryWholeSectionAt (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a.label p) x) ∧
                        (∀ q : Fin 6,
                          HasSum (ampTaylorCoeff (fun ε => I_B p ε x q)) (I_B p 1 x q) ∧
                          ∀ M : ℝ, (∀ ε : ℂ, ‖ε‖ = B.Tc → ‖I_B p ε x q‖ ≤ M) →
                            ∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc →
                              ‖I_B p 1 x q - polynomialValueAtOne N (jetTrunc N (fun ε => I_F ε x q))‖ ≤
                                M * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹))) ∧
                (∃ (rUnif M_I : ℝ), 0 < rUnif ∧ rUnif ≤ B.D.pointRadius ∧ 0 ≤ M_I ∧
                  (∀ p ∈ a.retained, ∀ ε : ℂ, ‖ε‖ = B.Tc → ∀ x ∈ Metric.ball (0 : MPt) rUnif, ∀ q : Fin 6,
                    ‖I_B p ε x q‖ ≤ M_I) ∧
                  ∀ p ∈ a.retained, ∀ N : ℕ,
                    ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
                      (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
                      IsFiniteSixComponentProlongationWitness P a E F N p L A normalized' Y →
                      ∃ rN : ℝ, 0 < rN ∧ rN ≤ rUnif ∧ rN ≤ (F.domain N p).pointRadius ∧
                        ∀ x ∈ Metric.ball (0 : MPt) rN, ∀ q : Fin 6,
                          jetTrunc N (fun ε =>
                            normalProlongationI (generationAuxMetric (Y ε) (L.metric ε)) (Y ε (.density false)) x q) =
                            jetTrunc N (fun ε => I_B p ε x q) ∧
                          ∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc →
                            ‖I_B p 1 x q -
                                polynomialValueAtOne N (jetTrunc N (fun ε =>
                                  normalProlongationI (generationAuxMetric (Y ε) (L.metric ε))
                                    (Y ε (.density false)) x q))‖ ≤
                              M_I * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)) ∧
                (∀ p ∈ storedJetComparisonBase F B, ∀ N : ℕ,
                  ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
                    (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
                    IsFiniteSixComponentProlongationWitness P a E F N p L A normalized' Y →
                    (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
                      match normalized' ε, B.ray p ε with
                      | (_, _, _, _, _, _, _, H_F, I_F_ray, Y_F_ray, _),
                        (_, _, _, _, _, _, _, H_B, I_B_ray, Y_B_ray, _) =>
                        ∀ i, ∀ z ∈ (F.domain N p).chart i ∩ B.D.chart i,
                          I_F_ray i z = I_B_ray i z ∧
                          Y_F_ray i z = Y_B_ray i z ∧
                          bundleForm (H_F i z) (I_F_ray i z) (I_F_ray i z) =
                            bundleForm (H_B i z) (I_B_ray i z) (I_B_ray i z) ∧
                          bundleForm (H_F i z) (I_F_ray i z) (Y_F_ray i z) =
                            bundleForm (H_B i z) (I_B_ray i z) (Y_B_ray i z) ∧
                          bundleForm (H_F i z) (Y_F_ray i z) (Y_F_ray i z) =
                            bundleForm (H_B i z) (Y_B_ray i z) (Y_B_ray i z)) ∧
                    ∀ i (q : Fin 2), ∃ V : Set (GenerationParam k × P9Pt),
                      IsOpen V ∧ storedJetComparisonBase F B ×ˢ StoredSkyCore (.cauchy i q) ⊆ V ∧
                      V ⊆ storedJetComparisonDomain F B N (.cauchy i q) ∧
                      ∀ v ∈ V,
                        F.X N v.1 (.cauchy i q) v.2 = jetTrunc N (fun ε => B.Y v.1 ε (.cauchy i q) v.2))) ∧
     (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
        let a₀ := singleGenerationInput Λ a
        ∃ (E : Sec5ExecutionTranscript 0) (F : FiniteGenerationNormalization 0),
          HasFamilyUniformSec5TranscriptV3 P a₀ F.nearby E ∧
          HasFixedRuleSec5Transcript P a₀ E ∧
          HasNonCircularSec5TrialStages P a₀ E ∧
          IsFullFiniteSourceNormalizationV2 P a₀ E F ∧
          HasFiniteSixComponentSectionProlongation P a₀ E F ∧
          (∀ N p, p ∈ F.nearby →
            ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
              IsFinitePhysicalRayTransport P (a₀.label p) (E.stage N p) (F.domain N p) L A
                (E.readout N p) →
              ∀ᶠ ε in 𝓝 (0 : ℂ),
                ∃ (rSpin : ℝ) (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix),
                  0 < rSpin ∧ rSpin ≤ A.chartRadius ∧
                  IsInitializedRadialSpinFrameOn (L.metric ε) rSpin (A.frame ε) Sp Sm ∧
                  ∀ r : ℝ, 0 < r → r ≤ rSpin →
                    RayTupleEqOnDomain r
                      (generationRayTupleWithFrame P (ε * a₀.label p) (L.metric ε)
                        (spinInducedFrame (L.metric ε) Sp Sm) (A.geodesic ε) (A.parallelTractor ε)
                        r A.timeRadius)
                      (generationRayTupleWithFrame P (ε * a₀.label p) (L.metric ε)
                        (A.frame ε) (A.geodesic ε) (A.parallelTractor ε)
                        r A.timeRadius)) ∧
          ∀ (Tc Tb Tin : ℝ), 1 < Tc → Tc < Tb → Tb < Tin →
            (∃ W : CartanGenerationWitness 0, IsProp61AnalyticWitness P a₀ Tb Tin W) ∧
            ∀ (W : CartanGenerationWitness 0), IsProp61AnalyticWitness P a₀ Tb Tin W →
              (∀ K : Set (GenerationParam 0), IsCompact K → K ⊆ a₀.base →
                ∃ (Ω : Set (GenerationParam 0 × ℂ)) (rSpin : ℝ)
                  (Sp Sm : (GenerationParam 0 × ℂ) × Point → SpinConnectionAlgebra.SpinMatrix),
                  IsOpen Ω ∧ K ×ˢ Metric.closedBall (0 : ℂ) Tb ⊆ Ω ∧
                  Ω ⊆ a₀.base ×ˢ Metric.ball (0 : ℂ) Tin ∧
                  0 < rSpin ∧ rSpin ≤ W.chartRadius ∧
                  (∀ i j, AnalyticOnNhd ℂ (fun v => Sp v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧
                  (∀ i j, AnalyticOnNhd ℂ (fun v => Sm v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧
                  ∀ p ε, (p, ε) ∈ Ω →
                    IsInitializedRadialSpinFrameOn (W.metric p ε) rSpin (W.frame p ε)
                      (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)) ∧
                    ∀ r : ℝ, 0 < r → r ≤ rSpin →
                      RayTupleEqOnDomain r
                        (generationRayTupleWithFrame P (ε * a₀.label p) (W.metric p ε)
                          (spinInducedFrame (W.metric p ε)
                            (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)))
                          (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)
                        (generationRayTupleWithFrame P (ε * a₀.label p) (W.metric p ε)
                          (W.frame p ε) (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)) ∧
              ∃ (B : AnalyticGenerationNormalization 0) (ℓ ℓMax K Cc : ℝ),
                B.Tc = Tc ∧
                IsUniformAnalyticNormalization P a₀ W B ℓ ℓMax K Cc ∧
                FNCUniformFreshOpticsShrinkable P W B ℓMax K ∧
                StoredTupleAgreementStrictV2 a₀ F B ∧
                let χ_B : GenerationParam 0 → ℂ → MPt → MPt := fun p ε => storedEval (B.Y p ε) true
                let σ_B : GenerationParam 0 → ℂ → MPt → ℂ := fun p ε => B.Y p ε (.density false)
                let g_aux_B : GenerationParam 0 → ℂ → MetricField :=
                  fun p ε => generationAuxMetric (B.Y p ε) (W.metric p ε)
                let I_B : GenerationParam 0 → ℂ → MPt → Fin 6 → ℂ :=
                  fun p ε => normalProlongationI (g_aux_B p ε) (σ_B p ε)
                ((∀ p ∈ B.nearby, ∃ rB : ℝ, 0 < rB ∧ rB ≤ B.D.pointRadius ∧
                    (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
                      σ_B p ε 0 = 1 ∧
                      (∀ x ∈ Metric.ball (0 : MPt) rB,
                        HasSameAuxiliaryWholeSectionAt (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a₀.label p) x ∧
                        (∀ q : Fin 6,
                          selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a₀.label p) x q =
                            I_B p ε x q) ∧
                        trMu (I_B p ε x) = normalGradient (g_aux_B p ε) (σ_B p ε) x ∧
                        (∀ v : MPt, metricPair (g_aux_B p ε x) v (trMu (I_B p ε x)) = fderiv ℂ (σ_B p ε) x v) ∧
                        normalProlongationLambda (g_aux_B p ε) (σ_B p ε) x = ε * a₀.label p ∧
                        (∀ a₁ b₁ : Index,
                          normalTraceFreeHessianSchouten (g_aux_B p ε) (σ_B p ε) x a₁ b₁ = 0) ∧
                        normalTractorScaleChange (g_aux_B p ε) (fun y => (σ_B p ε y)⁻¹) x (I_B p ε x) =
                          trI (ε * a₀.label p)) ∧
                      (∀ (i : K5Chart) (z : P9Pt) (x_ray : ℂ → MPt),
                        x_ray 0 ∈ Metric.ball (0 : MPt) rB →
                        DifferentiableAt ℂ x_ray 0 →
                        (fun q => B.Y p ε (.cauchy i q) z) = opticalCauchyJet (σ_B p ε ∘ x_ray) 0 →
                        B.Y p ε (.cauchy i 0) z = σ_B p ε (x_ray 0) ∧
                        B.Y p ε (.cauchy i 1) z =
                          metricPair (g_aux_B p ε (x_ray 0)) (deriv x_ray 0) (trMu (I_B p ε (x_ray 0))))) ∧
                    ∀ x ∈ Metric.ball (0 : MPt) rB, ∀ q : Fin 6,
                      AnalyticOnNhd ℂ (fun ε => I_B p ε x q) (Metric.closedBall (0 : ℂ) B.Tc) ∧
                      HasSum (ampTaylorCoeff (fun ε => I_B p ε x q)) (I_B p 1 x q)) ∧
                  ∃ (U_B : Set (GenerationParam 0)) (rUnif M_I : ℝ),
                    IsOpen U_B ∧ a₀.retained ⊆ U_B ∧ U_B ⊆ B.nearby ∧
                    0 < rUnif ∧ rUnif ≤ B.D.pointRadius ∧ 0 ≤ M_I ∧
                    (∀ q : Fin 6, AnalyticOnNhd ℂ
                      (fun v : GenerationParam 0 × ℂ × MPt => I_B v.1 v.2.1 v.2.2 q)
                      (U_B ×ˢ (Metric.closedBall (0 : ℂ) B.Tc ×ˢ Metric.ball (0 : MPt) rUnif))) ∧
                    (∀ p ∈ U_B, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ x ∈ Metric.ball (0 : MPt) rUnif,
                      HasSameAuxiliaryWholeSectionAt (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a₀.label p) x ∧
                      (∀ q : Fin 6,
                        selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a₀.label p) x q =
                          I_B p ε x q) ∧
                      normalProlongationLambda (g_aux_B p ε) (σ_B p ε) x = ε * a₀.label p) ∧
                    (∀ p ∈ a₀.retained, ∀ ε : ℂ, ‖ε‖ = B.Tc → ∀ x ∈ Metric.ball (0 : MPt) rUnif, ∀ q : Fin 6,
                      ‖I_B p ε x q‖ ≤ M_I) ∧
                    (∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc →
                      ∀ p ∈ a₀.retained, ∀ x ∈ Metric.ball (0 : MPt) rUnif, ∀ q : Fin 6,
                        HasSum (ampTaylorCoeff (fun ε => I_B p ε x q)) (I_B p 1 x q) ∧
                        ∀ N : ℕ,
                          ‖I_B p 1 x q - polynomialValueAtOne N (jetTrunc N (fun ε => I_B p ε x q))‖ ≤
                            M_I * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹))) ∧
                (∀ p ∈ storedJetComparisonBase F B, ∀ N : ℕ,
                  ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
                    (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
                    IsFiniteSixComponentProlongationWitness P a₀ E F N p L A normalized' Y →
                    let χ_F : ℂ → MPt → MPt := fun ε => storedEval (Y ε) true
                    let σ_F : ℂ → MPt → ℂ := fun ε => Y ε (.density false)
                    let g_aux_F : ℂ → MetricField := fun ε => generationAuxMetric (Y ε) (L.metric ε)
                    let I_F : ℂ → MPt → Fin 6 → ℂ := fun ε => normalProlongationI (g_aux_F ε) (σ_F ε)
                    ∃ rCommon : ℝ, 0 < rCommon ∧
                      rCommon ≤ (F.domain N p).pointRadius ∧ rCommon ≤ B.D.pointRadius ∧
                      ∀ x ∈ Metric.ball (0 : MPt) rCommon,
                        (∀ a₁ b₁ : Index,
                          jetTrunc N (fun ε => L.metric ε x a₁ b₁) =
                            jetTrunc N (fun ε => W.metric p ε x a₁ b₁) ∧
                          jetTrunc N (fun ε => g_aux_F ε x a₁ b₁) =
                            jetTrunc N (fun ε => g_aux_B p ε x a₁ b₁)) ∧
                        (∀ q : Fin 6,
                          jetTrunc N (fun ε => I_F ε x q) = jetTrunc N (fun ε => I_B p ε x q) ∧
                          jetTrunc N (fun ε =>
                            selectedAuxiliaryTractor (χ_F ε) (L.metric ε) (σ_F ε) (ε * a₀.label p) x q) =
                            jetTrunc N (fun ε =>
                              selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a₀.label p) x q) ∧
                          jetTrunc N (fun ε => I_F ε x q) =
                            jetTrunc N (fun ε =>
                              selectedAuxiliaryTractor (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a₀.label p) x q)) ∧
                        (jetTrunc N (fun ε => σ_F ε x) = jetTrunc N (fun ε => σ_B p ε x) ∧
                         F.X N p (.density false) x = jetTrunc N (fun ε => σ_B p ε x) ∧
                         (∀ a₁ : Index,
                           jetTrunc N (fun ε => normalGradient (g_aux_F ε) (σ_F ε) x a₁) =
                             jetTrunc N (fun ε => normalGradient (g_aux_B p ε) (σ_B p ε) x a₁)) ∧
                         jetTrunc N (fun ε => normalProlongationRho (g_aux_F ε) (σ_F ε) x) =
                           jetTrunc N (fun ε => normalProlongationRho (g_aux_B p ε) (σ_B p ε) x) ∧
                         jetTrunc N (fun ε => normalProlongationLambda (g_aux_F ε) (σ_F ε) x) =
                           jetTrunc N (fun ε => normalProlongationLambda (g_aux_B p ε) (σ_B p ε) x)) ∧
                        (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
                          HasSameAuxiliaryWholeSectionAt (χ_B p ε) (W.metric p ε) (σ_B p ε) (ε * a₀.label p) x) ∧
                        (∀ q : Fin 6,
                          HasSum (ampTaylorCoeff (fun ε => I_B p ε x q)) (I_B p 1 x q) ∧
                          ∀ M : ℝ, (∀ ε : ℂ, ‖ε‖ = B.Tc → ‖I_B p ε x q‖ ≤ M) →
                            ∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc →
                              ‖I_B p 1 x q - polynomialValueAtOne N (jetTrunc N (fun ε => I_F ε x q))‖ ≤
                                M * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹))) ∧
                (∃ (rUnif M_I : ℝ), 0 < rUnif ∧ rUnif ≤ B.D.pointRadius ∧ 0 ≤ M_I ∧
                  (∀ p ∈ a₀.retained, ∀ ε : ℂ, ‖ε‖ = B.Tc → ∀ x ∈ Metric.ball (0 : MPt) rUnif, ∀ q : Fin 6,
                    ‖I_B p ε x q‖ ≤ M_I) ∧
                  ∀ p ∈ a₀.retained, ∀ N : ℕ,
                    ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
                      (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
                      IsFiniteSixComponentProlongationWitness P a₀ E F N p L A normalized' Y →
                      ∃ rN : ℝ, 0 < rN ∧ rN ≤ rUnif ∧ rN ≤ (F.domain N p).pointRadius ∧
                        ∀ x ∈ Metric.ball (0 : MPt) rN, ∀ q : Fin 6,
                          jetTrunc N (fun ε =>
                            normalProlongationI (generationAuxMetric (Y ε) (L.metric ε)) (Y ε (.density false)) x q) =
                            jetTrunc N (fun ε => I_B p ε x q) ∧
                          ∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc →
                            ‖I_B p 1 x q -
                                polynomialValueAtOne N (jetTrunc N (fun ε =>
                                  normalProlongationI (generationAuxMetric (Y ε) (L.metric ε))
                                    (Y ε (.density false)) x q))‖ ≤
                              M_I * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)) ∧
                (∀ p ∈ storedJetComparisonBase F B, ∀ N : ℕ,
                  ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
                    (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
                    IsFiniteSixComponentProlongationWitness P a₀ E F N p L A normalized' Y →
                    (∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
                      match normalized' ε, B.ray p ε with
                      | (_, _, _, _, _, _, _, H_F, I_F_ray, Y_F_ray, _),
                        (_, _, _, _, _, _, _, H_B, I_B_ray, Y_B_ray, _) =>
                        ∀ i, ∀ z ∈ (F.domain N p).chart i ∩ B.D.chart i,
                          I_F_ray i z = I_B_ray i z ∧
                          Y_F_ray i z = Y_B_ray i z ∧
                          bundleForm (H_F i z) (I_F_ray i z) (I_F_ray i z) =
                            bundleForm (H_B i z) (I_B_ray i z) (I_B_ray i z) ∧
                          bundleForm (H_F i z) (I_F_ray i z) (Y_F_ray i z) =
                            bundleForm (H_B i z) (I_B_ray i z) (Y_B_ray i z) ∧
                          bundleForm (H_F i z) (Y_F_ray i z) (Y_F_ray i z) =
                            bundleForm (H_B i z) (Y_B_ray i z) (Y_B_ray i z)) ∧
                    ∀ i (q : Fin 2), ∃ V : Set (GenerationParam 0 × P9Pt),
                      IsOpen V ∧ storedJetComparisonBase F B ×ˢ StoredSkyCore (.cauchy i q) ⊆ V ∧
                      V ⊆ storedJetComparisonDomain F B N (.cauchy i q) ∧
                      ∀ v ∈ V,
                        F.X N v.1 (.cauchy i q) v.2 = jetTrunc N (fun ε => B.Y v.1 ε (.cauchy i q) v.2)))) ∧
    -- Clause (4): Finite-prefix determination `R(N, d)` for raw stage & stored normalized tuple (L1159–1172)
    (∀ (N d : ℕ), ∃ R : ℕ,
      (∀ (k₁ k₂ : ℕ) (a₁ : GenerationInput k₁) (a₂ : GenerationInput k₂)
        (p₁ : GenerationParam k₁) (p₂ : GenerationParam k₂),
        IsGenerationInput a₁ → IsGenerationInput a₂ →
        p₁ ∈ a₁.base → p₂ ∈ a₂.base →
        a₁.label p₁ = a₂.label p₂ →
        (∀ r ≤ R, generationPlus (a₁.input p₁) r = generationPlus (a₂.input p₂) r ∧
          generationMinus (a₁.input p₁) r = generationMinus (a₂.input p₂) r) →
        ∀ (E₁ : Sec5ExecutionTranscript k₁) (E₂ : Sec5ExecutionTranscript k₂),
          HasFixedRuleSec5Transcript P a₁ E₁ →
          HasFixedRuleSec5Transcript P a₂ E₂ →
          StageTransverseJetEqV2 N d (E₁.stage N p₁) (E₂.stage N p₂)) ∧
      (∀ (k₁ k₂ : ℕ) (a₁ : GenerationInput k₁) (a₂ : GenerationInput k₂)
        (p₁ : GenerationParam k₁) (p₂ : GenerationParam k₂),
        IsGenerationInput a₁ → IsGenerationInput a₂ →
        p₁ ∈ a₁.base → p₂ ∈ a₂.base →
        a₁.label p₁ = a₂.label p₂ →
        (∀ r ≤ R, generationPlus (a₁.input p₁) r = generationPlus (a₂.input p₂) r ∧
          generationMinus (a₁.input p₁) r = generationMinus (a₂.input p₂) r) →
        ∀ (E₁ : Sec5ExecutionTranscript k₁) (E₂ : Sec5ExecutionTranscript k₂),
          HasFixedRuleSec5Transcript P a₁ E₁ →
          HasFixedRuleSec5Transcript P a₂ E₂ →
        ∀ (F₁ : FiniteGenerationNormalization k₁) (F₂ : FiniteGenerationNormalization k₂),
          IsFullFiniteSourceNormalizationV2 P a₁ E₁ F₁ →
          IsFullFiniteSourceNormalizationV2 P a₂ E₂ F₂ →
          p₁ ∈ F₁.nearby → p₂ ∈ F₂.nearby →
          StageTransverseJetEqV2 N d (E₁.stage N p₁) (E₂.stage N p₂) ∧
          StoredTupleTransverseJetEqV2 N d (F₁.X N p₁) (F₂.X N p₂))) ∧
    -- Clause (5): Spin-frame §6.3 storage invariance (5a) and non-circular Theorem 5.5 (5b)
    ((∀ (P₀ : GenerationPresentation) (Λ : ℂ) (g : MetricField)
        (F : Point → Matrix Index Index ℂ) (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix)
        (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
        (rSpin r T : ℝ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) (normalized : RayTuple K5Chart),
        IsInitializedRadialSpinFrameOn g rSpin F Sp Sm →
        0 < r → r ≤ rSpin →
        let physSpin := generationRayTupleWithFrame P₀ Λ g (spinInducedFrame g Sp Sm) γ A r T
        let physF := generationRayTupleWithFrame P₀ Λ g F γ A r T
        IsHitTransition F γ T r P₀.physicalChart (hitTransition F γ T r P₀.physicalChart) →
        (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, storedEval Y true x ∈ Metric.ball (0 : MPt) r) →
        (IsLaunchChartNormalization P₀ D Y physSpin normalized ↔
          IsLaunchChartNormalization P₀ D Y physF normalized) ∧
        (IsPushedForwardSkies D Y physSpin normalized ↔
          IsPushedForwardSkies D Y physF normalized) ∧
        (IsConjugateNormalizedOverlaps D Y physSpin normalized ↔
          IsConjugateNormalizedOverlaps D Y physF normalized) ∧
        ((∀ i, ∀ z ∈ D.chart i, storedMoser Y i false z ∈ canonChart r (P₀.physicalChart i)) →
          ∀ (flow : K5Chart → ℝ → P9Pt → P9Pt),
            (∀ i, ∀ z ∈ D.chart i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              P₀.toPhysical i (flow i t z) ∈ canonChart r (P₀.physicalChart i)) →
            (∀ i, ∀ z ∈ D.chart i,
              generationRayForms physSpin i (storedMoser Y i false z) =
                generationRayForms physF i (storedMoser Y i false z) ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                generationRayForms physSpin i (P₀.toPhysical i (flow i t z)) =
                  generationRayForms physF i (P₀.toPhysical i (flow i t z))))) ∧
     ((∀ {N : ℕ} {P₀ : GenerationPresentation} (trial_d : GenerationStage (N + 1))
        {r_pt r_dir ρ₀ R : ℝ} (d_trial : ℂ → MPt → ℂ) (T_read : SourceStageReadout),
        IsGenerationPresentation P₀ →
        FT14LightStageGraphHyp P₀ trial_d r_pt r_dir ρ₀ →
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
      (∀ {N : ℕ} {P₀ : GenerationPresentation} (trial_d : GenerationStage (N + 1))
        {r_pt r_dir ρ₀ R : ℝ} (d₁ : ℂ → MPt → ℂ) (f : MPt → ℂ)
        (T₁ T₂ : SourceStageReadout) (den₂ : MPt → JetAlgebra (N + 1)),
        let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * f x
        let trial₂ : GenerationStage (N + 1) := { trial_d with density := den₂ }
        IsGenerationPresentation P₀ →
        FT14LightStageGraphHyp P₀ trial_d r_pt r_dir ρ₀ →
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
      (∀ {k N : ℕ} {a : GenerationInput k}
        {V V' : Set (GenerationParam k)} {δ R rPt rDir η δ_t r_t r_pt_t r_dir_t ρ₀_t : ℝ}
        {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
        {trial : GenerationParam k → GenerationStage (N + 1)},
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
              (V' ×ˢ supplementTubeOverlap δ_t r_t j i)))))

end ProjectiveTwistorEinsteinGerms.Cards

end
