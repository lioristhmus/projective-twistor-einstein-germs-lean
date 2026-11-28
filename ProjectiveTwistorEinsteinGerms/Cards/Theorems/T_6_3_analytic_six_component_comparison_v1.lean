module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

/-!
# Analytic-Side Six-Component Normal Tractor Section and Direct Finite-vs-Analytic Comparison (`T_6_3_analytic_six_component_comparison_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; zero new definition cards).

Closes the analytic-side six-component section prolongation and direct finite-vs-analytic
six-component whole-section comparison required by Theorem 6.3 (`release/paper-v1.1/manuscript.md`,
§6.2 L1253, L1269–1277, §6.3 L1285–1307) strictly from the existing hypotheses
(`IsCartanGenerationWitness`, `IsLaunchAnalyticNormalization`, `IsFullFiniteSourceNormalizationV2`,
`HasFiniteSixComponentSectionProlongationCore`, `StoredTupleAgreementStrictV2`) on the EXACT SAME
`(P, a, E, F, W, B)` and a common marked ball:

1. **Clause (1) — Analytic side `B`**:
   - `(1a)` For every `p ∈ B.nearby`, on a common marked ball `ball (0 : MPt) rB` (`rB ≤ B.D.pointRadius`)
     and the whole amplitude disc `ε ∈ closedBall 0 B.Tc`, the analytic normalization `B` satisfies
     exact `HasSameAuxiliaryWholeSectionAt` (`selectedAuxiliaryTractor = normalProlongationI` across
     all six slots `q : Fin 6`, `normalTractorD = 0`, norm `-(ε * a.label p) / 3`, transported
     position `σ⁻¹ • trX`, position pairings `σ` and `1`), exact `normalTraceFreeHessianSchouten = 0`,
     exact `normalProlongationLambda = ε * a.label p`, exact inverse scale change `trI (ε * a.label p)`,
     exact 4-component gradient `trMu I_B = normalGradient` linked to the 1-component ray Cauchy slope
     `B.Y p ε (.cauchy i 1)`, and `ε = 1` Taylor convergence `HasSum` for all six components.
   - `(1b)` On a uniform open neighborhood `U_B ⊇ a.retained` (`U_B ⊆ B.nearby`) and uniform spatial
     ball `ball (0 : MPt) rUnif`, all six components of `I_B` are jointly analytic on
     `U_B ×ˢ (closedBall 0 B.Tc ×ˢ ball 0 rUnif)`, uniformly bounded by `M_I` on `a.retained × {‖ε‖ = B.Tc}
     × ball 0 rUnif`, and satisfy the eq. (42) geometric Cauchy tail bound at `ε = 1`.
2. **Clause (2) — Direct finite-vs-analytic six-component section comparison on `(F, B)`**:
   - `(2a)` For every `p ∈ storedJetComparisonBase F B`, every `N : ℕ`, and every witness
     `(L, A, normalized', Y)` of `IsFiniteSixComponentProlongationWitness P a E F N p L A normalized' Y`,
     on a common marked ball `ball (0 : MPt) rCommon` (`rCommon ≤ min (F.domain N p).pointRadius
     B.D.pointRadius`), physical and auxiliary metrics agree modulo `ε^(N+1)`, all six components
     (`q : Fin 6`) of `normalProlongationI` and `selectedAuxiliaryTractor` agree modulo `ε^(N+1)`
     between `F` and `B`, every slot (`σ`, `normalGradient`, `normalProlongationRho`,
     `normalProlongationLambda`) matches modulo `ε^(N+1)`, `HasSameAuxiliaryWholeSectionAt` holds
     on `B` at `x` across `closedBall 0 B.Tc`, and the finite six-component polynomial
     `polynomialValueAtOne N (jetTrunc N (fun ε => I_F ε x q))` satisfies the `ε = 1` convergence
     and conditional eq. (42) Cauchy tail estimate toward `I_B p 1 x q`.
   - `(2b)` Uniform retained-family six-component eq. (42) Cauchy tail estimate from the finite
     six-component jets `I_F` to `I_B p 1 x q` with a single `(p, N, x, q)`-uniform constant `M_I`.
   - `(2c)` Under `HasCanonicalSectionPreservation a W B`, exact ray-atlas rank-6 bundle equality
     (`I`, `Y_pos`, and scale-plane Gram pairings) on `(F.domain N p).chart i ∩ B.D.chart i` together
     with stored ray Cauchy jet comparison on an open neighborhood of `storedJetComparisonBase F B ×ˢ
     StoredSkyCore (.cauchy i q)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

def T_6_3_analytic_six_component_comparison_v1 : Prop :=
  -- Clause (1): Analytic side `B` exact 6-component normal prolongation, uniform analyticity, and `ε = 1` tail
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
    IsGenerationPresentation P →
    IsGenerationInput a →
    IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B →
    let χ_B : GenerationParam k → ℂ → MPt → MPt := fun p ε => storedEval (B.Y p ε) true
    let σ_B : GenerationParam k → ℂ → MPt → ℂ := fun p ε => B.Y p ε (.density false)
    let g_aux_B : GenerationParam k → ℂ → MetricField :=
      fun p ε => generationAuxMetric (B.Y p ε) (W.metric p ε)
    let I_B : GenerationParam k → ℂ → MPt → Fin 6 → ℂ :=
      fun p ε => normalProlongationI (g_aux_B p ε) (σ_B p ε)
    (∀ p ∈ B.nearby, ∃ rB : ℝ, 0 < rB ∧ rB ≤ B.D.pointRadius ∧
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
  -- Clause (2): Direct finite-vs-analytic 6-component section comparison on the exact same `(F, B)`
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {W : CartanGenerationWitness k}
    {F : FiniteGenerationNormalization k} {B : AnalyticGenerationNormalization k},
    IsGenerationPresentation P →
    IsGenerationInput a →
    HasSec5ExecutionTranscript P a E →
    IsCartanGenerationWitness P a W →
    IsFullFiniteSourceNormalizationV2 P a E F →
    HasFiniteSixComponentSectionProlongationCore P a E F →
    IsLaunchAnalyticNormalization P a W B →
    StoredTupleAgreementStrictV2 a F B →
    let χ_B : GenerationParam k → ℂ → MPt → MPt := fun p ε => storedEval (B.Y p ε) true
    let σ_B : GenerationParam k → ℂ → MPt → ℂ := fun p ε => B.Y p ε (.density false)
    let g_aux_B : GenerationParam k → ℂ → MetricField :=
      fun p ε => generationAuxMetric (B.Y p ε) (W.metric p ε)
    let I_B : GenerationParam k → ℂ → MPt → Fin 6 → ℂ :=
      fun p ε => normalProlongationI (g_aux_B p ε) (σ_B p ε)
    -- (2a) Pointwise on `storedJetComparisonBase F B` and common marked ball `ball 0 rCommon`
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
    -- (2b) Uniform retained-family 6-component Cauchy tail bound from finite 6-component jets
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
    -- (2c) Normalized ray-atlas rank-6 bundle & Cauchy storage comparison under `HasCanonicalSectionPreservation`
    (HasCanonicalSectionPreservation a W B →
      ∀ p ∈ storedJetComparisonBase F B, ∀ N : ℕ,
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
              F.X N v.1 (.cauchy i q) v.2 = jetTrunc N (fun ε => B.Y v.1 ε (.cauchy i q) v.2)))

end ProjectiveTwistorEinsteinGerms.Cards

end
