module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_fixed_rule_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

/-!
# Unified Single-`P` Generation and Round-Trip Interfaces (`D_2_4_single_P_generation_defs_v1`)

Pure definition card (zero proof terms; zero `T_*`, `C_*`, or `S_*` imports) packaging the
`ε = 1` generated ray geometry, explicit bridge from `generationAuxMetric` / `I_B` to the
recovered marked Einstein germ `g`, full Theorem 6.3 six-component prolongation & finite-vs-analytic
comparison, Proposition 5.9 finite-prefix determination `R(N, d)`, exact free-record recovery
(`E ∘ G = 1`), and bidirectional round-trip ray comparison (`G ∘ E ≃ 1`) on the exact same single
fixed presentation `P` and `(E, F, W, B)` produced by `T_6_3_public_candidate_v2`.

Manuscript reference: the v1.1 manuscript, Theorem 2.4 L223–236.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- Full `ε = 1` generated ray geometry, recovered marked Einstein germ `g`, explicit named
fixed-mark isometries `B.comparison` and `storedEval` identifying `generationAuxMetric` with
`normalRescaledMetric g σ_B`, exact free-record agreement (`E ∘ G = 1`), metric uniqueness, and
bidirectional comparison with two-sided faithfulness against every independently admitted ray
object sharing the same free records, for parameter `p` on `(a, W, B)`. -/
def IsGeneratedRayAtOne {k : ℕ} (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (p : GenerationParam k) : Prop :=
  IsRayObjectT (a.label p) (B.ray p 1) ∧
  IsRayComparisonT (B.ray p 1) (W.ray p 1) (B.comparison p 1) ∧
  (RayHom.base (B.comparison p 1)) =ᶠ[𝓝 (0 : MPt)] storedEval (B.Y p 1) true ∧
  ∃ g : MetricField,
    RayRecoversT (B.ray p 1) g ∧
    (∀ g' : MetricField, RayRecoversT (B.ray p 1) g' → g' =ᶠ[𝓝 (0 : MPt)] g) ∧
    IsMarkedEinsteinGerm (a.label p) g ∧
    IsFixedMarkIsometryVia (RayHom.base (B.comparison p 1)) g (W.metric p 1) ∧
    IsFixedMarkIsometryVia (storedEval (B.Y p 1) true) g (W.metric p 1) ∧
    generationAuxMetric (B.Y p 1) (W.metric p 1) =ᶠ[𝓝 (0 : MPt)]
      normalRescaledMetric g (B.Y p 1 (.density false)) ∧
    FixedMarkIsometric g (W.metric p 1) ∧
    FixedMarkIsometric (W.metric p 1) g ∧
    germPlusRecord (a.label p) g = generationPlus (a.input p) ∧
    germMinusRecord (a.label p) g = generationMinus (a.input p) ∧
    (∃ δ ρ : ℝ, IsOriginalInput (germInput (a.label p) g δ ρ) ∧
      OriginalInputEquiv (germInput (a.label p) g δ ρ) (a.input p)) ∧
    (∀ g' : MetricField, IsMarkedEinsteinGerm (a.label p) g' →
      germPlusRecord (a.label p) g' = generationPlus (a.input p) →
      germMinusRecord (a.label p) g' = generationMinus (a.input p) →
      FixedMarkIsometric g g' ∧ FixedMarkIsometric g' g) ∧
    ∀ (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT (a.label p) S →
      ∀ gS : MetricField, RayRecoversT S gS →
        germPlusRecord (a.label p) gS = generationPlus (a.input p) →
        germMinusRecord (a.label p) gS = generationMinus (a.input p) →
        (∃ h₁ : RayHom K5Chart ι,
          IsRayComparisonT (B.ray p 1) S h₁ ∧ IsFixedMarkIsometryVia (RayHom.base h₁) g gS) ∧
        (∃ h₂ : RayHom ι K5Chart,
          IsRayComparisonT S (B.ray p 1) h₂ ∧ IsFixedMarkIsometryVia (RayHom.base h₂) gS g) ∧
        RayComparableT (B.ray p 1) S ∧
        RayComparableT S (B.ray p 1) ∧
        (∀ h h' : RayHom K5Chart ι,
          IsRayComparisonT (B.ray p 1) S h → IsRayComparisonT (B.ray p 1) S h' →
          (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (RayHom.base h') →
          RayComparisonGermEqT (B.ray p 1) S h h') ∧
        ∀ h h' : RayHom ι K5Chart,
          IsRayComparisonT S (B.ray p 1) h → IsRayComparisonT S (B.ray p 1) h' →
          (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (RayHom.base h') →
          RayComparisonGermEqT S (B.ray p 1) h h'

/-- Canonical six-component Einstein scale `I_B(ε = 1)` on the exact same analytic normalization
`B` at parameter `p`, together with `ε = 1` Taylor series convergence of every component. -/
def HasAnalyticEinsteinScaleAtOne {k : ℕ} (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (p : GenerationParam k) : Prop :=
  let χ_B : MPt → MPt := storedEval (B.Y p 1) true
  let σ_B : MPt → ℂ := B.Y p 1 (.density false)
  let g_aux_B : MetricField := generationAuxMetric (B.Y p 1) (W.metric p 1)
  let I_B : MPt → Fin 6 → ℂ := normalProlongationI g_aux_B σ_B
  ∃ rB : ℝ, 0 < rB ∧ rB ≤ B.D.pointRadius ∧
    σ_B 0 = 1 ∧
    (∀ x ∈ Metric.ball (0 : MPt) rB,
      HasSameAuxiliaryWholeSectionAt χ_B (W.metric p 1) σ_B (a.label p) x ∧
      (∀ q : Fin 6,
        selectedAuxiliaryTractor χ_B (W.metric p 1) σ_B (a.label p) x q = I_B x q) ∧
      trMu (I_B x) = normalGradient g_aux_B σ_B x ∧
      (∀ v : MPt, metricPair (g_aux_B x) v (trMu (I_B x)) = fderiv ℂ σ_B x v) ∧
      normalProlongationLambda g_aux_B σ_B x = a.label p ∧
      (∀ a₁ b₁ : Index, normalTraceFreeHessianSchouten g_aux_B σ_B x a₁ b₁ = 0) ∧
      normalTractorScaleChange g_aux_B (fun y => (σ_B y)⁻¹) x (I_B x) = trI (a.label p)) ∧
    ∀ x ∈ Metric.ball (0 : MPt) rB, ∀ q : Fin 6,
      HasSum
        (ampTaylorCoeff (fun ε =>
          normalProlongationI (generationAuxMetric (B.Y p ε) (W.metric p ε))
            (B.Y p ε (.density false)) x q))
        (I_B x q)

/-- Full analytic-side and direct finite-vs-analytic six-component section prolongation and
eq. (42) Cauchy tail package preserved verbatim from `T_6_3_public_candidate_v2` on `(P, a, E, F, W, B)`. -/
def HasSixComponentAnalyticComparison {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (F : FiniteGenerationNormalization k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) : Prop :=
  let χ_B : GenerationParam k → ℂ → MPt → MPt := fun p ε => storedEval (B.Y p ε) true
  let σ_B : GenerationParam k → ℂ → MPt → ℂ := fun p ε => B.Y p ε (.density false)
  let g_aux_B : GenerationParam k → ℂ → MetricField :=
    fun p ε => generationAuxMetric (B.Y p ε) (W.metric p ε)
  let I_B : GenerationParam k → ℂ → MPt → Fin 6 → ℂ :=
    fun p ε => normalProlongationI (g_aux_B p ε) (σ_B p ε)
  (∃ (U_B : Set (GenerationParam k)) (rUnif M_I : ℝ),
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
                M_I * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹))

/-- Unified single-`P` generation for an admissible input family `a`: one `(E, F)` chosen prior
to `(Tc, Tb, Tin, W, B)` carries all Proposition 5.9 / Theorem 6.3 / 6-component prolongation and
finite-vs-analytic comparison clauses together with the `ε = 1` ray object `IsGeneratedRayAtOne`
and canonical Einstein scale `HasAnalyticEinsteinScaleAtOne` across `p ∈ B.nearby`. -/
def HasSinglePUnifiedGeneration {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) : Prop :=
  ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
    HasFamilyUniformSec5TranscriptV3 P a F.nearby E ∧
    HasFixedRuleSec5Transcript P a E ∧
    HasNonCircularSec5TrialStages P a E ∧
    IsFullFiniteSourceNormalizationV2 P a E F ∧
    HasFiniteSixComponentSectionProlongation P a E F ∧
    ∀ (Tc Tb Tin : ℝ), 1 < Tc → Tc < Tb → Tb < Tin →
      (∃ W : CartanGenerationWitness k, IsProp61AnalyticWitness P a Tb Tin W) ∧
      ∀ W : CartanGenerationWitness k, IsProp61AnalyticWitness P a Tb Tin W →
        ∃ (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
          B.Tc = Tc ∧
          IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc ∧
          FNCUniformFreshOpticsShrinkable P W B ℓMax K ∧
          StoredTupleAgreementStrictV2 a F B ∧
          HasSixComponentAnalyticComparison P a E F W B ∧
          ∀ p ∈ B.nearby,
            IsGeneratedRayAtOne a W B p ∧ HasAnalyticEinsteinScaleAtOne a W B p

/-- Proposition 5.9 finite-prefix determination `R(N, d)` on the fixed presentation `P`
(manuscript L1159–1172), preserved directly from `T_6_3_public_candidate_v2`. -/
def HasSinglePFinitePrefixDetermination (P : GenerationPresentation) : Prop :=
  ∀ (N d : ℕ), ∃ R : ℕ,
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
        StoredTupleTransverseJetEqV2 N d (F₁.X N p₁) (F₂.X N p₂))

/-- Complete single-`P` Theorem 2.4 (L223–236) ray-level package: family generation, single-input
`E ∘ G = 1`, Proposition 5.9 finite-prefix determination, recovery of every marked holomorphic
Einstein germ, and round-trip `G ∘ E ≃ 1` (with two-sided faithfulness and exact record equality)
on every independently admitted ray object `S ∈ 𝔖_Λ`, all on one fixed `P`. -/
def HasSinglePRoundTrip (P : GenerationPresentation) : Prop :=
  (∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a → HasSinglePUnifiedGeneration P a) ∧
  (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
    HasSinglePUnifiedGeneration P (singleGenerationInput Λ a)) ∧
  HasSinglePFinitePrefixDetermination P ∧
  (∀ (Λ : ℂ) (g₀ : MetricField), IsMarkedEinsteinGerm Λ g₀ →
    ∃ δ ρ : ℝ, IsOriginalInput (germInput Λ g₀ δ ρ) ∧
      let a₀ := singleGenerationInput Λ (germInput Λ g₀ δ ρ)
      HasSinglePUnifiedGeneration P a₀ ∧
      ∀ (Tc Tb Tin : ℝ) (W : CartanGenerationWitness 0)
        (B : AnalyticGenerationNormalization 0) (ℓ ℓMax K Cc : ℝ),
        1 < Tc → Tc < Tb → Tb < Tin → B.Tc = Tc →
        IsProp61AnalyticWitness P a₀ Tb Tin W →
        IsUniformAnalyticNormalization P a₀ W B ℓ ℓMax K Cc →
        ∃ g : MetricField,
          RayRecoversT (B.ray 0 1) g ∧
          (∀ g' : MetricField, RayRecoversT (B.ray 0 1) g' → g' =ᶠ[𝓝 (0 : MPt)] g) ∧
          IsMarkedEinsteinGerm Λ g ∧
          FixedMarkIsometric g g₀ ∧
          FixedMarkIsometric g₀ g ∧
          germPlusRecord Λ g = germPlusRecord Λ g₀ ∧
          germMinusRecord Λ g = germMinusRecord Λ g₀) ∧
  (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
    (∃ gS : MetricField, RayRecoversT S gS ∧ IsMarkedEinsteinGerm Λ gS) ∧
    ∀ gS : MetricField, RayRecoversT S gS →
      IsMarkedEinsteinGerm Λ gS ∧
      ∃ δ ρ : ℝ, IsOriginalInput (germInput Λ gS δ ρ) ∧
        let aS := singleGenerationInput Λ (germInput Λ gS δ ρ)
        HasSinglePUnifiedGeneration P aS ∧
        ∀ (Tc Tb Tin : ℝ) (W : CartanGenerationWitness 0)
          (B : AnalyticGenerationNormalization 0) (ℓ ℓMax K Cc : ℝ),
          1 < Tc → Tc < Tb → Tb < Tin → B.Tc = Tc →
          IsProp61AnalyticWitness P aS Tb Tin W →
          IsUniformAnalyticNormalization P aS W B ℓ ℓMax K Cc →
          ∃ g : MetricField,
            RayRecoversT (B.ray 0 1) g ∧
            (∀ g' : MetricField, RayRecoversT (B.ray 0 1) g' → g' =ᶠ[𝓝 (0 : MPt)] g) ∧
            IsMarkedEinsteinGerm Λ g ∧
            FixedMarkIsometric g gS ∧
            FixedMarkIsometric gS g ∧
            germPlusRecord Λ g = germPlusRecord Λ gS ∧
            germMinusRecord Λ g = germMinusRecord Λ gS ∧
            (∃ h₁ : RayHom K5Chart ι,
              IsRayComparisonT (B.ray 0 1) S h₁ ∧ IsFixedMarkIsometryVia (RayHom.base h₁) g gS) ∧
            (∃ h₂ : RayHom ι K5Chart,
              IsRayComparisonT S (B.ray 0 1) h₂ ∧ IsFixedMarkIsometryVia (RayHom.base h₂) gS g) ∧
            RayComparableT (B.ray 0 1) S ∧
            RayComparableT S (B.ray 0 1) ∧
            (∀ h h' : RayHom K5Chart ι,
              IsRayComparisonT (B.ray 0 1) S h → IsRayComparisonT (B.ray 0 1) S h' →
              (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (RayHom.base h') →
              RayComparisonGermEqT (B.ray 0 1) S h h') ∧
            ∀ h h' : RayHom ι K5Chart,
              IsRayComparisonT S (B.ray 0 1) h → IsRayComparisonT S (B.ray 0 1) h' →
              (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (RayHom.base h') →
              RayComparisonGermEqT S (B.ray 0 1) h h')

end ProjectiveTwistorEinsteinGerms.Cards

end
