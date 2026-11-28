module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_fixed_rule_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_trial_defect_class_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_trial_ray_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# Final Unified Public Candidate (`T_6_3_public_candidate_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports only pure definition cards).

Unifies on one single fixed admissible presentation `P` (`IsP59RepairPresentation P`) and one
single `(E, F)` pair chosen *prior to* `(Tc, Tb, Tin, W)` all core manuscript theorems of Sections
5 and 6 (`source/paper-v1.0/manuscript.md`):

1. **Clause (1) — Contact Poisson bracket normal-ideal filtration (eq. (37), §5.9 L1164–1165)**:
   `{𝓘_Q^a, 𝓘_Q^b} ⊂ 𝓘_Q^{a + b - 1}` for all `a, b ≥ 1` on any open `U ⊆ ℂ^5`.
2. **Clause (2) — Fixed admissible presentation `P` with filtration-preserving `P.liftCorrection`
   and tube-cocycle `P.repair` (§5.9 L1168, L1174)**.
3. **Clause (3) — Single-tuple `(P, a, E, F)` simultaneous finite execution, six-component tractor
   prolongation, radial spin-frame binding, and Theorem 6.3 analytic comparison/convergence**
   (both for arbitrary bounded holomorphic families `IsGenerationInput a` in Clause (3a), and for
   arbitrary single original inputs `k = 0`, `singleGenerationInput Λ a`, arbitrary `Λ : ℂ` in
   Clause (3b)):
   - `HasFamilyUniformSec5TranscriptV3 P a F.nearby E`,
   - `HasFixedRuleSec5Transcript P a E`,
   - `IsFullFiniteSourceNormalizationV2 P a E F`,
   - `HasFiniteSixComponentSectionProlongation P a E F` (Priority 2: `normalized'` rank-6 pullback
     tractor bundle completion preserving the exact `(F.X, F.domain, F.formalMetric, E.readout)`,
     common marked ball six-component prolongation equality `selectedAuxiliaryTractor ≡
     normalProlongationI (g_aux) σ`, explicit 4-component gradient `normalGradient` connected to
     1-component ray Cauchy slope `Y(.cauchy i 1)`, norm `-εΛ/3`, `λ_σ ≡ εΛ`, trace-free
     Hessian–Schouten vanishing, `normalTractorD ≡ 0`, inverse scale change, Einstein equation +
     all free records on `L.metric`, 2nd-order spatial/metric Taylor jets, and `C_Ω` ray Cauchy
     pushforward),
   - Finite-side radial `SL(2,ℂ) × SL(2,ℂ)` spin-frame binding to `A.frame ε` (Priority 3 Plan A)
     with `RayTupleEqOnDomain r` for `generationRayTupleWithFrame`,
   - Analytic-side Proposition 6.1 Plan B existence and, for every `IsProp61AnalyticWitness P a Tb
     Tin W` (`1 < Tc < Tb < Tin`), jointly analytic family-uniform radial spin-frame binding to
     `W.frame p ε` on `Ω ⊇ K ×ˢ closedBall 0 Tb` for every compact `K ⊆ a.base` together with
     Proposition 6.2 Plan B uniform analytic normalization `(B, ℓ, ℓMax, K, Cc)` (`B.Tc = Tc`,
     `IsUniformAnalyticNormalization`, `FNCUniformFreshOpticsShrinkable`) and Theorem 6.3
     comparison/convergence `StoredTupleAgreementStrictV2 a F B`.
4. **Clause (4) — Finite-prefix determination `R(N, d)` for raw stages and normalized stored
   tuples (§5.9 L1159–1172)**.
5. **Clause (5) — Spin-frame §6.3 storage predicate invariance and non-circular Theorem 5.5 direct
   Čech class identification**:
   - `(5a)` Exact invariance of §6.3 storage predicates (`IsLaunchChartNormalization`,
     `IsPushedForwardSkies`, `IsConjugateNormalizedOverlaps`, and `generationRayForms` on Moser
     flows) under replacing `F` with `spinInducedFrame g Sp Sm`,
   - `(5b)` Non-circular Theorem 5.5 direct optical-defect Čech class identification (`E[r_m] =
     [ft3TrialSchoutenOf]`, `d_m = 0`, symbol correction, lift independence), `ε^(N+1)` conformal
     trial-density perturbation invariance, and Block I-A trial-stage `HasNonCircularTrialOpticalClass`
     integration specialized to the same fixed `P`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- Final unified public candidate combining Proposition 5.9 (Clauses (1)–(4)), Priority 2
(`HasFiniteSixComponentSectionProlongation`), Priority 3 Plan A (finite & analytic radial
`SL(2,ℂ) × SL(2,ℂ)` spin-frame binding and §6.3 storage invariance), Proposition 6.1 Plan B,
Proposition 6.2 Plan B, Theorem 6.3 (`StoredTupleAgreementStrictV2`), and non-circular Theorem 5.5
direct optical-defect Čech class identification on a single fixed admissible presentation `P` and
single `(E, F)` tuple chosen prior to `(Tc, Tb, Tin, W)`. -/
def T_6_3_public_candidate_v1 : Prop :=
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
    -- Clause (3): Single-tuple `(P, a, E, F)` unified execution, 6-component prolongation,
    -- radial spin-frame binding, Prop 6.1-B, Prop 6.2-B, and Theorem 6.3 comparison/convergence
    ((∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
        ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
          HasFamilyUniformSec5TranscriptV3 P a F.nearby E ∧
          HasFixedRuleSec5Transcript P a E ∧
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
                StoredTupleAgreementStrictV2 a F B) ∧
     (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
        let a₀ := singleGenerationInput Λ a
        ∃ (E : Sec5ExecutionTranscript 0) (F : FiniteGenerationNormalization 0),
          HasFamilyUniformSec5TranscriptV3 P a₀ F.nearby E ∧
          HasFixedRuleSec5Transcript P a₀ E ∧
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
                StoredTupleAgreementStrictV2 a₀ F B)) ∧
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
    (-- (5a) §6.3 storage predicate invariance under replacing `F` by `spinInducedFrame g Sp Sm`
     (∀ (P₀ : GenerationPresentation) (Λ : ℂ) (g : MetricField)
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
     -- (5b) Non-circular Theorem 5.5 direct identification, conformal density invariance,
     -- and Block I-A trial-stage integration specialized to the same fixed `P`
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
