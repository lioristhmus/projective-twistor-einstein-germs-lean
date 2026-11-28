module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_public_candidate_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_canonical_transcript_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_poisson_ideal_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_repair_lift_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stored_tuple_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_six_component_section_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_radial_spin_frame_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_family_uniform_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_prescribed_stored_representative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_to_launch_forgetful_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_universal_comparison_any_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_six_component_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_actual_defect_to_schouten_class_v1

/-!
# Solution Card: Final Unified Public Candidate v2 (`S_6_3_public_candidate_v2_v1`)

Thin Stage-1 assembly of `T_6_3_public_candidate_v2` directly from 13 Stage-1-closed theorem cards
(zero `Closed.C_*` imports, zero `--closed-uses`), upgrading `S_6_3_public_candidate_v1_v1` with:
- `T_5_9_fixed_rule_canonical_transcript_v2` (connecting non-circular Theorem 5.5 to every actual
  execution stage `(E.trial N p, E.trialReadout N p)` and `E.stage (N + 1) p` on the exact same
  `(P, a, E, F)` across all `p ∈ a.base` and all `N : ℕ`, preserved under tube shrinking), and
- `T_6_3_analytic_six_component_comparison_v1` (analytic-side `B` six-component normal tractor
  prolongation, uniform analyticity, `ε = 1` tail, and direct finite-vs-analytic `(F, B)`
  six-component section comparison on a common marked ball for the exact same `(P, a, E, F, W, B)`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- Restrict a `k`-parameter §5 execution transcript to the `k = 0` fiber at `p`. -/
private def p4v2RestrictTranscript {k : ℕ} (E : Sec5ExecutionTranscript k)
    (p : GenerationParam k) : Sec5ExecutionTranscript 0 where
  stage := fun N _ => E.stage N p
  readout := fun N _ => E.readout N p
  zeroLift := fun N _ => E.zeroLift N p
  trial := fun N _ => E.trial N p
  trialReadout := fun N _ => E.trialReadout N p
  beforeConstant := fun N _ => E.beforeConstant N p
  beforeConstantReadout := fun N _ => E.beforeConstantReadout N p

/-- Restrict a `k`-parameter finite-side normalization to the `k = 0` fiber at `p`. -/
private def p4v2RestrictNorm {k : ℕ} (F : FiniteGenerationNormalization k)
    (p : GenerationParam k) : FiniteGenerationNormalization 0 where
  nearby := Set.univ
  domain := fun N _ => F.domain N p
  jointCore := fun N s => Set.univ ×ˢ (F.domain N p).core s
  X := fun N _ => F.X N p
  formalMetric := fun N _ => F.formalMetric N p

private theorem p4v2_single_isGenerationInput (Λ : ℂ) {a : OriginalInputRep}
    (ha : IsOriginalInput a) : IsGenerationInput (singleGenerationInput Λ a) :=
  ⟨isOpen_univ, isCompact_singleton, Set.singleton_nonempty 0, Set.subset_univ _,
    fun _ _ => ha, Or.inl rfl⟩

private theorem p4v2_restrict_fixedRule {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {p : GenerationParam k}
    (hp : p ∈ a.base) (hE : HasFixedRuleSec5Transcript P a E) :
    HasFixedRuleSec5Transcript P (singleGenerationInput (a.label p) (a.input p))
      (p4v2RestrictTranscript E p) := by
  refine ⟨⟨⟨⟨hE.1.1.1.1, hE.1.1.1.2.1, hE.1.1.1.2.2.1, fun _ _ => hE.1.1.1.2.2.2 p hp⟩,
      fun _ _ => hE.1.1.2 p hp⟩,
      fun _ _ => hE.1.2 p hp⟩,
    fun _ _ => hE.2.1 p hp,
    fun _ _ => hE.2.2.1 p hp,
    ⟨fun _ _ => hE.2.2.2.1.1 p hp, fun _ _ => hE.2.2.2.1.2 p hp⟩,
    fun _ _ => hE.2.2.2.2 p hp⟩

private theorem p4v2_restrict_fullNorm {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    {F : FiniteGenerationNormalization k} {p : GenerationParam k}
    (hp : p ∈ F.nearby) (hF : IsFullFiniteSourceNormalizationV2 P a E F) :
    IsFullFiniteSourceNormalizationV2 P (singleGenerationInput (a.label p) (a.input p))
      (p4v2RestrictTranscript E p) (p4v2RestrictNorm F p) := by
  refine ⟨⟨isOpen_univ, Set.subset_univ _, Set.subset_univ _⟩, fun N s => ?_,
    fun N _ _ => hF.2.2 N p hp⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hM⟩ := (hF.2.2 N p hp).1
  refine ⟨isOpen_univ.prod (hM s).2.1, ?_, fun z hz => ⟨trivial, hz.2⟩⟩
  intro z hz
  exact ⟨trivial, ((hF.2.1 N s).2.2 (p, z.2) ((hF.2.1 N s).2.1 ⟨hp, hz.2⟩)).2⟩

private theorem p4v2_prop61AnalyticWitness
    (hProp61 : T_6_1_cartan_family_uniform_geometry_v1)
    {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (Tb Tin : ℝ) (hTb : 1 < Tb) (hTbTin : Tb < Tin) (ha : IsGenerationInput a) :
    ∃ W : CartanGenerationWitness k, IsProp61AnalyticWitness P a Tb Tin W := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, W, _, _, _, _, _, _, _,
    _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _,
    _, _, _, _,
    hWTb, hWTin, hW, hWt, _, _, hGeo, hPar, _⟩ :=
    hProp61 Tb Tin hTb hTbTin P k a ha
  exact ⟨W, hTb, hTbTin, hWTb, hWTin, hW, hWt, hGeo, hPar⟩

/-- Proof of `T_6_3_public_candidate_v2` from the 13 Stage-1-closed theorem cards. -/
theorem S_6_3_public_candidate_v2_v1
    (h_can : T_5_9_fixed_rule_canonical_transcript_v2)
    (h_pois : T_5_9_poisson_ideal_filtration_v1)
    (h_repLift : T_5_9_repair_lift_filtration_v1)
    (h_stagePre : T_5_9_stage_prefix_determination_v1)
    (h_tuplePre : T_5_9_stored_tuple_prefix_determination_v1)
    (h_sixSec : T_6_3_finite_six_component_section_v1)
    (h_spin : T_6_3_radial_spin_frame_lift_v1)
    (h_prop61 : T_6_1_cartan_family_uniform_geometry_v1)
    (h_prop62 : T_6_2_prescribed_stored_representative_v1)
    (h_forget : T_5_9_to_launch_forgetful_v1)
    (h_univComp : T_6_3_universal_comparison_any_presentation_v1)
    (h_anSix : T_6_3_analytic_six_component_comparison_v1)
    (h_t55 : T_5_5_actual_defect_to_schouten_class_v1) :
    T_6_3_public_candidate_v2 := by
  obtain ⟨P, hP, hCan⟩ := h_can.1
  have hP_gen : IsGenerationPresentation P := hP.1
  obtain ⟨_, _, hSpinFin, hSpinAn, hSpinInv⟩ := h_spin
  have hFam :
      ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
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
                        F.X N v.1 (.cauchy i q) v.2 = jetTrunc N (fun ε => B.Y v.1 ε (.cauchy i q) v.2)) := by
    intro k a ha
    obtain ⟨E₀, U, hU_open, hret_U, hclU_base, hclU_comp, hV2₀, hSupp₀, hV3₀, hFR₀, hNC₀, hStageCan₀⟩ :=
      hCan a ha
    have hCanOn : HasCanonicalReadoutTranscriptOn P a U E₀ :=
      ⟨hU_open, hret_U, hclU_base, hclU_comp, hV2₀, hSupp₀, hStageCan₀⟩
    obtain ⟨E, F, hOn, _, hFull, hSix, δ, R, hMono, hEqShrink, _⟩ :=
      h_sixSec.1 P hP a ha E₀ U hCanOn
    have hV3 : HasFamilyUniformSec5TranscriptV3 P a F.nearby E :=
      ⟨hOn.2.1, hOn.2.2.1, hOn.2.2.2.1, hOn.2.2.2.2.1, hOn.1, hOn.2.2.2.2.2⟩
    have hShrink := h_can.2 P a U E₀ δ R hV3₀ hFR₀ hNC₀ hMono
    have hFR : HasFixedRuleSec5Transcript P a E := by
      rw [hEqShrink]; exact hShrink.2.1
    have hNC : HasNonCircularSec5TrialStages P a E := by
      rw [hEqShrink]; exact hShrink.2.2.1
    have hLaunchE : HasSec5ExecutionTranscript P a E := h_forget.1 P k a E hFR
    have hLaunchF : IsLaunchFiniteSourceNormalization P a E F := h_forget.2 P k a E F hFull
    have hSixCore : HasFiniteSixComponentSectionProlongationCore P a E F := fun N p hp =>
      let ⟨L, A, normalized', Y, hWit, _⟩ := hSix N p hp
      ⟨L, A, normalized', Y, hWit⟩
    refine ⟨E, F, hV3, hFR, hNC, hFull, hSix, hSpinFin hFull,
      fun Tc Tb Tin hTc hTcTb hTbTin =>
        ⟨p4v2_prop61AnalyticWitness h_prop61 P a Tb Tin (hTc.trans hTcTb) hTbTin ha,
          fun W hW61 => ⟨hSpinAn ha hW61, ?_⟩⟩⟩
    obtain ⟨B, ℓ, ℓMax, K, Cc, hBTc, hUnifB, hShrinkB⟩ :=
      h_prop62 Tc Tb Tin hTc hTcTb hTbTin P hP_gen k a ha W hW61
    have hAgree : StoredTupleAgreementStrictV2 a F B :=
      h_univComp P hP_gen k a E W F B ha hLaunchE hW61.2.2.2.2.1 hLaunchF hUnifB.1
    have hAn1 := h_anSix.1 hP_gen ha hW61.2.2.2.2.1 hUnifB.1
    have hAn2 := h_anSix.2 hP_gen ha hLaunchE hW61.2.2.2.2.1 hFull hSixCore hUnifB.1 hAgree
    exact ⟨B, ℓ, ℓMax, K, Cc, hBTc, hUnifB, hShrinkB, hAgree,
      hAn1, hAn2.1, hAn2.2.1, hAn2.2.2 hUnifB.2.2.2.2.2.2.2.1⟩
  refine ⟨h_pois, P, hP, h_repLift P hP,
    ⟨hFam, fun Λ a ha => hFam 0 (singleGenerationInput Λ a) (p4v2_single_isGenerationInput Λ ha)⟩,
    fun N d => ?_,
    ⟨hSpinInv, h_t55.1, h_t55.2.1,
      fun ha hV'Open hV'Comp hV'Sub hPrev hTrial hrt hrpt hRes =>
        h_t55.2.2 hP ha hV'Open hV'Comp hV'Sub hPrev hTrial hrt hrpt hRes⟩⟩
  obtain ⟨R₃, hR₃⟩ := h_stagePre P hP N d
  obtain ⟨R₄, hR₄⟩ := h_tuplePre P hP N d
  refine ⟨max R₃ R₄, ?_, ?_⟩
  · intro k₁ k₂ a₁ a₂ p₁ p₂ ha₁ ha₂ hp₁ hp₂ hΛ hMatch E₁ E₂ hE₁ hE₂
    have hE₁' := p4v2_restrict_fixedRule hp₁ hE₁
    have hE₂' : HasFixedRuleSec5Transcript P (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
        (p4v2RestrictTranscript E₂ p₂) := by
      rw [hΛ]
      exact p4v2_restrict_fixedRule hp₂ hE₂
    exact hR₃ (a₁.label p₁) (a₁.input p₁) (a₂.input p₂)
      (ha₁.2.2.2.2.1 p₁ hp₁) (ha₂.2.2.2.2.1 p₂ hp₂)
      (fun r hr => hMatch r (hr.trans (le_max_left R₃ R₄)))
      (p4v2RestrictTranscript E₁ p₁) (p4v2RestrictTranscript E₂ p₂) hE₁' hE₂'
  · intro k₁ k₂ a₁ a₂ p₁ p₂ ha₁ ha₂ hp₁ hp₂ hΛ hMatch E₁ E₂ hE₁ hE₂ F₁ F₂ hF₁ hF₂ hp₁N hp₂N
    have hE₁' := p4v2_restrict_fixedRule hp₁ hE₁
    have hE₂' : HasFixedRuleSec5Transcript P (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
        (p4v2RestrictTranscript E₂ p₂) := by
      rw [hΛ]
      exact p4v2_restrict_fixedRule hp₂ hE₂
    have hF₁' := p4v2_restrict_fullNorm hp₁N hF₁
    have hF₂' : IsFullFiniteSourceNormalizationV2 P
        (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
        (p4v2RestrictTranscript E₂ p₂) (p4v2RestrictNorm F₂ p₂) := by
      rw [hΛ]
      exact p4v2_restrict_fullNorm hp₂N hF₂
    exact hR₄ (a₁.label p₁) (a₁.input p₁) (a₂.input p₂)
      (ha₁.2.2.2.2.1 p₁ hp₁) (ha₂.2.2.2.2.1 p₂ hp₂)
      (fun r hr => hMatch r (hr.trans (le_max_right R₃ R₄)))
      (p4v2RestrictTranscript E₁ p₁) (p4v2RestrictTranscript E₂ p₂) hE₁' hE₂'
      (p4v2RestrictNorm F₁ p₁) (p4v2RestrictNorm F₂ p₂) hF₁' hF₂'

end ProjectiveTwistorEinsteinGerms.Cards

end
