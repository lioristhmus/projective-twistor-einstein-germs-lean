module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_public_candidate_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_canonical_transcript_v1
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
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_actual_defect_to_schouten_class_v1

/-!
# Solution Card: Final Unified Public Candidate (`S_6_3_public_candidate_v1_v1`)

Thin Stage-1 assembly of `T_6_3_public_candidate_v1` directly from the 12 registered Stage-1-closed
cards listed below (zero `Closed.C_*` imports, zero `--closed-uses`):

1. `T_5_9_fixed_rule_canonical_transcript_v1` (single fixed `IsP59RepairPresentation P`, canonical
   readout V3 transcript `(E₀, U)`, and monotone tube-shrinking preservation of `HasFixedRuleSec5Transcript`),
2. `T_5_9_poisson_ideal_filtration_v1` (Clause (1)),
3. `T_5_9_repair_lift_filtration_v1` (Clause (2)),
4. `T_5_9_stage_prefix_determination_v1` and `T_5_9_stored_tuple_prefix_determination_v1` (Clause (4)),
5. `T_6_3_finite_six_component_section_v1` (Priority 2: `W`-free `(E, F)` simultaneously supplying
   `HasFamilyUniformSec5TranscriptOn`, `IsFullFiniteSourceNormalizationV2`, and
   `HasFiniteSixComponentSectionProlongation`),
6. `T_6_3_radial_spin_frame_lift_v1` (Priority 3 Plan A: finite `A.frame` binding, analytic
   `W.frame` family-uniform binding, and Clause (5a) §6.3 storage invariance),
7. `T_6_1_cartan_family_uniform_geometry_v1` (Proposition 6.1 Plan B witness `W`),
8. `T_6_2_prescribed_stored_representative_v1` (Proposition 6.2 Plan B uniform normalization `B`),
9. `T_5_9_to_launch_forgetful_v1` and `T_6_3_universal_comparison_any_presentation_v1` (Theorem 6.3
   `StoredTupleAgreementStrictV2` on the exact same `(P, a, E, F, W, B)`),
10. `T_5_5_actual_defect_to_schouten_class_v1` (Clause (5b) non-circular Theorem 5.5 direct
    identification, conformal density invariance, and Block I-A trial-stage integration at `P`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- Restrict a `k`-parameter §5 execution transcript to the `k = 0` fiber at `p`. -/
private def p4RestrictTranscript {k : ℕ} (E : Sec5ExecutionTranscript k)
    (p : GenerationParam k) : Sec5ExecutionTranscript 0 where
  stage := fun N _ => E.stage N p
  readout := fun N _ => E.readout N p
  zeroLift := fun N _ => E.zeroLift N p
  trial := fun N _ => E.trial N p
  trialReadout := fun N _ => E.trialReadout N p
  beforeConstant := fun N _ => E.beforeConstant N p
  beforeConstantReadout := fun N _ => E.beforeConstantReadout N p

/-- Restrict a `k`-parameter finite-side normalization to the `k = 0` fiber at `p`. -/
private def p4RestrictNorm {k : ℕ} (F : FiniteGenerationNormalization k)
    (p : GenerationParam k) : FiniteGenerationNormalization 0 where
  nearby := Set.univ
  domain := fun N _ => F.domain N p
  jointCore := fun N s => Set.univ ×ˢ (F.domain N p).core s
  X := fun N _ => F.X N p
  formalMetric := fun N _ => F.formalMetric N p

private theorem p4_single_isGenerationInput (Λ : ℂ) {a : OriginalInputRep}
    (ha : IsOriginalInput a) : IsGenerationInput (singleGenerationInput Λ a) :=
  ⟨isOpen_univ, isCompact_singleton, Set.singleton_nonempty 0, Set.subset_univ _,
    fun _ _ => ha, Or.inl rfl⟩

private theorem p4_restrict_fixedRule {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {p : GenerationParam k}
    (hp : p ∈ a.base) (hE : HasFixedRuleSec5Transcript P a E) :
    HasFixedRuleSec5Transcript P (singleGenerationInput (a.label p) (a.input p))
      (p4RestrictTranscript E p) := by
  refine ⟨⟨⟨⟨hE.1.1.1.1, hE.1.1.1.2.1, hE.1.1.1.2.2.1, fun _ _ => hE.1.1.1.2.2.2 p hp⟩,
      fun _ _ => hE.1.1.2 p hp⟩,
      fun _ _ => hE.1.2 p hp⟩,
    fun _ _ => hE.2.1 p hp,
    fun _ _ => hE.2.2.1 p hp,
    ⟨fun _ _ => hE.2.2.2.1.1 p hp, fun _ _ => hE.2.2.2.1.2 p hp⟩,
    fun _ _ => hE.2.2.2.2 p hp⟩

private theorem p4_restrict_fullNorm {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    {F : FiniteGenerationNormalization k} {p : GenerationParam k}
    (hp : p ∈ F.nearby) (hF : IsFullFiniteSourceNormalizationV2 P a E F) :
    IsFullFiniteSourceNormalizationV2 P (singleGenerationInput (a.label p) (a.input p))
      (p4RestrictTranscript E p) (p4RestrictNorm F p) := by
  refine ⟨⟨isOpen_univ, Set.subset_univ _, Set.subset_univ _⟩, fun N s => ?_,
    fun N _ _ => hF.2.2 N p hp⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hM⟩ := (hF.2.2 N p hp).1
  refine ⟨isOpen_univ.prod (hM s).2.1, ?_, fun z hz => ⟨trivial, hz.2⟩⟩
  intro z hz
  exact ⟨trivial, ((hF.2.1 N s).2.2 (p, z.2) ((hF.2.1 N s).2.1 ⟨hp, hz.2⟩)).2⟩

private theorem p4_prop61AnalyticWitness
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

/-- Proof of `T_6_3_public_candidate_v1` from the 12 registered Stage-1-closed theorem cards. -/
theorem S_6_3_public_candidate_v1_v1
    (h_can : T_5_9_fixed_rule_canonical_transcript_v1)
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
    (h_t55 : T_5_5_actual_defect_to_schouten_class_v1) :
    T_6_3_public_candidate_v1 := by
  obtain ⟨P, hP, hCan⟩ := h_can.1
  have hP_gen : IsGenerationPresentation P := hP.1
  obtain ⟨_, _, hSpinFin, hSpinAn, hSpinInv⟩ := h_spin
  have hFam :
      ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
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
                StoredTupleAgreementStrictV2 a F B := by
    intro k a ha
    obtain ⟨E₀, U, hU_open, hret_U, hclU_base, hclU_comp, hV2₀, hSupp₀, hV3₀, hFR₀, hStageCan₀⟩ :=
      hCan a ha
    have hCanOn : HasCanonicalReadoutTranscriptOn P a U E₀ :=
      ⟨hU_open, hret_U, hclU_base, hclU_comp, hV2₀, hSupp₀, hStageCan₀⟩
    obtain ⟨E, F, hOn, _, hFull, hSix, δ, R, hMono, hEqShrink, _⟩ :=
      h_sixSec.1 P hP a ha E₀ U hCanOn
    have hV3 : HasFamilyUniformSec5TranscriptV3 P a F.nearby E :=
      ⟨hOn.2.1, hOn.2.2.1, hOn.2.2.2.1, hOn.2.2.2.2.1, hOn.1, hOn.2.2.2.2.2⟩
    have hFR : HasFixedRuleSec5Transcript P a E := by
      rw [hEqShrink]
      exact (h_can.2 P a U E₀ δ R hV3₀ hFR₀ hMono).2.1
    have hLaunchE : HasSec5ExecutionTranscript P a E := h_forget.1 P k a E hFR
    have hLaunchF : IsLaunchFiniteSourceNormalization P a E F := h_forget.2 P k a E F hFull
    refine ⟨E, F, hV3, hFR, hFull, hSix, hSpinFin hFull,
      fun Tc Tb Tin hTc hTcTb hTbTin =>
        ⟨p4_prop61AnalyticWitness h_prop61 P a Tb Tin (hTc.trans hTcTb) hTbTin ha,
          fun W hW61 => ⟨hSpinAn ha hW61, ?_⟩⟩⟩
    obtain ⟨B, ℓ, ℓMax, K, Cc, hBTc, hUnifB, hShrinkB⟩ :=
      h_prop62 Tc Tb Tin hTc hTcTb hTbTin P hP_gen k a ha W hW61
    exact ⟨B, ℓ, ℓMax, K, Cc, hBTc, hUnifB, hShrinkB,
      h_univComp P hP_gen k a E W F B ha hLaunchE hW61.2.2.2.2.1 hLaunchF hUnifB.1⟩
  refine ⟨h_pois, P, hP, h_repLift P hP,
    ⟨hFam, fun Λ a ha => hFam 0 (singleGenerationInput Λ a) (p4_single_isGenerationInput Λ ha)⟩,
    fun N d => ?_,
    ⟨hSpinInv, h_t55.1, h_t55.2.1,
      fun ha hV'Open hV'Comp hV'Sub hPrev hTrial hrt hrpt hRes =>
        h_t55.2.2 hP ha hV'Open hV'Comp hV'Sub hPrev hTrial hrt hrpt hRes⟩⟩
  obtain ⟨R₃, hR₃⟩ := h_stagePre P hP N d
  obtain ⟨R₄, hR₄⟩ := h_tuplePre P hP N d
  refine ⟨max R₃ R₄, ?_, ?_⟩
  · intro k₁ k₂ a₁ a₂ p₁ p₂ ha₁ ha₂ hp₁ hp₂ hΛ hMatch E₁ E₂ hE₁ hE₂
    have hE₁' := p4_restrict_fixedRule hp₁ hE₁
    have hE₂' : HasFixedRuleSec5Transcript P (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
        (p4RestrictTranscript E₂ p₂) := by
      rw [hΛ]
      exact p4_restrict_fixedRule hp₂ hE₂
    exact hR₃ (a₁.label p₁) (a₁.input p₁) (a₂.input p₂)
      (ha₁.2.2.2.2.1 p₁ hp₁) (ha₂.2.2.2.2.1 p₂ hp₂)
      (fun r hr => hMatch r (hr.trans (le_max_left R₃ R₄)))
      (p4RestrictTranscript E₁ p₁) (p4RestrictTranscript E₂ p₂) hE₁' hE₂'
  · intro k₁ k₂ a₁ a₂ p₁ p₂ ha₁ ha₂ hp₁ hp₂ hΛ hMatch E₁ E₂ hE₁ hE₂ F₁ F₂ hF₁ hF₂ hp₁N hp₂N
    have hE₁' := p4_restrict_fixedRule hp₁ hE₁
    have hE₂' : HasFixedRuleSec5Transcript P (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
        (p4RestrictTranscript E₂ p₂) := by
      rw [hΛ]
      exact p4_restrict_fixedRule hp₂ hE₂
    have hF₁' := p4_restrict_fullNorm hp₁N hF₁
    have hF₂' : IsFullFiniteSourceNormalizationV2 P
        (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
        (p4RestrictTranscript E₂ p₂) (p4RestrictNorm F₂ p₂) := by
      rw [hΛ]
      exact p4_restrict_fullNorm hp₂N hF₂
    exact hR₄ (a₁.label p₁) (a₁.input p₁) (a₂.input p₂)
      (ha₁.2.2.2.2.1 p₁ hp₁) (ha₂.2.2.2.2.1 p₂ hp₂)
      (fun r hr => hMatch r (hr.trans (le_max_right R₃ R₄)))
      (p4RestrictTranscript E₁ p₁) (p4RestrictTranscript E₂ p₂) hE₁' hE₂'
      (p4RestrictNorm F₁ p₁) (p4RestrictNorm F₂ p₂) hF₁' hF₂'

end ProjectiveTwistorEinsteinGerms.Cards

end
