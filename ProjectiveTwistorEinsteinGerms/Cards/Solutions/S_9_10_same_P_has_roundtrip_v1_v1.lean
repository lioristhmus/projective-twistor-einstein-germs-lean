module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_same_P_has_roundtrip_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_canonical_transcript_adjacent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stored_tuple_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_six_component_section_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_family_uniform_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_prescribed_stored_representative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_to_launch_forgetful_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_universal_comparison_any_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_six_component_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr

/-!
# Solution Card: Same-Presentation Round-Trip Assembly (`S_9_10_same_P_has_roundtrip_v1_v1`)

Thin assembly proving `HasSinglePRoundTrip P` for any fixed `IsP59RepairPresentation P` supplied
with canonical-readout V3/fixed-rule/non-circular §5 execution transcripts, combining the
monotone tube shrinking of `T_5_9_fixed_rule_canonical_transcript_adjacent_v1.2`, finite-prefix
determination, §6 Cartan/analytic/six-component comparison, and Theorem 2.4 ray round-trip bridge.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- Restrict a `k`-parameter §5 execution transcript to the `k = 0` fiber at `p`. -/
private def s1a0RestrictTranscript {k : ℕ} (E : Sec5ExecutionTranscript k)
    (p : GenerationParam k) : Sec5ExecutionTranscript 0 where
  stage := fun N _ => E.stage N p
  readout := fun N _ => E.readout N p
  zeroLift := fun N _ => E.zeroLift N p
  trial := fun N _ => E.trial N p
  trialReadout := fun N _ => E.trialReadout N p
  beforeConstant := fun N _ => E.beforeConstant N p
  beforeConstantReadout := fun N _ => E.beforeConstantReadout N p

/-- Restrict a `k`-parameter finite-side normalization to the `k = 0` fiber at `p`. -/
private def s1a0RestrictNorm {k : ℕ} (F : FiniteGenerationNormalization k)
    (p : GenerationParam k) : FiniteGenerationNormalization 0 where
  nearby := Set.univ
  domain := fun N _ => F.domain N p
  jointCore := fun N s => Set.univ ×ˢ (F.domain N p).core s
  X := fun N _ => F.X N p
  formalMetric := fun N _ => F.formalMetric N p

private theorem s1a0_single_isGenerationInput (Λ : ℂ) {a : OriginalInputRep}
    (ha : IsOriginalInput a) : IsGenerationInput (singleGenerationInput Λ a) :=
  ⟨isOpen_univ, isCompact_singleton, Set.singleton_nonempty 0, Set.subset_univ _,
    fun _ _ => ha, Or.inl rfl⟩

private theorem s1a0_restrict_fixedRule {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {p : GenerationParam k}
    (hp : p ∈ a.base) (hE : HasFixedRuleSec5Transcript P a E) :
    HasFixedRuleSec5Transcript P (singleGenerationInput (a.label p) (a.input p))
      (s1a0RestrictTranscript E p) := by
  refine ⟨⟨⟨⟨hE.1.1.1.1, hE.1.1.1.2.1, hE.1.1.1.2.2.1, fun _ _ => hE.1.1.1.2.2.2 p hp⟩,
      fun _ _ => hE.1.1.2 p hp⟩,
      fun _ _ => hE.1.2 p hp⟩,
    fun _ _ => hE.2.1 p hp,
    fun _ _ => hE.2.2.1 p hp,
    ⟨fun _ _ => hE.2.2.2.1.1 p hp, fun _ _ => hE.2.2.2.1.2 p hp⟩,
    fun _ _ => hE.2.2.2.2 p hp⟩

private theorem s1a0_restrict_fullNorm {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    {F : FiniteGenerationNormalization k} {p : GenerationParam k}
    (hp : p ∈ F.nearby) (hF : IsFullFiniteSourceNormalizationV2 P a E F) :
    IsFullFiniteSourceNormalizationV2 P (singleGenerationInput (a.label p) (a.input p))
      (s1a0RestrictTranscript E p) (s1a0RestrictNorm F p) := by
  refine ⟨⟨isOpen_univ, Set.subset_univ _, Set.subset_univ _⟩, fun N s => ?_,
    fun N _ _ => hF.2.2 N p hp⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hM⟩ := (hF.2.2 N p hp).1
  refine ⟨isOpen_univ.prod (hM s).2.1, ?_, fun z hz => ⟨trivial, hz.2⟩⟩
  intro z hz
  exact ⟨trivial, ((hF.2.1 N s).2.2 (p, z.2) ((hF.2.1 N s).2.1 ⟨hp, hz.2⟩)).2⟩

private theorem s1a0_prop61AnalyticWitness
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

/-- Proof of `T_9_10_same_P_has_roundtrip_v1` directly from 13 closed theorem cards. -/
theorem S_9_10_same_P_has_roundtrip_v1_v1
    (h_can : T_5_9_fixed_rule_canonical_transcript_adjacent_v1)
    (h_stagePre : T_5_9_stage_prefix_determination_v1)
    (h_tuplePre : T_5_9_stored_tuple_prefix_determination_v1)
    (h_sixSec : T_6_3_finite_six_component_section_v1)
    (h_prop61 : T_6_1_cartan_family_uniform_geometry_v1)
    (h_prop62 : T_6_2_prescribed_stored_representative_v1)
    (h_forget : T_5_9_to_launch_forgetful_v1)
    (h_univComp : T_6_3_universal_comparison_any_presentation_v1)
    (h_anSix : T_6_3_analytic_six_component_comparison_v1)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1)
    (hMetric : T_2_4_metric_level)
    (hRecog : T_4_3_ray_recognition)
    (hCongr : T_4_3_marked_einstein_germ_congr) :
    T_9_10_same_P_has_roundtrip_v1 := by
  intro P hP hCan
  have hP_gen : IsGenerationPresentation P := hP.1
  have hGen : ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      HasSinglePUnifiedGeneration P a := by
    intro k a ha
    obtain ⟨E₀, U, hCanOn, hV3₀, hFR₀, hNC₀⟩ := hCan a ha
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
    refine ⟨E, F, hV3, hFR, hNC, hFull, hSix, fun Tc Tb Tin hTc hTcTb hTbTin =>
      ⟨s1a0_prop61AnalyticWitness h_prop61 P a Tb Tin (hTc.trans hTcTb) hTbTin ha,
        fun W hW61 => ?_⟩⟩
    obtain ⟨B, ℓ, ℓMax, K, Cc, hBTc, hUnifB, hShrinkB⟩ :=
      h_prop62 Tc Tb Tin hTc hTcTb hTbTin P hP_gen k a ha W hW61
    have hAgree : StoredTupleAgreementStrictV2 a F B :=
      h_univComp P hP_gen k a E W F B ha hLaunchE hW61.2.2.2.2.1 hLaunchF hUnifB.1
    obtain ⟨hAnPt, hAnUnif⟩ := h_anSix.1 hP_gen ha hW61.2.2.2.2.1 hUnifB.1
    obtain ⟨hSixCompPt, hSixCompUnif, _⟩ :=
      h_anSix.2 hP_gen ha hLaunchE hW61.2.2.2.2.1 hFull hSixCore hUnifB.1 hAgree
    refine ⟨B, ℓ, ℓMax, K, Cc, hBTc, hUnifB, hShrinkB, hAgree,
      ⟨hAnUnif, hSixCompPt, hSixCompUnif⟩, fun p hp => ?_⟩
    refine ⟨hBridge.1 P k a W B ha hW61.2.2.2.2.1 hUnifB.1 p hp, ?_⟩
    obtain ⟨rB, hrBpos, hrBle, hAtEps, hSumEps⟩ := hAnPt p hp
    have hOne : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) B.Tc := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_one, hBTc]
      exact le_of_lt hTc
    obtain ⟨hσ0, hBall, _⟩ := hAtEps 1 hOne
    simp only [one_mul] at hBall
    exact ⟨rB, hrBpos, hrBle, hσ0, hBall, fun x hx q => (hSumEps x hx q).2⟩
  have hPrefix : HasSinglePFinitePrefixDetermination P := by
    intro N d
    obtain ⟨R₃, hR₃⟩ := h_stagePre P hP N d
    obtain ⟨R₄, hR₄⟩ := h_tuplePre P hP N d
    refine ⟨max R₃ R₄, ?_, ?_⟩
    · intro k₁ k₂ a₁ a₂ p₁ p₂ ha₁ ha₂ hp₁ hp₂ hΛ hMatch E₁ E₂ hE₁ hE₂
      have hE₁' := s1a0_restrict_fixedRule hp₁ hE₁
      have hE₂' : HasFixedRuleSec5Transcript P (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
          (s1a0RestrictTranscript E₂ p₂) := by
        rw [hΛ]
        exact s1a0_restrict_fixedRule hp₂ hE₂
      exact hR₃ (a₁.label p₁) (a₁.input p₁) (a₂.input p₂)
        (ha₁.2.2.2.2.1 p₁ hp₁) (ha₂.2.2.2.2.1 p₂ hp₂)
        (fun r hr => hMatch r (hr.trans (le_max_left R₃ R₄)))
        (s1a0RestrictTranscript E₁ p₁) (s1a0RestrictTranscript E₂ p₂) hE₁' hE₂'
    · intro k₁ k₂ a₁ a₂ p₁ p₂ ha₁ ha₂ hp₁ hp₂ hΛ hMatch E₁ E₂ hE₁ hE₂ F₁ F₂ hF₁ hF₂ hp₁N hp₂N
      have hE₁' := s1a0_restrict_fixedRule hp₁ hE₁
      have hE₂' : HasFixedRuleSec5Transcript P (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
          (s1a0RestrictTranscript E₂ p₂) := by
        rw [hΛ]
        exact s1a0_restrict_fixedRule hp₂ hE₂
      have hF₁' := s1a0_restrict_fullNorm hp₁N hF₁
      have hF₂' : IsFullFiniteSourceNormalizationV2 P
          (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
          (s1a0RestrictTranscript E₂ p₂) (s1a0RestrictNorm F₂ p₂) := by
        rw [hΛ]
        exact s1a0_restrict_fullNorm hp₂N hF₂
      exact hR₄ (a₁.label p₁) (a₁.input p₁) (a₂.input p₂)
        (ha₁.2.2.2.2.1 p₁ hp₁) (ha₂.2.2.2.2.1 p₂ hp₂)
        (fun r hr => hMatch r (hr.trans (le_max_right R₃ R₄)))
        (s1a0RestrictTranscript E₁ p₁) (s1a0RestrictTranscript E₂ p₂) hE₁' hE₂'
        (s1a0RestrictNorm F₁ p₁) (s1a0RestrictNorm F₂ p₂) hF₁' hF₂'
  refine ⟨hGen, fun Λ a ha => hGen 0 (singleGenerationInput Λ a) (s1a0_single_isGenerationInput Λ ha),
    hPrefix, ?_, ?_⟩
  · intro Λ g₀ hg₀
    obtain ⟨_, _, δ, ρ, hOrig⟩ := (hMetric Λ).2.1 g₀ hg₀
    let a₀ := singleGenerationInput Λ (germInput Λ g₀ δ ρ)
    have ha₀ : IsGenerationInput a₀ := s1a0_single_isGenerationInput Λ hOrig
    obtain ⟨hRecP, hRecM⟩ := hBridge.2 Λ g₀ hg₀ δ ρ hOrig
    refine ⟨δ, ρ, hOrig, hGen 0 a₀ ha₀, ?_⟩
    intro _ _ _ W B _ _ _ _ _ _ _ _ hW hUnifB
    have h0Mem : (0 : GenerationParam 0) ∈ B.nearby := hUnifB.1.1.2.1 (Set.mem_singleton 0)
    have hRay := hBridge.1 P 0 a₀ W B ha₀ hW.2.2.2.2.1 hUnifB.1 0 h0Mem
    obtain ⟨_, _, _, g, hgRec, hgUniq, hgEin, _, _, _, _, _, hgp, hgm, _, hUniqG, _⟩ := hRay
    change germPlusRecord Λ g = generationPlus (germInput Λ g₀ δ ρ) at hgp
    change germMinusRecord Λ g = generationMinus (germInput Λ g₀ δ ρ) at hgm
    obtain ⟨hIso1, hIso2⟩ := hUniqG g₀ hg₀ hRecP.symm hRecM.symm
    exact ⟨g, hgRec, hgUniq, hgEin, hIso1, hIso2, hgp.trans hRecP, hgm.trans hRecM⟩
  · intro Λ ι hι S hS
    have hRecS := hRecog Λ ι hι S hS
    refine ⟨hRecS.1.1, fun gS hgS => ?_⟩
    obtain ⟨gS₀, hgS₀Rec, hgS₀Ein⟩ := hRecS.1.1
    have hgSEin : IsMarkedEinsteinGerm Λ gS :=
      hCongr Λ gS gS₀ (hRecS.1.2 gS gS₀ hgS hgS₀Rec) hgS₀Ein
    obtain ⟨_, _, δ, ρ, hOrig⟩ := (hMetric Λ).2.1 gS hgSEin
    let aS := singleGenerationInput Λ (germInput Λ gS δ ρ)
    have haS : IsGenerationInput aS := s1a0_single_isGenerationInput Λ hOrig
    obtain ⟨hRecP, hRecM⟩ := hBridge.2 Λ gS hgSEin δ ρ hOrig
    refine ⟨hgSEin, δ, ρ, hOrig, hGen 0 aS haS, ?_⟩
    intro _ _ _ W B _ _ _ _ _ _ _ _ hW hUnifB
    have h0Mem : (0 : GenerationParam 0) ∈ B.nearby := hUnifB.1.1.2.1 (Set.mem_singleton 0)
    have hRay := hBridge.1 P 0 aS W B haS hW.2.2.2.2.1 hUnifB.1 0 h0Mem
    obtain ⟨_, _, _, g, hgRec, hgUniq, hgEin, _, _, _, _, _, hgp, hgm, _, hUniqG, hCompG⟩ := hRay
    change germPlusRecord Λ g = generationPlus (germInput Λ gS δ ρ) at hgp
    change germMinusRecord Λ g = generationMinus (germInput Λ gS δ ρ) at hgm
    obtain ⟨hIso1, hIso2⟩ := hUniqG gS hgSEin hRecP.symm hRecM.symm
    obtain ⟨hh₁, hh₂, hC1, hC2, hFaith1, hFaith2⟩ :=
      hCompG ι hι S hS gS hgS hRecP.symm hRecM.symm
    exact ⟨g, hgRec, hgUniq, hgEin, hIso1, hIso2, hgp.trans hRecP, hgm.trans hRecM,
      hh₁, hh₂, hC1, hC2, hFaith1, hFaith2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
