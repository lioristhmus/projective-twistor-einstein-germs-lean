module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_finite_source_execution_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_canonical_transcript_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_poisson_ideal_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_repair_lift_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stored_tuple_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_wfree_finite_norm_from_readout_v1

/-!
# Solution Card: Proposition 5.9 Final Milestone (`S_5_9_finite_source_execution_v1_v1`)

Thin non-circular assembly of `T_5_9_finite_source_execution_v1` exclusively from 6 Stage-1
`W`-free cards (`D1`, `D2`, `D3`, `D4`, `F4`, and `T_6_3_wfree_finite_norm_from_readout_v1`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology BigOperators

/-- Restrict a `k`-parameter §5 execution transcript to the `k = 0` fiber at `p`. -/
private def p59RestrictTranscript {k : ℕ} (E : Sec5ExecutionTranscript k)
    (p : GenerationParam k) : Sec5ExecutionTranscript 0 where
  stage := fun N _ => E.stage N p
  readout := fun N _ => E.readout N p
  zeroLift := fun N _ => E.zeroLift N p
  trial := fun N _ => E.trial N p
  trialReadout := fun N _ => E.trialReadout N p
  beforeConstant := fun N _ => E.beforeConstant N p
  beforeConstantReadout := fun N _ => E.beforeConstantReadout N p

/-- Restrict a `k`-parameter finite-side normalization to the `k = 0` fiber at `p`. -/
private def p59RestrictNorm {k : ℕ} (F : FiniteGenerationNormalization k)
    (p : GenerationParam k) : FiniteGenerationNormalization 0 where
  nearby := Set.univ
  domain := fun N _ => F.domain N p
  jointCore := fun N s => Set.univ ×ˢ (F.domain N p).core s
  X := fun N _ => F.X N p
  formalMetric := fun N _ => F.formalMetric N p

private theorem p59_single_isGenerationInput (Λ : ℂ) {a : OriginalInputRep}
    (ha : IsOriginalInput a) : IsGenerationInput (singleGenerationInput Λ a) :=
  ⟨isOpen_univ, isCompact_singleton, Set.singleton_nonempty 0, Set.subset_univ _,
    fun _ _ => ha, Or.inl rfl⟩

private theorem p59_restrict_fixedRule {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {p : GenerationParam k}
    (hp : p ∈ a.base) (hE : HasFixedRuleSec5Transcript P a E) :
    HasFixedRuleSec5Transcript P (singleGenerationInput (a.label p) (a.input p))
      (p59RestrictTranscript E p) := by
  refine ⟨⟨⟨⟨hE.1.1.1.1, hE.1.1.1.2.1, hE.1.1.1.2.2.1, fun _ _ => hE.1.1.1.2.2.2 p hp⟩,
      fun _ _ => hE.1.1.2 p hp⟩,
      fun _ _ => hE.1.2 p hp⟩,
    fun _ _ => hE.2.1 p hp,
    fun _ _ => hE.2.2.1 p hp,
    ⟨fun _ _ => hE.2.2.2.1.1 p hp, fun _ _ => hE.2.2.2.1.2 p hp⟩,
    fun _ _ => hE.2.2.2.2 p hp⟩

private theorem p59_restrict_fullNorm {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    {F : FiniteGenerationNormalization k} {p : GenerationParam k}
    (hp : p ∈ F.nearby) (hF : IsFullFiniteSourceNormalizationV2 P a E F) :
    IsFullFiniteSourceNormalizationV2 P (singleGenerationInput (a.label p) (a.input p))
      (p59RestrictTranscript E p) (p59RestrictNorm F p) := by
  refine ⟨⟨isOpen_univ, Set.subset_univ _, Set.subset_univ _⟩, fun N s => ?_,
    fun N _ _ => hF.2.2 N p hp⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hM⟩ := (hF.2.2 N p hp).1
  refine ⟨isOpen_univ.prod (hM s).2.1, ?_, fun z hz => ⟨trivial, hz.2⟩⟩
  intro z hz
  exact ⟨trivial, ((hF.2.1 N s).2.2 (p, z.2) ((hF.2.1 N s).2.1 ⟨hp, hz.2⟩)).2⟩

theorem S_5_9_finite_source_execution_v1_v1
    (h_can : T_5_9_fixed_rule_canonical_transcript_v1)
    (h_pois : T_5_9_poisson_ideal_filtration_v1)
    (h_repLift : T_5_9_repair_lift_filtration_v1)
    (h_stagePre : T_5_9_stage_prefix_determination_v1)
    (h_tuplePre : T_5_9_stored_tuple_prefix_determination_v1)
    (h_wfree : T_6_3_wfree_finite_norm_from_readout_v1) :
    T_5_9_finite_source_execution_v1 := by
  refine ⟨h_pois, ?_⟩
  obtain ⟨P, hP, hCan⟩ := h_can.1
  have hFam :
      ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
        ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
          HasFamilyUniformSec5TranscriptV3 P a F.nearby E ∧
          HasFixedRuleSec5Transcript P a E ∧
          IsFullFiniteSourceNormalizationV2 P a E F := by
    intro k a ha
    obtain ⟨E₀, U, hU_open, hret_U, hclU_base, hclU_comp, hV2₀, hSupp₀, hV3₀, hFR₀, hStageCan₀⟩ :=
      hCan a ha
    have hCanOn : HasCanonicalReadoutTranscriptOn P a U E₀ :=
      ⟨hU_open, hret_U, hclU_base, hclU_comp, hV2₀, hSupp₀, hStageCan₀⟩
    obtain ⟨E, F, hOn, _, hFull, δ, R, hMono, hEqShrink, _⟩ := h_wfree P hP a ha E₀ U hCanOn
    have hV3 : HasFamilyUniformSec5TranscriptV3 P a F.nearby E :=
      ⟨hOn.2.1, hOn.2.2.1, hOn.2.2.2.1, hOn.2.2.2.2.1, hOn.1, hOn.2.2.2.2.2⟩
    have hFR : HasFixedRuleSec5Transcript P a E := by
      rw [hEqShrink]
      exact (h_can.2 P a U E₀ δ R hV3₀ hFR₀ hMono).2.1
    exact ⟨E, F, hV3, hFR, hFull⟩
  refine ⟨P, hP, h_repLift P hP, ⟨hFam, fun Λ a ha => hFam 0 (singleGenerationInput Λ a)
    (p59_single_isGenerationInput Λ ha)⟩, fun N d => ?_⟩
  obtain ⟨R₃, hR₃⟩ := h_stagePre P hP N d
  obtain ⟨R₄, hR₄⟩ := h_tuplePre P hP N d
  refine ⟨max R₃ R₄, ?_, ?_⟩
  · intro k₁ k₂ a₁ a₂ p₁ p₂ ha₁ ha₂ hp₁ hp₂ hΛ hMatch E₁ E₂ hE₁ hE₂
    have hE₁' := p59_restrict_fixedRule hp₁ hE₁
    have hE₂' : HasFixedRuleSec5Transcript P (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
        (p59RestrictTranscript E₂ p₂) := by
      rw [hΛ]
      exact p59_restrict_fixedRule hp₂ hE₂
    exact hR₃ (a₁.label p₁) (a₁.input p₁) (a₂.input p₂)
      (ha₁.2.2.2.2.1 p₁ hp₁) (ha₂.2.2.2.2.1 p₂ hp₂)
      (fun r hr => hMatch r (hr.trans (le_max_left R₃ R₄)))
      (p59RestrictTranscript E₁ p₁) (p59RestrictTranscript E₂ p₂) hE₁' hE₂'
  · intro k₁ k₂ a₁ a₂ p₁ p₂ ha₁ ha₂ hp₁ hp₂ hΛ hMatch E₁ E₂ hE₁ hE₂ F₁ F₂ hF₁ hF₂ hp₁N hp₂N
    have hE₁' := p59_restrict_fixedRule hp₁ hE₁
    have hE₂' : HasFixedRuleSec5Transcript P (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
        (p59RestrictTranscript E₂ p₂) := by
      rw [hΛ]
      exact p59_restrict_fixedRule hp₂ hE₂
    have hF₁' := p59_restrict_fullNorm hp₁N hF₁
    have hF₂' : IsFullFiniteSourceNormalizationV2 P
        (singleGenerationInput (a₁.label p₁) (a₂.input p₂))
        (p59RestrictTranscript E₂ p₂) (p59RestrictNorm F₂ p₂) := by
      rw [hΛ]
      exact p59_restrict_fullNorm hp₂N hF₂
    exact hR₄ (a₁.label p₁) (a₁.input p₁) (a₂.input p₂)
      (ha₁.2.2.2.2.1 p₁ hp₁) (ha₂.2.2.2.2.1 p₂ hp₂)
      (fun r hr => hMatch r (hr.trans (le_max_right R₃ R₄)))
      (p59RestrictTranscript E₁ p₁) (p59RestrictTranscript E₂ p₂) hE₁' hE₂'
      (p59RestrictNorm F₁ p₁) (p59RestrictNorm F₂ p₂) hF₁' hF₂'

end ProjectiveTwistorEinsteinGerms.Cards

end
