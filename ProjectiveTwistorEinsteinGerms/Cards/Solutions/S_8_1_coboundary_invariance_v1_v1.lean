module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_coboundary_invariance_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stored_tuple_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_to_launch_forgetful_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_universal_comparison_any_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_source_comparison_coherence
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Proof of `T_8_1_coboundary_invariance_v1`

Stage-1 proof (zero `Closed.C_*` imports) establishing coboundary invariance of the canonical
dictionary, fixed-rule finite execution, stored jets, analytic outputs, and the identity
contact-affine comparison `P81SourceComparison.identity`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

private instance (s : StoredRayComponent) : NormedSpace ℂ (StoredRayArgument s) := by
  cases s <;> first
  | exact (inferInstance : NormedSpace ℂ P9Pt)
  | exact (inferInstance : NormedSpace ℂ MPt)
  | exact (inferInstance : NormedSpace ℂ (MPt × K5Dir))
  | exact (inferInstance : NormedSpace ℂ (P9Pt × ℂ))

private instance (s : StoredRayComponent) : FiniteDimensional ℂ (StoredRayArgument s) := by
  cases s <;> first
  | exact (inferInstance : FiniteDimensional ℂ P9Pt)
  | exact (inferInstance : FiniteDimensional ℂ MPt)
  | exact (inferInstance : FiniteDimensional ℂ (MPt × K5Dir))
  | exact (inferInstance : FiniteDimensional ℂ (P9Pt × ℂ))

private theorem coboundary_records_eq (hContour : T_3_1_residue_contour_rep_independent)
    {a₁ a₂ : OriginalInputRep} (ha₁ : IsOriginalInput a₁) (ha₂ : IsOriginalInput a₂)
    (heq : OriginalInputEquiv a₁ a₂) :
    generationPlus a₁ = generationPlus a₂ ∧ generationMinus a₁ = generationMinus a₂ := by
  obtain ⟨_, _, _, hp⟩ := hContour.1.1 a₁.1.1 a₁.1.2.1 a₁.1.2.2 a₂.1.1 a₂.1.2.1 a₂.1.2.2
    ha₁.1 ha₂.1 heq.1
  obtain ⟨_, _, _, hm⟩ := hContour.2.1 a₁.2.1 a₁.2.2.1 a₁.2.2.2 a₂.2.1 a₂.2.2.1 a₂.2.2.2
    ha₁.2 ha₂.2 heq.2
  exact ⟨funext hp, funext hm⟩

private theorem fixedCompAt {k : ℕ} {U : Set (GenerationParam k)} {R : ℝ}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (s : StoredRayComponent) (h : StoredRayAnalyticOn U R D Y s)
    {p : GenerationParam k} (hp : p ∈ U) (hR : 0 ≤ R) {x : StoredRayArgument s}
    (hx : x ∈ D.parent s) :
    AnalyticAt ℂ (fun z : ℂ × StoredRayArgument s => Y p z.1 s z.2) (0, x) := by
  have hall : componentAnalyticOn U R (D.parent s) (fun q ε => Y q ε s) := by
    cases s <;> exact h
  have hpair : AnalyticAt ℂ (fun z : ℂ × StoredRayArgument s => (p, z)) (0, x) :=
    analyticAt_const.prod analyticAt_id
  exact (hall (p, 0, x) ⟨hp, Metric.mem_closedBall_self hR, hx⟩).comp hpair

private theorem ampCoeffAnalyticAt (hc : T_6_amp_coeff_spatial_deriv)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : ℕ) (Y : ℂ × E → ℂ) (x : E) (hx : AnalyticAt ℂ Y (0, x)) :
    AnalyticAt ℂ (fun y => ampTaylorCoeff (fun ε => Y (ε, y)) N) x := by
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff.mp hx.eventually_analyticAt
  have rect : AnalyticOnNhd ℂ Y (Metric.ball (0 : ℂ) r ×ˢ Metric.ball x r) := by
    rintro ⟨ε, y⟩ ⟨he, hy⟩
    exact ball (by rw [Prod.dist_eq]; exact max_lt he hy)
  exact (hc E _ r Y Metric.isOpen_ball hr rect).1 N x (Metric.mem_ball_self hr)

private theorem eqOn_closedBall_of_same_ampTaylor (hTaylor : T_6_3_taylor_hasSum)
    {Tc : ℝ} (hTc : 0 < Tc) {f₁ f₂ : ℂ → ℂ}
    (hd₁ : DifferentiableOn ℂ f₁ (Metric.ball (0 : ℂ) Tc))
    (hc₁ : ContinuousOn f₁ (Metric.closedBall (0 : ℂ) Tc))
    (hd₂ : DifferentiableOn ℂ f₂ (Metric.ball (0 : ℂ) Tc))
    (hc₂ : ContinuousOn f₂ (Metric.closedBall (0 : ℂ) Tc))
    (hCoeff : ∀ N : ℕ, ampTaylorCoeff f₁ N = ampTaylorCoeff f₂ N) :
    ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, f₁ ε = f₂ ε := by
  have hBall : ∀ z ∈ Metric.ball (0 : ℂ) Tc, f₁ z = f₂ z := by
    intro z hz
    have hzn : ‖z‖ < Tc := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have h1 := hTaylor ℂ f₁ Tc z hd₁ hzn
    have h2 := hTaylor ℂ f₂ Tc z hd₂ hzn
    have hFun : (fun n : ℕ => z ^ n • ampTaylorCoeff f₁ n) =
        (fun n : ℕ => z ^ n • ampTaylorCoeff f₂ n) := by
      funext n
      rw [hCoeff n]
    rw [hFun] at h1
    exact h1.unique h2
  intro ε hε
  have hεn : ‖ε‖ ≤ Tc := by simpa [Metric.mem_closedBall, dist_zero_right] using hε
  by_cases hlt : ‖ε‖ < Tc
  · exact hBall ε (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
  · let c : ℕ → ℝ := fun n => 1 - ((n + 2 : ℝ))⁻¹
    let seq : ℕ → ℂ := fun n => (c n : ℂ) * ε
    have hcpos (n : ℕ) : 0 ≤ c n := by
      have h2 : (1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
      have hinv : ((n + 2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
      dsimp only [c]
      linarith
    have hclt (n : ℕ) : c n < 1 := by
      have hpos : (0 : ℝ) < ((n + 2 : ℝ))⁻¹ := inv_pos.mpr (by positivity)
      dsimp only [c]
      linarith
    have hSeqBall (n : ℕ) : seq n ∈ Metric.ball (0 : ℂ) Tc := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖seq n‖ = c n * ‖ε‖ := by
        dsimp only [seq]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcpos n)]
      rw [hnorm]
      have hεpos : 0 < ‖ε‖ := lt_of_lt_of_le hTc (not_lt.mp hlt)
      calc c n * ‖ε‖ < 1 * ‖ε‖ := mul_lt_mul_of_pos_right (hclt n) hεpos
        _ = ‖ε‖ := one_mul _
        _ ≤ Tc := hεn
    have hSeqClosed (n : ℕ) : seq n ∈ Metric.closedBall (0 : ℂ) Tc :=
      Metric.ball_subset_closedBall (hSeqBall n)
    have hTendC : Tendsto c atTop (𝓝 (1 : ℝ)) := by
      have hInv : Tendsto (fun n : ℕ => ((n + 2 : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hInv
    have hTendSeq : Tendsto seq atTop (𝓝 ε) := by
      have h1 : Tendsto (fun n => (c n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hTendC
      simpa only [one_mul] using h1.mul tendsto_const_nhds
    have hWithin : Tendsto seq atTop (𝓝[Metric.closedBall (0 : ℂ) Tc] ε) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTendSeq
        (Eventually.of_forall hSeqClosed)
    have ht1 : Tendsto (fun n => f₁ (seq n)) atTop (𝓝 (f₁ ε)) := (hc₁ ε hε).tendsto.comp hWithin
    have ht2 : Tendsto (fun n => f₂ (seq n)) atTop (𝓝 (f₂ ε)) := (hc₂ ε hε).tendsto.comp hWithin
    have heqSeq : (fun n => f₁ (seq n)) = (fun n => f₂ (seq n)) :=
      funext fun n => hBall (seq n) (hSeqBall n)
    rw [heqSeq] at ht1
    exact tendsto_nhds_unique ht1 ht2

/-- Proof of `T_8_1_coboundary_invariance_v1` from ten closed Stage-1 theorem cards. -/
theorem S_8_1_coboundary_invariance_v1_v1
    (hContour : T_3_1_residue_contour_rep_independent)
    (hStagePre : T_5_9_stage_prefix_determination_v1)
    (hTuplePre : T_5_9_stored_tuple_prefix_determination_v1)
    (hForget : T_5_9_to_launch_forgetful_v1)
    (hUnivComp : T_6_3_universal_comparison_any_presentation_v1)
    (hFormalComp : T_6_3_metric_coefficient_comparison)
    (hSpatial : T_6_amp_coeff_spatial_deriv)
    (hReadCoeff : T_6_jet_coeff_trunc_formula)
    (hTaylor : T_6_3_taylor_hasSum)
    (hCoherence : T_8_1_source_comparison_coherence) :
    T_8_1_coboundary_invariance_v1 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Canonical dictionary and first-lift invariance
    intro a₁ a₂ ha₁ ha₂ heq
    obtain ⟨hp, hm⟩ := coboundary_records_eq hContour ha₁ ha₂ heq
    have hInitP : generationInitialPlus a₁ = generationInitialPlus a₂ := by
      unfold generationInitialPlus
      rw [hp]
    have hInitM : generationInitialMinus a₁ = generationInitialMinus a₂ := by
      unfold generationInitialMinus
      rw [hm]
    have hFirst : p59FirstLiftLog a₁ = p59FirstLiftLog a₂ := by
      funext i j z
      unfold p59FirstLiftLog p59OriginalSpinPair
      rw [hp, hm]
    exact ⟨hp, hm, hInitP, hInitM, hFirst⟩
  · -- Part (2): Fixed-rule finite stage, stored tuple, and formal metric invariance
    intro P hP Λ a₁ a₂ ha₁ ha₂ heq E₁ E₂ hE₁ hE₂
    obtain ⟨hp, hm⟩ := coboundary_records_eq hContour ha₁ ha₂ heq
    have hAll : ∀ r : ℕ, generationPlus a₁ r = generationPlus a₂ r ∧
        generationMinus a₁ r = generationMinus a₂ r :=
      fun r => ⟨congrFun hp r, congrFun hm r⟩
    refine ⟨fun N d => ?_, fun F₁ F₂ hF₁ hF₂ => ⟨fun N d => ?_, fun N i j d => ?_⟩⟩
    · obtain ⟨R, hR⟩ := hStagePre P hP N d
      exact hR Λ a₁ a₂ ha₁ ha₂ (fun r _ => hAll r) E₁ E₂ hE₁ hE₂
    · obtain ⟨R, hR⟩ := hTuplePre P hP N d
      exact (hR Λ a₁ a₂ ha₁ ha₂ (fun r _ => hAll r) E₁ E₂ hE₁ hE₂ F₁ F₂ hF₁ hF₂).2
    · have h0F₁ : (0 : GenerationParam 0) ∈ F₁.nearby := hF₁.1.2.1 (Set.mem_singleton 0)
      have h0F₂ : (0 : GenerationParam 0) ∈ F₂.nearby := hF₂.1.2.1 (Set.mem_singleton 0)
      obtain ⟨hM₁, hN₁, hE₁m, hR₁⟩ := (hF₁.2.2 N 0 h0F₁).2.1
      obtain ⟨hM₂, hN₂, hE₂m, hR₂⟩ := (hF₂.2.2 N 0 h0F₂).2.1
      dsimp only [singleGenerationInput] at hE₁m hE₂m hR₁ hR₂
      change FormalNormalMetric.IsMarkedMetric (F₁.formalMetric N 0) at hM₁
      change FormalNormalMetric.IsMarkedMetric (F₂.formalMetric N 0) at hM₂
      have hEqRec : ∀ (r : ℕ) (u : FiniteCurvature.ProjectionRow r),
          recordOver (F₁.formalMetric N 0) (generationFormalLambda N Λ) r u =
            recordOver (F₂.formalMetric N 0) (generationFormalLambda N Λ) r u := by
        intro r u
        rw [hR₁ r u, hR₂ r u]
        have hpair : (fun m => (generationPlus a₁ m, generationMinus a₁ m)) =
            (fun m => (generationPlus a₂ m, generationMinus a₂ m)) := by
          funext m
          exact Prod.ext (hAll m).1 (hAll m).2
        rw [hpair]
      simpa using hFormalComp N (JetAlgebra N) (AlgHom.id ℂ (JetAlgebra N))
        (generationFormalLambda N Λ) (F₂.formalMetric N 0) (F₁.formalMetric N 0)
        hM₂ hN₂ hE₂m hM₁ hN₁ hE₁m hEqRec i j d
  · -- Part (3): Family-level literal transfer, exact analytic equality, and identity comparison
    intro P hP k a₁ a₂ ha₁ ha₂ ⟨hBase, hRet, hLab, hEquiv⟩
    have hRecPt : ∀ p ∈ a₁.base,
        generationPlus (a₁.input p) = generationPlus (a₂.input p) ∧
        generationMinus (a₁.input p) = generationMinus (a₂.input p) := by
      intro p hp
      have hp2 : p ∈ a₂.base := hBase ▸ hp
      exact coboundary_records_eq hContour (ha₁.2.2.2.2.1 p hp) (ha₂.2.2.2.2.1 p hp2) (hEquiv p hp)
    have hCartanIff : ∀ W : CartanGenerationWitness k,
        IsCartanGenerationWitness P a₁ W ↔ IsCartanGenerationWitness P a₂ W := by
      intro W
      unfold IsCartanGenerationWitness
      rw [hBase, hLab]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        refine ⟨h1, h2, h3, h4, h5, fun p hp ε hε => ?_⟩
        obtain ⟨hpP, hpM⟩ := hRecPt p (hBase.symm ▸ hp)
        have h6p := h6 p hp ε hε
        rw [hpP, hpM] at h6p
        exact h6p
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        refine ⟨h1, h2, h3, h4, h5, fun p hp ε hε => ?_⟩
        obtain ⟨hpP, hpM⟩ := hRecPt p (hBase.symm ▸ hp)
        have h6p := h6 p hp ε hε
        rw [← hpP, ← hpM] at h6p
        exact h6p
    have hProp61Iff : ∀ (Tb Tin : ℝ) (W : CartanGenerationWitness k),
        IsProp61AnalyticWitness P a₁ Tb Tin W ↔ IsProp61AnalyticWitness P a₂ Tb Tin W := by
      intro Tb Tin W
      unfold IsProp61AnalyticWitness
      rw [hBase]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨h1, h2, h3, h4, (hCartanIff W).1 h5,
          fun t ht1 ht2 => (hCartanIff { W with Tb := t }).1 (h6 t ht1 ht2), h7, h8⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨h1, h2, h3, h4, (hCartanIff W).2 h5,
          fun t ht1 ht2 => (hCartanIff { W with Tb := t }).2 (h6 t ht1 ht2), h7, h8⟩
    have hLaunchIff : ∀ (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
        IsLaunchAnalyticNormalization P a₁ W B ↔ IsLaunchAnalyticNormalization P a₂ W B := by
      intro W B
      unfold IsLaunchAnalyticNormalization
      rw [hBase, hRet, hLab]
    have hUnifIff : ∀ (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
        (ℓ ℓMax K Cc : ℝ),
        IsUniformAnalyticNormalization P a₁ W B ℓ ℓMax K Cc ↔
          IsUniformAnalyticNormalization P a₂ W B ℓ ℓMax K Cc := by
      intro W B ℓ ℓMax K Cc
      unfold IsUniformAnalyticNormalization HasCanonicalSectionPreservation
        HasStoredTwoSidedInversesAndCocycles
      rw [hLaunchIff W B, hRet, hLab]
    refine ⟨hCartanIff, hProp61Iff, hLaunchIff, hUnifIff, ?_⟩
    intro E₁ F₁ W₁ W₂ B₁ B₂ hE₁ hF₁ hW₁ hB₁ hW₂ hB₂ p hp
    have hLaunchE₁ : HasSec5ExecutionTranscript P a₁ E₁ := hForget.1 P k a₁ E₁ hE₁
    have hLaunchF₁ : IsLaunchFiniteSourceNormalization P a₁ E₁ F₁ := hForget.2 P k a₁ E₁ F₁ hF₁
    have hW₂_a₁ : IsCartanGenerationWitness P a₁ W₂ := (hCartanIff W₂).2 hW₂
    have hB₂_a₁ : IsLaunchAnalyticNormalization P a₁ W₂ B₂ := (hLaunchIff W₂ B₂).2 hB₂
    have hAgree₁ : StoredTupleAgreementStrictV2 a₁ F₁ B₁ :=
      hUnivComp P hP k a₁ E₁ W₁ F₁ B₁ ha₁ hLaunchE₁ hW₁ hLaunchF₁ hB₁
    have hAgree₂ : StoredTupleAgreementStrictV2 a₁ F₁ B₂ :=
      hUnivComp P hP k a₁ E₁ W₂ F₁ B₂ ha₁ hLaunchE₁ hW₂_a₁ hLaunchF₁ hB₂_a₁
    obtain ⟨X₁, _, _, hExt₁, _, _, _, _, _, _⟩ := hAgree₁
    obtain ⟨X₂, _, _, hExt₂, _, _, _, _, _, _⟩ := hAgree₂
    obtain ⟨_, hBuf1, hTc1, _, hCoreSub1, hAnal1, hDiff1, _, _⟩ := hB₁
    obtain ⟨_, hDir1, _, hChartOpen1, hTube1, _, _, _, hMarg1⟩ := hBuf1
    obtain ⟨_, _, hSpec1⟩ := hMarg1
    obtain ⟨_, hBuf2, hTc2, _, hCoreSub2, hAnal2, hDiff2, _, _⟩ := hB₂
    obtain ⟨_, hDir2, _, hChartOpen2, hTube2, _, _, _, hMarg2⟩ := hBuf2
    obtain ⟨_, _, hSpec2⟩ := hMarg2
    have hpF₁ : p ∈ F₁.nearby := hp.1.1
    have hpB₁ : p ∈ B₁.nearby := hp.1.2
    have hpB₂ : p ∈ B₂.nearby := hp.2
    have hTcMin : 1 < min B₁.Tc B₂.Tc := lt_min hTc1 hTc2
    have hTcPos : 0 < min B₁.Tc B₂.Tc := lt_trans zero_lt_one hTcMin
    have hEqNear : ∀ (s : StoredRayComponent) (x : StoredRayArgument s), x ∈ StoredSkyCore s →
        ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ B₁.D.core s ∩ B₂.D.core s ∧
          ∀ y ∈ Metric.ball x r, ∀ ε ∈ Metric.closedBall (0 : ℂ) (min B₁.Tc B₂.Tc),
            B₁.Y p ε s y = B₂.Y p ε s y := by
      intro s x hx
      have hCore1Open : IsOpen (B₁.D.core s) := (hSpec1 s).2.1
      have hCore2Open : IsOpen (B₂.D.core s) := (hSpec2 s).2.1
      have hx1 : x ∈ B₁.D.core s := hCoreSub1 s hx
      have hx2 : x ∈ B₂.D.core s := hCoreSub2 s hx
      obtain ⟨r, hr, hBallSub⟩ := Metric.isOpen_iff.mp (hCore1Open.inter hCore2Open) x ⟨hx1, hx2⟩
      refine ⟨r, hr, hBallSub, fun y hy => ?_⟩
      have hCoeffEq : ∀ N : ℕ,
          ampTaylorCoeff (fun ε => B₁.Y p ε s y) N = ampTaylorCoeff (fun ε => B₂.Y p ε s y) N := by
        intro N
        obtain ⟨V₁, hV₁Open, hV₁Core, hV₁Sub, hV₁Eq⟩ := hExt₁.1 N s
        obtain ⟨V₂, hV₂Open, hV₂Core, hV₂Sub, hV₂Eq⟩ := hExt₂.1 N s
        have hpx1 : (p, x) ∈ V₁ := hV₁Core ⟨⟨hpF₁, hpB₁⟩, hx⟩
        have hpx2 : (p, x) ∈ V₂ := hV₂Core ⟨⟨hpF₁, hpB₂⟩, hx⟩
        have hSliceOpen : IsOpen {z : StoredRayArgument s | (p, z) ∈ V₁ ∩ V₂} :=
          (hV₁Open.inter hV₂Open).preimage (continuous_const.prodMk continuous_id)
        have hGerm : (fun z => ampTaylorCoeff (fun ε => B₁.Y p ε s z) N) =ᶠ[𝓝 x]
            (fun z => ampTaylorCoeff (fun ε => B₂.Y p ε s z) N) := by
          filter_upwards [hSliceOpen.mem_nhds ⟨hpx1, hpx2⟩] with z hz
          have h1z : X₁ N p s z = F₁.X N p s z := hV₁Eq hz.1
          have h2z : X₂ N p s z = F₁.X N p s z := hV₂Eq hz.2
          have h1t : X₁ N p s z = jetTrunc N (fun ε => B₁.Y p ε s z) :=
            hExt₁.2 N p ⟨hpF₁, hpB₁⟩ s z (hV₁Sub hz.1).2.2
          have h2t : X₂ N p s z = jetTrunc N (fun ε => B₂.Y p ε s z) :=
            hExt₂.2 N p ⟨hpF₁, hpB₂⟩ s z (hV₂Sub hz.2).2.2
          have hTruncEq : jetTrunc N (fun ε => B₁.Y p ε s z) =
              jetTrunc N (fun ε => B₂.Y p ε s z) :=
            h1t.symm.trans (h1z.trans (h2z.symm.trans h2t))
          have hC1 : jetCoeff N (jetTrunc N (fun ε => B₁.Y p ε s z)) N =
              ampTaylorCoeff (fun ε => B₁.Y p ε s z) N := by
            simp only [hReadCoeff N _ N, le_rfl, ↓reduceIte]
          have hC2 : jetCoeff N (jetTrunc N (fun ε => B₂.Y p ε s z)) N =
              ampTaylorCoeff (fun ε => B₂.Y p ε s z) N := by
            simp only [hReadCoeff N _ N, le_rfl, ↓reduceIte]
          rw [← hC1, ← hC2, hTruncEq]
        have hAn1 : AnalyticOnNhd ℂ (fun z => ampTaylorCoeff (fun ε => B₁.Y p ε s z) N)
            (Metric.ball x r) := by
          intro z hz
          have hzPar : z ∈ B₁.D.parent s := (hSpec1 s).2.2.1 (hBallSub hz).1
          exact ampCoeffAnalyticAt hSpatial N (fun v => B₁.Y p v.1 s v.2) z
            (fixedCompAt s (hAnal1 s) hpB₁ (le_of_lt (lt_trans zero_lt_one hTc1)) hzPar)
        have hAn2 : AnalyticOnNhd ℂ (fun z => ampTaylorCoeff (fun ε => B₂.Y p ε s z) N)
            (Metric.ball x r) := by
          intro z hz
          have hzPar : z ∈ B₂.D.parent s := (hSpec2 s).2.2.1 (hBallSub hz).2
          exact ampCoeffAnalyticAt hSpatial N (fun v => B₂.Y p v.1 s v.2) z
            (fixedCompAt s (hAnal2 s) hpB₂ (le_of_lt (lt_trans zero_lt_one hTc2)) hzPar)
        exact hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2
          (convex_ball x r).isPreconnected (Metric.mem_ball_self hr) hGerm hy
      have hyPar1 : y ∈ B₁.D.parent s := (hSpec1 s).2.2.1 (hBallSub hy).1
      have hyPar2 : y ∈ B₂.D.parent s := (hSpec2 s).2.2.1 (hBallSub hy).2
      obtain ⟨hd1, hc1⟩ := hDiff1 p hpB₁ s y hyPar1
      obtain ⟨hd2, hc2⟩ := hDiff2 p hpB₂ s y hyPar2
      exact eqOn_closedBall_of_same_ampTaylor hTaylor hTcPos
        (hd1.mono (Metric.ball_subset_ball (min_le_left _ _)))
        (hc1.mono (Metric.closedBall_subset_closedBall (min_le_left _ _)))
        (hd2.mono (Metric.ball_subset_ball (min_le_right _ _)))
        (hc2.mono (Metric.closedBall_subset_closedBall (min_le_right _ _)))
        hCoeffEq
    refine ⟨hEqNear, fun i => ?_⟩
    have hUOpen : IsOpen (B₁.D.chart i ∩ B₂.D.chart i) := (hChartOpen1 i).inter (hChartOpen2 i)
    refine ⟨hUOpen, ?_⟩
    have hId := hCoherence.2.2.1 (B₁.D.chart i ∩ B₂.D.chart i) hUOpen k5AlphaCLM
    refine ⟨hId.1, hId.2.1, hId.2.2, fun j z hz => ?_⟩
    have hOneMin : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) (min B₁.Tc B₂.Tc) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_one]
      exact le_of_lt hTcMin
    have hzCoreC (q : Fin 5) : z ∈ StoredSkyCore (.contact i j q) := hz
    have hzCoreM (inv : Bool) : z ∈ StoredSkyCore (.multiplier i j inv) := hz
    have hzCoreO (inv : Bool) (b c : Fin 2) : z ∈ StoredSkyCore (.optical i j inv b c) := hz
    have hzCoreCa (q : Fin 2) : z ∈ StoredSkyCore (.cauchy i q) := hz.1
    have hzCoreAff (q : Fin 6) : (z, (0 : ℂ)) ∈ StoredSkyCore (.affine i j q) := ⟨hz, rfl⟩
    have hzChart1 : z ∈ B₁.D.chart i := by
      obtain ⟨δ, hδ, hTube⟩ := hTube1
      apply hTube i
      refine ⟨?_, ?_, ?_, lt_of_le_of_lt hz.1.2.1 hDir1, lt_of_le_of_lt hz.1.2.2 hDir1⟩
      · rw [hz.1.1.1]; simpa using hδ
      · rw [hz.1.1.2.1]; simpa using hδ
      · rw [hz.1.1.2.2]; simpa using hδ
    have hzChart2 : z ∈ B₂.D.chart i := by
      obtain ⟨δ, hδ, hTube⟩ := hTube2
      apply hTube i
      refine ⟨?_, ?_, ?_, lt_of_le_of_lt hz.1.2.1 hDir2, lt_of_le_of_lt hz.1.2.2 hDir2⟩
      · rw [hz.1.1.1]; simpa using hδ
      · rw [hz.1.1.2.1]; simpa using hδ
      · rw [hz.1.1.2.2]; simpa using hδ
    have hEvContact : ∀ᶠ w in 𝓝 z,
        storedPoint (B₁.Y p 1) i j w = storedPoint (B₂.Y p 1) i j w := by
      have hAllQ : ∀ q : Fin 5, ∀ᶠ w in 𝓝 z,
          B₁.Y p 1 (.contact i j q) w = B₂.Y p 1 (.contact i j q) w := by
        intro q
        obtain ⟨r, hr, _, hEq⟩ := hEqNear (.contact i j q) z (hzCoreC q)
        exact Metric.eventually_nhds_iff.mpr ⟨r, hr, fun w hw => hEq w hw 1 hOneMin⟩
      filter_upwards [eventually_all.mpr hAllQ] with w hw
      funext q
      exact hw q
    have hEvMult : ∀ᶠ w in 𝓝 z, ∀ inv : Bool,
        B₁.Y p 1 (.multiplier i j inv) w = B₂.Y p 1 (.multiplier i j inv) w := by
      apply eventually_all.mpr
      intro inv
      obtain ⟨r, hr, _, hEq⟩ := hEqNear (.multiplier i j inv) z (hzCoreM inv)
      exact Metric.eventually_nhds_iff.mpr ⟨r, hr, fun w hw => hEq w hw 1 hOneMin⟩
    have hEvOpt : ∀ᶠ w in 𝓝 z, ∀ inv : Bool,
        storedOptical (B₁.Y p 1) i j inv w = storedOptical (B₂.Y p 1) i j inv w := by
      have hAllO : ∀ inv : Bool, ∀ b c : Fin 2, ∀ᶠ w in 𝓝 z,
          B₁.Y p 1 (.optical i j inv b c) w = B₂.Y p 1 (.optical i j inv b c) w := by
        intro inv b c
        obtain ⟨r, hr, _, hEq⟩ := hEqNear (.optical i j inv b c) z (hzCoreO inv b c)
        exact Metric.eventually_nhds_iff.mpr ⟨r, hr, fun w hw => hEq w hw 1 hOneMin⟩
      filter_upwards [eventually_all.mpr fun inv =>
        eventually_all.mpr fun b => eventually_all.mpr fun c => hAllO inv b c] with w hw inv
      ext b c
      exact hw inv b c
    have hEvCauchy : ∀ᶠ w in 𝓝 z, ∀ q : Fin 2,
        B₁.Y p 1 (.cauchy i q) w = B₂.Y p 1 (.cauchy i q) w := by
      apply eventually_all.mpr
      intro q
      obtain ⟨r, hr, _, hEq⟩ := hEqNear (.cauchy i q) z (hzCoreCa q)
      exact Metric.eventually_nhds_iff.mpr ⟨r, hr, fun w hw => hEq w hw 1 hOneMin⟩
    have hEvAff : ∀ᶠ u in 𝓝 (z, (0 : ℂ)),
        storedAffine (B₁.Y p 1) i j u = storedAffine (B₂.Y p 1) i j u := by
      have hAllA : ∀ q : Fin 6, ∀ᶠ u in 𝓝 (z, (0 : ℂ)),
          B₁.Y p 1 (.affine i j q) u = B₂.Y p 1 (.affine i j q) u := by
        intro q
        obtain ⟨r, hr, _, hEq⟩ := hEqNear (.affine i j q) (z, (0 : ℂ)) (hzCoreAff q)
        exact Metric.eventually_nhds_iff.mpr ⟨r, hr, fun u hu => hEq u hu 1 hOneMin⟩
      filter_upwards [eventually_all.mpr hAllA] with u hu
      exact Prod.ext (funext fun q => hu q.castSucc) (hu (Fin.last 5))
    obtain ⟨rAff, hrAff, hAffBall⟩ := Metric.eventually_nhds_iff.mp hEvAff
    have hEvAll : ∀ᶠ w in 𝓝 z,
        w ∈ B₁.D.chart i ∩ B₂.D.chart i ∧
        w ∈ Metric.ball z rAff ∧
        storedPoint (B₁.Y p 1) i j w = storedPoint (B₂.Y p 1) i j w ∧
        (∀ inv : Bool, B₁.Y p 1 (.multiplier i j inv) w = B₂.Y p 1 (.multiplier i j inv) w) ∧
        (∀ inv : Bool, storedOptical (B₁.Y p 1) i j inv w = storedOptical (B₂.Y p 1) i j inv w) ∧
        (∀ q : Fin 2, B₁.Y p 1 (.cauchy i q) w = B₂.Y p 1 (.cauchy i q) w) := by
      filter_upwards [hUOpen.mem_nhds ⟨hzChart1, hzChart2⟩,
        Metric.ball_mem_nhds z hrAff, hEvContact, hEvMult, hEvOpt, hEvCauchy]
        with w hwU hwR hwC hwM hwO hwCa
      exact ⟨hwU, hwR, hwC, hwM, hwO, hwCa⟩
    obtain ⟨rW, hrW, hWBall⟩ := Metric.eventually_nhds_iff.mp hEvAll
    refine ⟨Metric.ball z rW, rAff, Metric.isOpen_ball, Metric.mem_ball_self hrW,
      fun w hw => (hWBall hw).1, hrAff, fun w hw => ?_⟩
    obtain ⟨hwU, hwR, hwC, hwM, hwO, hwCa⟩ := hWBall hw
    refine ⟨rfl, hwC, hwM, hwO, hwCa, fun t ht => ?_⟩
    have hdist : dist (w, t) (z, (0 : ℂ)) < rAff := by
      rw [Prod.dist_eq]
      exact max_lt hwR (by simpa [Metric.mem_ball] using ht)
    exact ⟨hId.2.2 ⟨hwU, Set.mem_univ t⟩, hAffBall hdist⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
