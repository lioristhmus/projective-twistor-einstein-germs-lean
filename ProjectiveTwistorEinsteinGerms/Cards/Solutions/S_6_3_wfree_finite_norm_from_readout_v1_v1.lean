module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_wfree_finite_norm_from_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_finite_physical_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_rehit_optical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_source_to_physical_hit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_tube_shrink_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_finite_section_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_hit_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_moser_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_normal_dev_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_optics_geom_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_3_wfree_finite_norm_from_readout_v1`

Assembles the 9 already-closed Stage 1 Block I-B / I-C cards (`B1, B2, B3, B5b2, B5c, C1, C3a,
C3b, C4`) strictly without any Cartan witness `W` or nonlinear Einstein solver to turn a
canonical-readout family-uniform §5 transcript `(E₀, U)` into a tube-shrunk transcript `E` and
full Option B-2 finite normalizer `F` satisfying:
* `HasFamilyUniformSec5TranscriptOn P a F.nearby E` (hoisting the single `N`-independent
  precompact open `F.nearby` with one unified `η > 0` across all 16 entries of `rawMetric` and
  `density`),
* `HasSec5TranscriptSupplementCore P a E`, and
* `IsFullFiniteSourceNormalizationV2 P a E F`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-! ### Part 1: Elementary topological, tube, and monotone-sequence helpers -/

private theorem b2f_between_open {k : ℕ} {K V : Set (GenerationParam k)}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ W : Set (GenerationParam k), IsOpen W ∧ K ⊆ W ∧ closure W ⊆ V ∧ IsCompact (closure W) := by
  obtain ⟨δ₁, hδ₁, hK₁⟩ := hK.exists_isCompact_cthickening
  obtain ⟨δ₂, hδ₂, hK₂⟩ := hK.exists_cthickening_subset_open hV hKV
  let r : ℝ := min δ₁ δ₂
  have hr : 0 < r := lt_min hδ₁ hδ₂
  refine ⟨thickening (r / 2) K, isOpen_thickening, self_subset_thickening (half_pos hr) K, ?_, ?_⟩
  · exact (closure_minimal (thickening_subset_cthickening (r / 2) K) isClosed_cthickening).trans
      ((cthickening_mono (by linarith [min_le_right δ₁ δ₂]) K).trans hK₂)
  · exact hK₁.of_isClosed_subset isClosed_closure
      ((closure_minimal (thickening_subset_cthickening (r / 2) K) isClosed_cthickening).trans
        (cthickening_mono (by linarith [min_le_left δ₁ δ₂]) K))

private def b2f_monSeq (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | N + 1 => min (b2f_monSeq f N) (f (N + 1))

private theorem b2f_monSeq_le (f : ℕ → ℝ) : ∀ N, b2f_monSeq f N ≤ f N
  | 0 => le_rfl
  | _ + 1 => min_le_right _ _

private theorem b2f_monSeq_anti (f : ℕ → ℝ) (N : ℕ) : b2f_monSeq f (N + 1) ≤ b2f_monSeq f N :=
  min_le_left _ _

private theorem b2f_monSeq_gt {f : ℕ → ℝ} {c : ℝ} (h : ∀ N, c < f N) : ∀ N, c < b2f_monSeq f N
  | 0 => h 0
  | N + 1 => lt_min (b2f_monSeq_gt h N) (h (N + 1))

private theorem b2f_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem b2f_isOpen_launchPhysicalTube (δ R : ℝ) : IsOpen (launchPhysicalTube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem b2f_isOpen_launchOverlapCore (δ R η : ℝ) (i j : K5Chart) :
    IsOpen (launchOverlapCore δ R η i j) := by
  have h1 : IsOpen {x : P9Pt | i.2 ≠ j.2 → η < ‖x 2‖} := by
    by_cases h : i.2 ≠ j.2
    · simpa [h] using isOpen_lt continuous_const (continuous_apply (2 : Fin 5)).norm
    · simp [h]
  have h2 : IsOpen {x : P9Pt | i.1 ≠ j.1 → η < ‖x 4‖} := by
    by_cases h : i.1 ≠ j.1
    · simpa [h] using isOpen_lt continuous_const (continuous_apply (4 : Fin 5)).norm
    · simp [h]
  exact (b2f_isOpen_k5Tube δ R).inter (h1.inter h2)

private theorem b2f_isOpen_an11DomainCore (δ Rd r rg a δ₁ R₁ η : ℝ) (s : StoredRayComponent) :
    IsOpen (an11DomainCore δ Rd r rg a δ₁ R₁ η s) := by
  cases s with
  | moser _ inv _ =>
      cases inv
      · exact b2f_isOpen_k5Tube δ Rd
      · exact b2f_isOpen_launchPhysicalTube δ₁ R₁
  | moserMultiplier _ _ => exact b2f_isOpen_k5Tube δ Rd
  | cauchy _ _ => exact b2f_isOpen_k5Tube δ Rd
  | contact i j _ => exact b2f_isOpen_launchOverlapCore δ Rd η i j
  | multiplier i j _ => exact b2f_isOpen_launchOverlapCore δ Rd η i j
  | hit i j _ => exact b2f_isOpen_launchOverlapCore δ Rd η i j
  | hitTime i j => exact b2f_isOpen_launchOverlapCore δ Rd η i j
  | optical i j _ _ _ => exact b2f_isOpen_launchOverlapCore δ Rd η i j
  | graph _ => exact isOpen_ball.prod isOpen_ball
  | graphBeforeEvaluation _ => exact isOpen_ball.prod isOpen_ball
  | graphDirectionInverse _ _ => exact isOpen_ball.prod isOpen_ball
  | evaluation _ _ => exact isOpen_ball
  | density _ => exact isOpen_ball
  | affine i j _ => exact (b2f_isOpen_launchOverlapCore δ Rd η i j).prod isOpen_ball

private theorem b2f_convex_k5Tube (δ R : ℝ) : Convex ℝ (k5Tube δ R) := by
  intro x hx y hy a b ha hb hab
  have hcoord : ∀ (q : Fin 5) (c : ℝ), ‖x q‖ < c → ‖y q‖ < c → ‖(a • x + b • y) q‖ < c := by
    intro q c hxq hyq
    have hle : ‖(a • x + b • y) q‖ ≤ a * ‖x q‖ + b * ‖y q‖ := by
      calc ‖(a • x + b • y) q‖ = ‖a • x q + b • y q‖ := rfl
        _ ≤ ‖a • x q‖ + ‖b • y q‖ := norm_add_le _ _
        _ = ‖a‖ * ‖x q‖ + ‖b‖ * ‖y q‖ := by rw [norm_smul, norm_smul]
        _ = a * ‖x q‖ + b * ‖y q‖ := by rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hlt : a * ‖x q‖ + b * ‖y q‖ < c := by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * ‖x q‖ < a * c := mul_lt_mul_of_pos_left hxq hap
        have h2 : b * ‖y q‖ ≤ b * c := mul_le_mul_of_nonneg_left hyq.le hb
        calc a * ‖x q‖ + b * ‖y q‖ < a * c + b * c := add_lt_add_of_lt_of_le h1 h2
          _ = (a + b) * c := by ring
          _ = c := by rw [hab, one_mul]
    exact lt_of_le_of_lt hle hlt
  exact ⟨hcoord 0 δ hx.1 hy.1, hcoord 1 δ hx.2.1 hy.2.1, hcoord 3 δ hx.2.2.1 hy.2.2.1,
    hcoord 2 R hx.2.2.2.1 hy.2.2.2.1, hcoord 4 R hx.2.2.2.2 hy.2.2.2.2⟩

private theorem b2f_k5Tube_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    k5Tube δ₁ R₁ ⊆ k5Tube δ₂ R₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hR, hz.2.2.2.2.trans_le hR⟩

private theorem b2f_ft2RayBase_norm_lt {δ R : ℝ} (hδ : 0 < δ) (hR : R ≤ 2)
    (i : K5Chart) {w : P9Pt} (hw : w ∈ k5Tube δ R) : ‖ft2RayBase i w‖ < 3 * δ := by
  refine (pi_norm_lt_iff (by linarith)).mpr fun u => ?_
  unfold ft2RayBase ft2Coord
  split_ifs
  · calc ‖w 0 + w 4 * w 3‖ ≤ ‖w 0‖ + ‖w 4 * w 3‖ := norm_add_le _ _
      _ = ‖w 0‖ + ‖w 4‖ * ‖w 3‖ := by rw [norm_mul]
      _ < δ + 2 * δ := by
          have h1 : ‖w 4‖ * ‖w 3‖ ≤ 2 * ‖w 3‖ :=
            mul_le_mul_of_nonneg_right (hw.2.2.2.2.le.trans hR) (norm_nonneg _)
          linarith [hw.1, hw.2.2.1]
      _ = 3 * δ := by ring
  · linarith [hw.2.1]
  · rw [norm_neg]; linarith [hw.2.2.1]
  · rw [norm_zero]; linarith

private theorem b2f_ft2RayDir_norm_lt {δ R : ℝ} (hR : R < 2)
    (i : K5Chart) {w : P9Pt} (hw : w ∈ k5Tube δ R) : ‖ft2RayDir i w‖ < 4 := by
  have hs : ‖ft2Sign i‖ = 1 := by unfold ft2Sign; split_ifs <;> simp
  unfold ft2RayDir
  rw [norm_smul, hs, one_mul]
  refine (pi_norm_lt_iff (by norm_num)).mpr fun u => ?_
  unfold ft2Coord
  split_ifs
  · rw [norm_mul]
    have h2 : ‖w 2‖ < 2 := hw.2.2.2.1.trans hR
    have h4 : ‖w 4‖ < 2 := hw.2.2.2.2.trans hR
    nlinarith [norm_nonneg (w 2), norm_nonneg (w 4)]
  · rw [norm_neg]; linarith [hw.2.2.2.2]
  · rw [norm_neg]; linarith [hw.2.2.2.1]
  · simp

private theorem b2f_ft2HitTime_norm_lt {δ R : ℝ} (hδ : 0 < δ) (hR : R ≤ 2)
    (i j : K5Chart) {z : P9Pt} (hz : z ∈ supplementTubeOverlap δ R i j) :
    ‖ft2HitTime i j z‖ < 3 * δ := by
  have hs : ‖ft2Sign i‖ = 1 := by unfold ft2Sign; split_ifs <;> simp
  have hpt : ft2RayPoint j (k5Transition i j z) 0 = ft2RayBase j (k5Transition i j z) := by
    unfold ft2RayPoint; simp
  unfold ft2HitTime
  rw [hpt, norm_mul, hs, one_mul]
  exact (norm_le_pi_norm (ft2RayBase j (k5Transition i j z)) _).trans_lt
    (b2f_ft2RayBase_norm_lt hδ hR j hz.2.2)

private theorem b2f_supplementOverlap_subset_launchOverlapCore
    {δ_sm R_sm δ Rd η : ℝ} (hδ : δ_sm ≤ δ) (hR : R_sm ≤ Rd)
    (hη0 : 0 < η) (hRinv : R_sm < η⁻¹) (i j : K5Chart) :
    supplementTubeOverlap δ_sm R_sm i j ⊆ launchOverlapCore δ Rd η i j := by
  intro z ⟨hzT, hzOv, hwT⟩
  refine ⟨b2f_k5Tube_mono hδ hR hzT, ?_, ?_⟩
  · intro h2
    have hne : z 2 ≠ 0 := hzOv.2 h2
    have htr2 : k5Transition i j z 2 = (z 2)⁻¹ := by
      unfold k5Transition
      simp only [h2, ↓reduceIte]
      by_cases h1 : i.1 = j.1
      · simp [h1, k5FlipKappa]
      · simp [h1, k5FlipPi, k5FlipKappa]
    have hlt : ‖z 2‖⁻¹ < η⁻¹ := by
      have h := hwT.2.2.2.1
      rw [htr2, norm_inv] at h
      exact h.trans hRinv
    exact (inv_lt_inv₀ (norm_pos_iff.mpr hne) hη0).mp hlt
  · intro h1
    have hne : z 4 ≠ 0 := hzOv.1 h1
    have htr4 : k5Transition i j z 4 = (z 4)⁻¹ := by
      unfold k5Transition
      by_cases h2 : i.2 = j.2
      · simp [h1, h2, k5FlipPi]
      · simp [h1, h2, k5FlipPi, k5FlipKappa]
    have hlt : ‖z 4‖⁻¹ < η⁻¹ := by
      have h := hwT.2.2.2.2
      rw [htr4, norm_inv] at h
      exact h.trans hRinv
    exact (inv_lt_inv₀ (norm_pos_iff.mpr hne) hη0).mp hlt

/-! ### Part 2: Restricting Block I-B off-shell structures -/

private theorem b2f_restrict_normalDev {k N : ℕ} {a : GenerationInput k}
    {U₀ U₁ : Set (GenerationParam k)} {η_5b η₁ ρ₀ r₁ ρg Kg Tg : ℝ}
    {g_raw g_off : GenerationParam k → ℂ → MetricField}
    {fromNormal toNormal : GenerationParam k → ℂ → MPt → MPt}
    {rawGeodesic : GenerationParam k → ℂ → Point → Point → ℂ → Point}
    {formalMetric : GenerationParam k → FormalNormalMetric.Metric (JetAlgebra N)}
    (hU₀o : IsOpen U₀) (hUsub : U₀ ⊆ U₁) (hη_pos : 0 < η_5b) (hη_le : η_5b ≤ η₁)
    (hρ_pos : 0 < ρ₀) (hρ_le : ρ₀ ≤ r₁)
    (hDev : IsOffshellNormalDev a U₁ η₁ r₁ ρg Kg Tg g_raw g_off fromNormal toNormal
      rawGeodesic formalMetric) :
    IsOffshellNormalDev a U₀ η_5b ρ₀ ρg Kg Tg g_raw g_off fromNormal toNormal
      rawGeodesic formalMetric := by
  obtain ⟨_, _, _, hρg, hKg, hTg, hgA, hfnA, htnA, hflat, hrad, hjet⟩ := hDev
  have hsub : (U₀ ×ˢ ball (0 : ℂ) η_5b) ×ˢ ball (0 : Point) ρ₀ ⊆
      (U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) r₁ :=
    prod_mono (prod_mono hUsub (ball_subset_ball hη_le)) (ball_subset_ball hρ_le)
  refine ⟨hU₀o, hη_pos, hρ_pos, hρg, hKg, hTg,
    fun i j => (hgA i j).mono hsub, hfnA.mono hsub, htnA.mono hsub,
    fun p hp x hx => hflat p (hUsub hp) x (ball_subset_ball hρ_le hx),
    fun p hp ε hε => ?_, fun p hp => ?_⟩
  · obtain ⟨hMRN, hfn0, htn0, hinv, hpb⟩ := hrad p (hUsub hp) ε (ball_subset_ball hη_le hε)
    exact ⟨⟨hρ_pos, hMRN.2.1, fun x hx => hMRN.2.2 x (ball_subset_ball hρ_le hx)⟩,
      hfn0, htn0, fun x hx => hinv x (ball_subset_ball hρ_le hx),
      fun x hx i j => hpb x (ball_subset_ball hρ_le hx) i j⟩
  · obtain ⟨hFM, hGeo, hExp, hZero, hDer, hRic, hTay⟩ := hjet p (hUsub hp)
    exact ⟨hFM, hGeo,
      fun x hx q => hExp x (ball_subset_ball (min_le_min_right Kg hρ_le) hx) q,
      hZero, hDer, fun x hx i j => hRic x (ball_subset_ball hρ_le hx) i j, hTay⟩

private theorem b2f_restrict_hitFlow {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {U₀ U₂ : Set (GenerationParam k)} {η_5b η₂ ρ₀ R_hit T_hit : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    (hU₀o : IsOpen U₀) (hUsub : U₀ ⊆ U₂) (hη_pos : 0 < η_5b) (hη_le : η_5b ≤ η₂)
    (hHF : IsOffshellHitFlow P a U₂ η₂ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr) :
    IsOffshellHitFlow P a U₀ η_5b ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr := by
  obtain ⟨_, _, hR, h3RT, hRρ, hFA, hγA, hAA, hMS, hF0, hγ0, hAt⟩ := hHF
  have hΩsub : U₀ ×ˢ ball (0 : ℂ) η_5b ⊆ U₂ ×ˢ ball (0 : ℂ) η₂ :=
    prod_mono hUsub (ball_subset_ball hη_le)
  exact ⟨hU₀o, hη_pos, hR, h3RT, hRρ,
    fun i j => (hFA i j).mono (prod_mono hΩsub subset_rfl),
    hγA.mono (prod_mono hΩsub subset_rfl),
    fun l m => (hAA l m).mono (prod_mono hΩsub subset_rfl),
    fun i => (hMS i).mono fun w hw => ⟨hΩsub hw.1, hw.2⟩,
    fun p hp => hF0 p (hUsub hp),
    fun p hp => hγ0 p (hUsub hp),
    fun q hq => hAt q (hΩsub hq)⟩

/-! ### Part 3: Flat-limit Moser identity `M i ((p, 0), z) = generationFlatToPhysical z` -/

private theorem b2f_fderiv_k5AlphaCLM (x v w : P9Pt) :
    fderiv ℂ k5AlphaCLM x v w = v 2 * w 1 + v 3 * w 4 := by
  let p0 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0
  let p1 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1
  let p2 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2
  let p3 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3
  let p4 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4
  have h0 : HasFDerivAt (fun _ : P9Pt => p0) (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) x :=
    hasFDerivAt_const p0 x
  have h1 : HasFDerivAt (fun z : P9Pt => z 2 • p1) (p2.smulRight p1) x :=
    p2.hasFDerivAt.smul_const p1
  have h2 : HasFDerivAt (fun z : P9Pt => z 3 • p4) (p3.smulRight p4) x :=
    p3.hasFDerivAt.smul_const p4
  have hsum : HasFDerivAt k5AlphaCLM ((0 + p2.smulRight p1) + p3.smulRight p4) x :=
    (h0.add h1).add h2
  rw [hsum.fderiv]
  change (0 : ℂ) + v 2 * w 1 + v 3 * w 4 = v 2 * w 1 + v 3 * w 4
  rw [zero_add]

private theorem b2f_k5Alpha_nondeg (x v : P9Pt)
    (hv0 : k5AlphaCLM x v = 0)
    (hv : ∀ w : P9Pt, k5AlphaCLM x w = 0 → formDeriv k5AlphaCLM x v w = 0) :
    v = 0 := by
  have hform : ∀ w : P9Pt, formDeriv k5AlphaCLM x v w =
      (v 2 * w 1 + v 3 * w 4) - (w 2 * v 1 + w 3 * v 4) := fun w => by
    unfold formDeriv; rw [b2f_fderiv_k5AlphaCLM, b2f_fderiv_k5AlphaCLM]
  have hα : ∀ w : P9Pt, k5AlphaCLM x w = w 0 + x 2 * w 1 + x 3 * w 4 := fun w => by
    simp [k5AlphaCLM]
  have hv2 : v 2 = 0 := by
    have h := hv ![-x 2, 1, 0, 0, 0] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv1 : v 1 = 0 := by
    have h := hv ![0, 0, 1, 0, 0] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv4 : v 4 = 0 := by
    have h := hv ![0, 0, 0, 1, 0] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv3 : v 3 = 0 := by
    have h := hv ![-x 3, 0, 0, 0, 1] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv0' : v 0 = 0 := by
    rw [hα] at hv0; rw [hv1, hv4, mul_zero, mul_zero, add_zero, add_zero] at hv0; exact hv0
  funext q; fin_cases q <;> assumption

private theorem b2f_hitBase_flatToPhys_norm_lt {δ R : ℝ} (hδ : 0 < δ) (hR : R ≤ 2)
    (c : Bool × Bool) {w : P9Pt} (hw : w ∈ k5Tube δ R) :
    ‖hitBase c (generationFlatToPhysical w)‖ < 3 * δ := by
  refine (pi_norm_lt_iff (by linarith)).mpr fun u => ?_
  unfold hitBase generationFlatToPhysical
  split_ifs
  · rw [norm_zero]; linarith
  · simp only [Matrix.cons_val_zero, norm_neg]; linarith [hw.2.2.1]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hw.2.1]
  · simp only [Matrix.cons_val_two]
    calc ‖w 0 + w 4 * w 3‖ ≤ ‖w 0‖ + ‖w 4 * w 3‖ := norm_add_le _ _
      _ = ‖w 0‖ + ‖w 4‖ * ‖w 3‖ := by rw [norm_mul]
      _ < δ + 2 * δ := by
          have h1 : ‖w 4‖ * ‖w 3‖ ≤ 2 * ‖w 3‖ :=
            mul_le_mul_of_nonneg_right (hw.2.2.2.2.le.trans hR) (norm_nonneg _)
          linarith [hw.1, hw.2.2.1]
      _ = 3 * δ := by ring

private theorem b2f_flatToPhys_analyticAt (z : P9Pt) :
    AnalyticAt ℂ generationFlatToPhysical z := by
  refine AnalyticAt.pi fun q => ?_
  have hp : ∀ r : Fin 5, AnalyticAt ℂ (fun x : P9Pt => x r) z := fun r =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) r).analyticAt z
  fin_cases q
  · exact (hp 3).neg
  · exact hp 1
  · exact (hp 0).fun_add ((hp 4).fun_mul (hp 3))
  · exact (hp 2).neg
  · exact (hp 4).neg

private theorem b2f_moser_flat {k : ℕ} {P : GenerationPresentation}
    {Ω_m C : Set (GenerationParam k × ℂ)} {ρ₀ R_hit nR dR δ Rd : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hMoser : IsOffshellMoserSupply P Ω_m C (fun q => g_off q.1 q.2) F_hit nR dR M μ)
    {p : GenerationParam k} (hpΩ : (p, (0 : ℂ)) ∈ Ω_m)
    (hR_hit : 0 < R_hit) (hRρ : R_hit < ρ₀)
    (hg0 : ∀ x ∈ ball (0 : Point) ρ₀, g_off p 0 x = FixedTangent.metric)
    (hF0 : ∀ x ∈ ball (0 : Point) R_hit, F_hit ((p, 0), x) = 1)
    (hδ : 0 < δ) (hδn : δ ≤ nR) (hRd : 1 < Rd) (hRdd : Rd ≤ dR) :
    ∀ i, ∀ z ∈ k5Tube δ Rd, M i ((p, 0), z) = generationFlatToPhysical z := by
  have hToP : P.toPhysical = fun _ => generationFlatToPhysical := hP.2.2.2.2.1
  obtain ⟨δ_P, R_P, hδ_P, hR_P, hPres⟩ := hP.2.2.2.2.2.2
  let δ_t : ℝ := min (min δ δ_P) (R_hit / 4)
  let R_t : ℝ := min (min Rd R_P) (3 / 2)
  have hδ_t : 0 < δ_t := lt_min (lt_min hδ hδ_P) (by linarith)
  have hR_t : 1 < R_t := lt_min (lt_min hRd hR_P) (by norm_num)
  have hR_t2 : R_t ≤ 2 := (min_le_right _ _).trans (by norm_num)
  let V : Set P9Pt := k5Tube δ_t R_t
  have hVo : IsOpen V := b2f_isOpen_k5Tube δ_t R_t
  have hV_sub : V ⊆ k5Tube δ Rd :=
    b2f_k5Tube_mono ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _))
  have hV_subP : V ⊆ k5Tube δ_P R_P :=
    b2f_k5Tube_mono ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_right _ _))
  have hV_subN : V ⊆ k5Tube nR dR := hV_sub.trans (b2f_k5Tube_mono hδn hRdd)
  have h0V : (0 : P9Pt) ∈ V := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hδ_t, show (0 : ℝ) < R_t by linarith]
  obtain ⟨flow, field, hflow⟩ := hMoser.2.2.2.2.2.2.2.2 (p, 0) hpΩ
  intro i
  let α := hilbertForm (g_off p 0) (fun y => F_hit ((p, 0), y)) P.physicalChart
  let physicalForm : P9Pt → P9Pt →L[ℂ] ℂ := fun w =>
    (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp (fderiv ℂ (P.toPhysical i) w)
  have hPF_V : ∀ w ∈ V, physicalForm w = k5AlphaCLM w := by
    intro w hw
    have hb_lt : ‖hitBase (P.physicalChart i) (P.toPhysical i w)‖ < R_hit := by
      rw [hToP]
      calc ‖hitBase (P.physicalChart i) (generationFlatToPhysical w)‖
          < 3 * δ_t := b2f_hitBase_flatToPhys_norm_lt hδ_t hR_t2 (P.physicalChart i) hw
        _ ≤ 3 * (R_hit / 4) := by linarith [min_le_right (min δ δ_P) (R_hit / 4)]
        _ < R_hit := by linarith
    have hb_R : hitBase (P.physicalChart i) (P.toPhysical i w) ∈ ball (0 : Point) R_hit :=
      mem_ball_zero_iff.mpr hb_lt
    have hb_ρ : hitBase (P.physicalChart i) (P.toPhysical i w) ∈ ball (0 : Point) ρ₀ :=
      ball_subset_ball hRρ.le hb_R
    have hα_eq : α i (P.toPhysical i w) =
        hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i (P.toPhysical i w) := by
      unfold α hilbertForm hilbertCovec canonDir
      simp only [hF0 _ hb_R, hg0 _ hb_ρ]
    change (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp (fderiv ℂ (P.toPhysical i) w) = k5AlphaCLM w
    rw [hα_eq]
    exact ((hPres i).2 w (hV_subP hw)).2.2
  have hM_on_V : ∀ z ∈ V, M i ((p, 0), z) = generationFlatToPhysical z := by
    intro z hz
    obtain ⟨hfl0, hfl1, hflIcc⟩ := hflow i z (hV_subN hz)
    let γ : ℝ → P9Pt := fun s => flow i s z
    have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := fun t ht =>
      (hflIcc t ht).2.1.continuousAt.continuousWithinAt
    let S : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' {z}
    have hS_cl : IsClosed S :=
      hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, hfl0⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
    let t₀ : ℝ := sSup S
    have ht₀S : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
    have hγt₀ : γ t₀ = z := ht₀S.2
    have hmem_nhds : γ ⁻¹' V ∈ 𝓝[Icc (0 : ℝ) 1] t₀ :=
      hγ_cont t₀ ht₀S.1 (hVo.mem_nhds (by rw [hγt₀]; exact hz))
    obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hmem_nhds
    let K : Set ℝ := Icc (0 : ℝ) 1 ∩ ball t₀ ε₀
    have hK_conv : Convex ℝ K := (convex_Icc (0 : ℝ) 1).inter (convex_ball t₀ ε₀)
    have ht₀K : t₀ ∈ K := ⟨ht₀S.1, mem_ball_self hε₀⟩
    have hK_deriv0 : ∀ s ∈ K, HasDerivWithinAt γ 0 K s := by
      intro s hs
      have huV : γ s ∈ V := hε₀_sub ⟨hs.2, hs.1⟩
      have hspec := hflIcc s hs.1
      let form : P9Pt → P9Pt →L[ℂ] ℂ := fun w => k5AlphaCLM w + (s : ℂ) • (physicalForm w - k5AlphaCLM w)
      have hform_ev : form =ᶠ[𝓝 (γ s)] k5AlphaCLM :=
        Filter.eventually_of_mem (hVo.mem_nhds huV) fun w hw => by
          show k5AlphaCLM w + (s : ℂ) • (physicalForm w - k5AlphaCLM w) = k5AlphaCLM w
          rw [hPF_V w hw, sub_self, smul_zero, add_zero]
      have hform_at : form (γ s) = k5AlphaCLM (γ s) := hform_ev.self_of_nhds
      have hfd_eq : fderiv ℂ form (γ s) = fderiv ℂ k5AlphaCLM (γ s) := hform_ev.fderiv_eq
      have hfield0 : field i s (γ s) = 0 := by
        refine b2f_k5Alpha_nondeg (γ s) (field i s (γ s)) ?_ ?_
        · rw [← hform_at]; exact hspec.2.2.1
        · intro v hv
          have hv' : form (γ s) v = 0 := by rw [hform_at]; exact hv
          have h1 := hspec.2.2.2 v hv'
          have h2 : formDeriv form (γ s) (field i s (γ s)) v =
              formDeriv k5AlphaCLM (γ s) (field i s (γ s)) v := by
            unfold formDeriv; rw [hfd_eq]
          rw [h2] at h1
          change formDeriv k5AlphaCLM (γ s) (field i s (γ s)) v =
            -(physicalForm (γ s) - k5AlphaCLM (γ s)) v at h1
          rw [hPF_V (γ s) huV, sub_self] at h1
          exact h1.trans (by simp)
      have hd : HasDerivAt γ 0 s := by rw [← hfield0]; exact hspec.2.1
      exact hd.hasDerivWithinAt
    have hK_const : ∀ s ∈ K, γ s = z := by
      intro s hs
      have hm := hK_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hK_deriv0
        (fun _ _ => norm_zero.le) ht₀K hs
      rw [zero_mul] at hm
      have h0 : γ s - γ t₀ = 0 := norm_le_zero_iff.mp hm
      exact (sub_eq_zero.mp h0).trans hγt₀
    have ht₀1 : t₀ = 1 := by
      by_contra hne
      have hlt : t₀ < 1 := lt_of_le_of_ne ht₀S.1.2 hne
      let t₁ : ℝ := min 1 (t₀ + ε₀ / 2)
      have ht₁K : t₁ ∈ K := by
        refine ⟨⟨le_min zero_le_one (by linarith [ht₀S.1.1]), min_le_left _ _⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right 1 (t₀ + ε₀ / 2), lt_min hlt (show t₀ < t₀ + ε₀ / 2 by linarith)]
      have ht₁S : t₁ ∈ S := ⟨ht₁K.1, hK_const t₁ ht₁K⟩
      have hle : t₁ ≤ t₀ := le_csSup hS_bdd ht₁S
      have hgt : t₀ < t₁ := lt_min hlt (by linarith)
      linarith
    have h1S : (1 : ℝ) ∈ S := by rw [← ht₀1]; exact ht₀S
    have hγ1 : flow i 1 z = z := h1S.2
    rw [← hfl1, hγ1, hToP]
  have hM_an : AnalyticOnNhd ℂ (fun z : P9Pt => M i ((p, 0), z)) (k5Tube δ Rd) := fun z hz =>
    (hMoser.2.2.2.2.1 i ((p, 0), z) ⟨hpΩ, b2f_k5Tube_mono hδn hRdd hz⟩).comp
      (f := fun w : P9Pt => ((p, (0 : ℂ)), w)) (analyticAt_const.prod analyticAt_id)
  have hF_an : AnalyticOnNhd ℂ generationFlatToPhysical (k5Tube δ Rd) := fun z _ =>
    b2f_flatToPhys_analyticAt z
  have hev : (fun z : P9Pt => M i ((p, 0), z)) =ᶠ[𝓝 (0 : P9Pt)] generationFlatToPhysical :=
    Filter.eventually_of_mem (hVo.mem_nhds h0V) hM_on_V
  exact hM_an.eqOn_of_preconnected_of_eventuallyEq hF_an
    (b2f_convex_k5Tube δ Rd).isPreconnected (hV_sub h0V) hev

/-! ### Part 4: Stage-`N` packaged Block I-B off-shell normalizer data -/

private structure B2FStageData (k N : ℕ) where
  δ_c : ℝ
  R_c : ℝ
  rPt_c : ℝ
  rDir_c : ℝ
  η_c : ℝ
  ρ₀_c : ℝ
  η_5b : ℝ
  ρ₀ : ℝ
  R_hit : ℝ
  T_hit : ℝ
  ρg : ℝ
  Kg : ℝ
  Tg : ℝ
  δ : ℝ
  Rd : ℝ
  r : ℝ
  rg : ℝ
  aff : ℝ
  δ₁ : ℝ
  R₁ : ℝ
  η_ov : ℝ
  m : ℝ
  ρ : ℝ
  ρX : ℝ
  ρ_jac : ℝ
  r_ode : ℝ
  ρE : ℝ
  g_off : GenerationParam k → ℂ → MetricField
  fromNormal : GenerationParam k → ℂ → MPt → MPt
  toNormal : GenerationParam k → ℂ → MPt → MPt
  rawGeodesic : GenerationParam k → ℂ → Point → Point → ℂ → Point
  F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ
  γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point
  A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ
  formalMetric : GenerationParam k → FormalNormalMetric.Metric (JetAlgebra N)
  I : (GenerationParam k × ℂ) × MPt → MPt
  E4 : (GenerationParam k × ℂ) × MPt → MPt
  dens : (GenerationParam k × ℂ) × MPt → ℂ
  M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt
  Y_j : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  Z_j : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  F_0 : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ
  Y_base : GenerationParam k → ℂ → StoredRayTuple ℂ
  ρ_ray : ℝ
  δ_big : ℝ
  R_big : ℝ
  δ_target : ℝ
  R_target : ℝ

private def B2FStageData.D {k N : ℕ} (d : B2FStageData k N) : GenerationDomains :=
  an11Domains d.δ d.Rd d.r d.rg d.aff d.δ₁ d.R₁ d.η_ov d.m

private def B2FStageData.Y {k N : ℕ} (P : GenerationPresentation) (d : B2FStageData k N)
    (p : GenerationParam k) (ε : ℂ) : StoredRayTuple ℂ :=
  let X := an20Ray P.physicalChart (fun x => d.F_hit ((p, ε), x))
    (fun x v t => d.γ_hit ((p, ε), x, v, t)) (d.Y_base p ε) d.ρX
  let τ := an49HypHitTime P.physicalChart (fun x => d.F_hit ((p, ε), x))
    (fun x v t => d.γ_hit ((p, ε), x, v, t)) d.ρ (d.Y_base p ε)
  let Fu : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ := fun i _ z u =>
    !![(1 : ℂ), 0; 0, (an20ChartUnit (d.Y_base p ε) i z)⁻¹] *
      d.F_0 i (((p, ε), d.M i ((p, ε), z)), u / an20ChartUnit (d.Y_base p ε) i z) *
      !![(1 : ℂ), 0; 0, an20ChartUnit (d.Y_base p ε) i z]
  let cu : K5Chart → K5Chart → P9Pt → ℂˣ := fun i j z =>
    if h : d.Y_base p ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h
  an17Optics (d.Y_base p ε) X τ Fu cu

private def B2FStageData.normalized {k N : ℕ} (P : GenerationPresentation) (d : B2FStageData k N)
    (p : GenerationParam k) (ε : ℂ) : RayTuple K5Chart :=
  let Yε := d.Y P p ε
  let O₀ : K5Chart → K5Chart → Set P9Pt := fun i j =>
    hitOverlap (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
      d.T_hit d.R_hit (P.physicalChart i) (P.physicalChart j)
  let φ₀ : K5Chart → K5Chart → P9Pt → P9Pt :=
    hitTransition (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
      d.T_hit d.R_hit P.physicalChart
  let c₀ : K5Chart → K5Chart → P9Pt → ℂ :=
    hitContactScale (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
      d.T_hit P.physicalChart φ₀
  let Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt :=
    skyFamily (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
      d.T_hit d.R_hit P.physicalChart
  (d.D.chart, launchConjugateOverlap Yε d.D.chart O₀ φ₀,
    launchConjugateTransition Yε φ₀, fun _ z => k5AlphaCLM z,
    an49NormalizedMultiplier Yε φ₀ c₀,
    an49MixSky d.D.pointRadius (launchPulledSky Yε Q₀)
      (an49PulledSkyRep Yε d.D.chart O₀ φ₀ Q₀),
    fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)

private def B2FStageProp {k N : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E₀ : Sec5ExecutionTranscript k) (U U₀ : Set (GenerationParam k)) (d : B2FStageData k N) : Prop :=
  -- Target bounds for monotone shrinking
  0 < d.δ_target ∧ 1 < d.R_target ∧
  0 < d.ρ_ray ∧ d.ρ_ray < d.ρ₀_c ∧ d.ρ_ray < min d.δ₁ (d.T_hit / 4) ∧ 8 * d.ρ_ray < d.R_hit / 2 ∧
  0 < d.δ_big ∧ d.δ_big ≤ d.δ_c ∧ 3 * d.δ_big < d.R_hit ∧
  1 < d.R_big ∧ d.R_big ≤ d.R_c ∧ d.R_big < 2 ∧
  d.δ_target < d.δ_big ∧ d.δ_target < min d.δ (min d.δ₁ (d.r / 4)) ∧
  3 * d.δ_target < d.r / 4 ∧ 3 * d.δ_target < d.R_hit / 2 ∧
  3 * d.δ_target < min d.ρ_ray (d.T_hit / 4) ∧
  d.R_target < d.R_big ∧ d.R_target < d.Rd ∧ d.R_target < d.R₁ ∧ d.R_target < d.η_ov⁻¹ ∧
  -- Block I-B radii & inequalities
  0 < d.rPt_c ∧ d.ρ₀ ≤ d.rPt_c ∧ 0 < d.η_5b ∧
  0 < d.δ ∧ 1 < d.Rd ∧ 0 < d.r ∧ d.r ≤ d.ρE / 100 ∧ d.r ≤ d.ρ₀ ∧ d.r ≤ d.Kg ∧
  0 < d.aff ∧ 0 < d.m ∧ 0 < d.δ₁ ∧ 1 < d.R₁ ∧ d.R₁ ≤ 65 / 64 ∧ 0 < d.η_ov ∧ d.η_ov < 1 ∧
  0 < d.ρE ∧ 0 < d.ρ_jac ∧ d.ρ_jac ≤ d.T_hit ∧ 0 < d.r_ode ∧ d.r_ode ≤ d.ρ_jac / 2 ∧
  d.ρ = 200 * d.δ₁ ∧ d.ρX = 600 * d.δ₁ ∧ d.ρX ≤ d.ρ_jac ∧ 300 * d.δ₁ ≤ d.r_ode ∧
  d.δ₁ ≤ d.R_hit ∧ 18 * d.δ₁ < d.R_hit / 5 ∧ 40 * d.δ₁ < d.R_hit ∧
  600 * d.δ₁ < d.T_hit ∧ 5076 * d.δ₁ ≤ d.T_hit ∧ 5084 * d.δ₁ < d.ρE ∧
  (∀ c, launchPhysicalTube d.δ₁ d.R₁ ⊆ canonChart d.R_hit c) ∧
  (∀ c, launchPhysicalTube d.δ₁ d.R₁ ⊆ canonChart d.δ₁ c) ∧
  -- Domain and C1b stage properties
  HasCommonSkyBuffer d.D ∧
  (∀ s, StoredSkyCore s ⊆ d.D.core s) ∧
  (∀ p ∈ U₀, d.rPt_c ≤ (E₀.readout N p).pointRadius ∧ d.Rd ≤ (E₀.readout N p).directionRadius ∧
    d.r ≤ (E₀.readout N p).pointRadius) ∧
  (∀ p ∈ U₀, ∀ x ∈ ball (0 : MPt) d.ρ₀, (E₀.readout N p).lift.density 0 x = 1) ∧
  (∀ p ∈ U,
    (∀ i, ∀ w ∈ k5Tube d.δ_c d.R_c,
      ball (0 : ℂ) d.ρ₀_c ⊆ (E₀.readout N p).rayDomain i w ∧
      (∀ t ∈ ball (0 : ℂ) d.ρ₀_c,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
          (E₀.readout N p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
        (E₀.readout N p).lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
        (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
          (E₀.readout N p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
        jetTrunc N (fun ε =>
          metricPair ((E₀.readout N p).lift.auxMetric ε
              ((E₀.readout N p).lift.rayPoint ε i w t))
            (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)
            (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)) = 0 ∧
        ∀ m' : Index, jetTrunc N (fun ε =>
          deriv (fun s => deriv ((E₀.readout N p).lift.rayPoint ε i w) s m') t +
            christoffelAction ((E₀.readout N p).lift.auxMetric ε)
              ((E₀.readout N p).lift.rayPoint ε i w t)
              (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)
              (deriv ((E₀.readout N p).lift.rayPoint ε i w) t) m') = 0)) ∧
    ∀ i j, ∀ z ∈ (E₀.stage N p).overlap i j,
      (E₀.readout N p).lift.hitTime 0 i j z = ft2HitTime i j z) ∧
  -- Off-shell normal dev, hit flow, flat Moser, stored ray analyticity, and optics fields
  IsOffshellNormalDev a U₀ d.η_5b d.ρ₀ d.ρg d.Kg d.Tg (fun p => (E₀.readout N p).lift.rawMetric)
    d.g_off d.fromNormal d.toNormal d.rawGeodesic d.formalMetric ∧
  IsOffshellHitFlow P a U₀ d.η_5b d.ρ₀ d.R_hit d.T_hit d.g_off d.F_hit d.γ_hit d.A_tr ∧
  (∀ p ∈ U₀, ∀ i, ∀ z ∈ k5Tube d.δ d.Rd, d.M i ((p, 0), z) = generationFlatToPhysical z) ∧
  (∀ p ∈ U₀, IsFiniteStoredCauchySection N (d.Y P p) (d.normalized P p)) ∧
  (∀ p ∈ U₀, ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 d.D (fun _ => d.Y P p) s) ∧
  (∀ i a' b', AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
    ((d.Y_j i v)⁻¹ * d.Z_j i v) a' b')
    (((U₀ ×ˢ ball (0 : ℂ) d.η_5b) ×ˢ launchPhysicalTube d.δ₁ d.R₁) ×ˢ ball (0 : ℂ) d.ρ_jac)) ∧
  (∀ i a' b', AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
    d.F_0 i v a' b')
    (((U₀ ×ˢ ball (0 : ℂ) d.η_5b) ×ˢ launchPhysicalTube d.δ₁ d.R₁) ×ˢ ball (0 : ℂ) d.r_ode)) ∧
  AnalyticOnNhd ℂ d.E4 ((U₀ ×ˢ ball (0 : ℂ) d.η_5b) ×ˢ ball (0 : MPt) d.ρE) ∧
  AnalyticOnNhd ℂ d.dens ((U₀ ×ˢ ball (0 : ℂ) d.η_5b) ×ˢ ball (0 : MPt) d.ρE) ∧
  (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) d.η_5b, ∀ y ∈ ball (0 : MPt) d.ρE,
    d.I ((p, ε), d.E4 ((p, ε), y)) = y ∧ d.E4 ((p, ε), d.I ((p, ε), y)) = y ∧
    ‖d.E4 ((p, ε), y)‖ ≤ 2 * ‖y‖ ∧ ‖d.dens ((p, ε), y) ^ 2 - 1‖ < 1 / 2) ∧
  (∀ i, ∀ q ∈ (U₀ ×ˢ ball (0 : ℂ) d.η_5b) ×ˢ launchPhysicalTube d.δ₁ d.R₁,
    let η_phys : ℂ → Point := fun t =>
      d.γ_hit (q.1, hitBase (P.physicalChart i) q.2,
        canonDir (fun x => d.F_hit (q.1, x)) (P.physicalChart i) q.2, t)
    let Φ_phys : ℂ → ℂ := fun t => d.dens (q.1, d.E4 (q.1, η_phys t))
    let M_jac : ℂ → Fin 2 → Fin 2 → ℂ := fun t => (d.Y_j i (q, t))⁻¹ * d.Z_j i (q, t)
    (∀ t ∈ ball (0 : ℂ) d.ρ_jac,
      ‖η_phys t‖ < d.ρ₀ ∧ ‖η_phys t‖ < d.ρE ∧ ‖d.E4 (q.1, η_phys t)‖ < d.ρE ∧
      AnalyticAt ℂ Φ_phys t ∧ ‖(Φ_phys t) ^ 2 - 1‖ ≤ 1 / 2 ∧
      (d.Y_j i (q, t)).det ≠ 0 ∧ (matDeriv 1 M_jac t).det ≠ 0 ∧
      metricPair (d.g_off q.1.1 q.1.2 (η_phys t)) (deriv η_phys t) (deriv η_phys t) = 0 ∧
      opticalPotential M_jac t =
        (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (d.g_off q.1.1 q.1.2)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (d.g_off q.1.1 q.1.2))
          (η_phys t))) (deriv η_phys t) (deriv η_phys t)) ∧
    (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (r_u : ℝ),
      0 < r_u → r_u ≤ ‖a_u‖ * d.ρX / 2 →
      IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
        (opticalPotential (fun u => M_jac (an32Time Φ_phys d.ρX a_u u)))
        (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * d.F_0 i (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u]))) ∧
  (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) d.η_5b, ∀ i, ∀ z ∈ thickening d.m (k5Tube d.δ d.Rd),
    storedMoser (d.Y_base p ε) i false z = d.M i ((p, ε), z) ∧
    storedMoser (d.Y_base p ε) i false z ∈ launchPhysicalTube d.δ₁ d.R₁ ∧
    d.Y_base p ε (.moserMultiplier i false) z ≠ 0 ∧
    d.Y_base p ε (.moserMultiplier i false) z * d.Y_base p ε (.moserMultiplier i true) z = 1) ∧
  (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) d.η_5b, ∀ x,
    storedEval (d.Y_base p ε) true x = d.I ((p, ε), x) ∧
    storedEval (d.Y_base p ε) false x = d.E4 ((p, ε), x) ∧
    d.Y_base p ε (.density false) x = d.dens ((p, ε), x) ∧
    d.Y_base p ε (.density true) x = (d.dens ((p, ε), x))⁻¹) ∧
  (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) d.η_5b, ∀ i j, ∀ z ∈ thickening d.m (launchOverlapCore d.δ d.Rd d.η_ov i j),
    (i.2 ≠ j.2 → 1 / 2 < ‖d.M i ((p, ε), z) 3‖) ∧
    (i.1 ≠ j.1 → 1 / 2 < ‖d.M i ((p, ε), z) 4‖) ∧
    d.Y_base p ε (.multiplier i j false) z ≠ 0 ∧
    d.Y_base p ε (.multiplier i j false) z * d.Y_base p ε (.multiplier i j true) z = 1 ∧
    storedMoser (d.Y_base p ε) j false (storedPoint (d.Y_base p ε) i j z) =
      hitTransition (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
        d.T_hit d.R_hit P.physicalChart i j (storedMoser (d.Y_base p ε) i false z)) ∧
  (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) d.η_5b,
    let Yε := d.Y P p ε
    let O₀ : K5Chart → K5Chart → Set P9Pt := fun i j =>
      hitOverlap (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
        d.T_hit d.R_hit (P.physicalChart i) (P.physicalChart j)
    let φ₀ : K5Chart → K5Chart → P9Pt → P9Pt :=
      hitTransition (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
        d.T_hit d.R_hit P.physicalChart
    let c₀ : K5Chart → K5Chart → P9Pt → ℂ :=
      hitContactScale (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
        d.T_hit P.physicalChart φ₀
    let physical := generationRayTupleWithFrame P (ε * a.label p) (d.g_off p ε)
      (fun x => d.F_hit ((p, ε), x)) (fun x v t => d.γ_hit ((p, ε), x, v, t))
      (fun x v t => d.A_tr ((p, ε), x, v, t)) d.R_hit d.T_hit
    IsHoloAtlas 5 d.D.chart (launchConjugateOverlap Yε d.D.chart O₀ φ₀)
      (launchConjugateTransition Yε φ₀) ∧
    (∀ i j, launchConjugateOverlap Yε d.D.chart O₀ φ₀ i j ⊆
      launchOverlapCore d.δ d.Rd d.η_ov i j) ∧
    (∀ i j, ∀ z ∈ launchConjugateOverlap Yε d.D.chart O₀ φ₀ i j,
      launchConjugateTransition Yε φ₀ i j z = storedPoint Yε i j z ∧
      an49NormalizedMultiplier Yε φ₀ c₀ i j z = Yε (.multiplier i j false) z) ∧
    IsPrescribedMoser P (generationRayForms physical) d.D Yε ∧
    IsLaunchChartNormalization P d.D Yε physical (d.normalized P p ε) ∧
    IsPrescribedAuxiliaryMetric d.D Yε (d.g_off p ε) ∧
    IsStoredRayGeometry d.D Yε (d.normalized P p ε) ∧
    IsLaunchFreshStoredOptics P d.D Yε (d.normalized P p ε) (d.g_off p ε) ∧
    IsActualCentralStorage d.D Yε (d.normalized P p ε) ∧
    IsPushedForwardSkies d.D Yε physical (d.normalized P p ε) ∧
    IsConjugateNormalizedOverlaps d.D Yε physical (d.normalized P p ε) ∧
    CentralDirectionStorage Yε ∧
    CentralHitTimeStorage d.D Yε)

private theorem b2f_build_stage
    (finSec : T_5_9_offshell_finite_section_v1)
    (hitFlow : T_5_9_offshell_hit_flow_v1)
    (moserFlow : T_5_9_offshell_moser_flow_v1)
    (normalDev : T_5_9_offshell_normal_dev_v1)
    (opticsGeom : T_5_9_offshell_optics_geom_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E₀ : Sec5ExecutionTranscript k} {U U₀ : Set (GenerationParam k)}
    (hP : IsP59RepairPresentation P) (ha : IsGenerationInput a)
    (hclU : closure U ⊆ a.base)
    (hFamV2 : HasFamilyUniformSec5TranscriptV2 P a E₀)
    (hU₀o : IsOpen U₀) (hretU₀ : a.retained ⊆ U₀) (hclU₀U : closure U₀ ⊆ U) (hKU₀ : IsCompact (closure U₀))
    (N : ℕ)
    (hStageEx : ∃ (δ R rPt rDir η ρ₀ : ℝ),
      0 < ρ₀ ∧
      IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E₀.stage N p, E₀.readout N p)) ∧
      ∀ p ∈ U,
        FT14LightStageChartFit (E₀.stage N p) rPt rDir ρ₀ ∧
        (∀ i, ∀ w ∈ k5Tube δ R,
          ball (0 : ℂ) ρ₀ ⊆ (E₀.readout N p).rayDomain i w ∧
          ‖w 2‖ < rDir ∧ ‖w 4‖ < rDir ∧
          ‖ft2RayBase i w‖ + (2 * ρ₀) * ‖ft2RayDir i w‖ < rPt ∧
          (∀ t ∈ ball (0 : ℂ) ρ₀,
            (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
              (E₀.readout N p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
            (E₀.readout N p).lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
            (E₀.readout N p).lift.rayDir 0 i w t = (w 2, w 4) ∧
            (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
              (E₀.readout N p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
            jetTrunc N (fun ε =>
              metricPair ((E₀.readout N p).lift.auxMetric ε
                  ((E₀.readout N p).lift.rayPoint ε i w t))
                (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)
                (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)) = 0 ∧
            ∀ m' : Index, jetTrunc N (fun ε =>
              deriv (fun s => deriv ((E₀.readout N p).lift.rayPoint ε i w) s m') t +
                christoffelAction ((E₀.readout N p).lift.auxMetric ε)
                  ((E₀.readout N p).lift.rayPoint ε i w t)
                  (deriv ((E₀.readout N p).lift.rayPoint ε i w) t)
                  (deriv ((E₀.readout N p).lift.rayPoint ε i w) t) m') = 0) ∧
          ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
            IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀)
              (ft14LightStageOptPot (E₀.readout N p).lift q.1 i q.2)
              (fun t => (E₀.readout N p).lift.fundamental q.1 i t q.2)) ∧
        ∀ i j, ∀ z ∈ (E₀.stage N p).overlap i j,
          (E₀.readout N p).lift.hitTime 0 i j z = ft2HitTime i j z) :
    ∃ d : B2FStageData k N, B2FStageProp P a E₀ U U₀ d := by
  obtain ⟨δ_c, R_c, rPt_c, rDir_c, η_c, ρ₀_c, hρ₀_c, hStageN, hCan⟩ := hStageEx
  have hδ_c : 0 < δ_c := hStageN.2.2.1
  have hR_c : 1 < R_c := hStageN.2.2.2.1
  have hrPt_c : 0 < rPt_c := hStageN.2.2.2.2.2.1
  have hrDir_c : 1 < rDir_c := hStageN.2.2.2.2.2.2.1
  have hStageRad : ∀ p ∈ U, rPt_c ≤ (E₀.readout N p).pointRadius ∧
      rDir_c ≤ (E₀.readout N p).directionRadius := hStageN.2.2.2.2.2.2.2.2.2.1
  have hStageDens : ∀ p ∈ U, ∀ x ∈ ball (0 : MPt) rPt_c,
      residue N ((E₀.stage N p).density x) = 1 ∧ (E₀.readout N p).lift.density 0 x = 1 :=
    hStageN.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨U₁, η₁, r₁, ρg, Kg, Tg, g_off, fromNormal, toNormal, rawGeodesic, formalMetric,
    hU₁o, hclU₀U₁, hclU₁U, _hKU₁, hr₁le, hDev⟩ :=
    normalDev hP ha hFamV2.1.1 hFamV2.2.2.1 hU₀o hKU₀ hclU₀U hStageN
  obtain ⟨U_mid, hU_mido, hclU₀Mid, hclMidU₁, hKMid⟩ := b2f_between_open hKU₀ hU₁o hclU₀U₁
  obtain ⟨U₂, hU₂o, hclMidU₂, hclU₂U₁, hKU₂⟩ := b2f_between_open hKMid hU₁o hclMidU₁
  have hU₁base : U₁ ⊆ a.base := subset_closure.trans (hclU₁U.trans (subset_closure.trans hclU))
  have ⟨_, hη₁, hr₁, _, hKg_pos, _, hgA_1, _, _, hflat_1, hrad_1, _⟩ := hDev
  obtain ⟨η₂, ρ₀, R_hit, T_hit, F_hit, γ_hit, A_tr, hη₂, hη₂le, hρ₀, hρ₀le, hHF⟩ :=
    hitFlow hP.1 ha hU₁o hU₂o hKU₂ hclU₂U₁ hU₁base hη₁ hr₁ hgA_1
      (fun p hp x hx => (hflat_1 p hp x hx).1)
      (fun p hp ε hε => (hrad_1 p hp ε hε).1)
  have hU₂U₁ : U₂ ⊆ U₁ := subset_closure.trans hclU₂U₁
  have hgA_2 : ∀ i j, AnalyticOnNhd ℂ
      (fun v : (GenerationParam k × ℂ) × Point => g_off v.1.1 v.1.2 v.2 i j)
      ((U₂ ×ˢ ball (0 : ℂ) η₂) ×ˢ ball (0 : Point) ρ₀) :=
    fun i j => (hgA_1 i j).mono (prod_mono (prod_mono hU₂U₁ (ball_subset_ball hη₂le))
      (ball_subset_ball hρ₀le))
  have hC_mid : IsCompact (closure U_mid ×ˢ {(0 : ℂ)}) := hKMid.prod isCompact_singleton
  have hC_sub : closure U_mid ×ˢ {(0 : ℂ)} ⊆ U₂ ×ˢ ball (0 : ℂ) η₂ :=
    prod_mono hclMidU₂ (singleton_subset_iff.mpr (mem_ball_self hη₂))
  obtain ⟨Ω_m, nR, dR, M, μ, hΩ_mSub, hMoser⟩ :=
    moserFlow P (U₂ ×ˢ ball (0 : ℂ) η₂) (closure U_mid ×ˢ {(0 : ℂ)}) ρ₀ R_hit
      (fun q => g_off q.1 q.2) F_hit hP.1 (hU₂o.prod isOpen_ball) hC_mid hC_sub hρ₀ hHF.2.2.1
      (fun q hq =>
        let hMRN := (hrad_1 q.1 (hU₂U₁ hq.1) q.2 (ball_subset_ball hη₂le hq.2)).1
        ⟨⟨hρ₀, hMRN.2.1, fun x hx => hMRN.2.2 x (ball_subset_ball hρ₀le hx)⟩,
          (hHF.2.2.2.2.2.2.2.2.2.2.2 q hq).1.2.2.2.2.2.1⟩)
      hgA_2 hHF.2.2.2.2.2.1
  obtain ⟨η_5b, δ, Rd, r, rg, aff, δ₁, R₁, η_ov, m, ρ, ρX, ρ_jac, r_ode, ρE,
    I, E4, dens, Y_j, Z_j, F_0, Y_base,
    hη_5b, hη_le, hU₀m, hδ, hδn, hRd1, hRddR, _hRd54, hRdCap,
    hr, _hrrg, hrE, hrPt, _hrmE, haff, hm, hδ₁, hR₁1, hR₁65, hη0, hη1, _hηm,
    hρE, hρ_jac, hρ_jacT, hr_ode, hr_ode2, hρ_eq, hρX_eq, hρX_jac, h300,
    hδ₁R, h18R, h40R, h600T, h5076T, h5084E, hcanonR, hcanonδ,
    hBuf, hSkyCore, _hAllAn, hSliceAn, hMjac_an, hF0_an, hE4A, hdensA, hE4inv,
    hPhysAll, hThk, hEvEq, hOv, hPtAll⟩ :=
    opticsGeom P hP.1 a ha U₀ U_mid U₂ hU₀o hretU₀ hclU₀Mid hKU₀ hU_mido hclMidU₂ hKMid
      η₂ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr hHF hgA_2
      (fun p hp ε hε => (hrad_1 p (hU₂U₁ hp) ε (ball_subset_ball hη₂le hε)).1.2.1)
      Ω_m nR dR M μ hΩ_mSub hMoser (min rPt_c (min (R_hit / 5) Kg)) rDir_c
      (lt_min hrPt_c (lt_min (div_pos hHF.2.2.1 (by norm_num)) hKg_pos)) hrDir_c
  have hU₀U₂ : U₀ ⊆ U₂ := subset_closure.trans (hclU₀Mid.trans (subset_closure.trans hclMidU₂))
  have hU₀U₁ : U₀ ⊆ U₁ := hU₀U₂.trans hU₂U₁
  have hU₀U : U₀ ⊆ U := subset_closure.trans hclU₀U
  have hDev0 := b2f_restrict_normalDev hU₀o hU₀U₁ hη_5b (hη_le.trans hη₂le) hρ₀ hρ₀le hDev
  have hHF0 := b2f_restrict_hitFlow hU₀o hU₀U₂ hη_5b hη_le hHF
  have hR_hit : 0 < R_hit := hHF0.2.2.1
  have h3RT : 3 * R_hit ≤ T_hit := hHF0.2.2.2.1
  have hRρ : R_hit < ρ₀ := hHF0.2.2.2.2.1
  have hT_hit : 0 < T_hit := by linarith
  have hr_rPt : r ≤ rPt_c := hrPt.trans (min_le_left _ _)
  have hr_R5 : r ≤ R_hit / 5 := hrPt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_Kg : r ≤ Kg := hrPt.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_ρ₀ : r ≤ ρ₀ := by linarith
  have hρ₀_rPt : ρ₀ ≤ rPt_c := hρ₀le.trans hr₁le
  -- Choose canonical small tube / ray radii for C1 / C3a / C3b / C4
  let ρ_ray : ℝ := min (ρ₀_c / 2) (min (δ₁ / 2) (min (T_hit / 5) (R_hit / 20)))
  have hρ_ray : 0 < ρ_ray := lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hρ_ray_c : ρ_ray < ρ₀_c := (min_le_left _ _).trans_lt (by linarith)
  have hρ_ray_δ₁ : ρ_ray < δ₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hρ_ray_T4 : ρ_ray < T_hit / 4 :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hρ_ray_R : 8 * ρ_ray < R_hit / 2 := by
    have h : ρ_ray ≤ R_hit / 20 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  let δ_big : ℝ := min δ_c (R_hit / 4)
  have hδ_big : 0 < δ_big := lt_min hδ_c (by linarith)
  have hδ_big_c : δ_big ≤ δ_c := min_le_left _ _
  have h3δ_big : 3 * δ_big < R_hit := by linarith [min_le_right δ_c (R_hit / 4)]
  let R_big : ℝ := min R_c (3 / 2)
  have hR_big : 1 < R_big := lt_min hR_c (by norm_num)
  have hR_big_c : R_big ≤ R_c := min_le_left _ _
  have hR_big_2 : R_big < 2 := (min_le_right _ _).trans_lt (by norm_num)
  let δ_target : ℝ := min (δ_big / 2) (min (δ / 2) (min (δ₁ / 2)
    (min (r / 16) (min (R_hit / 8) (min (ρ_ray / 4) (T_hit / 16))))))
  have hδ_target : 0 < δ_target :=
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith))))))
  have hη_inv : 1 < η_ov⁻¹ := one_lt_inv_iff₀.mpr ⟨hη0, hη1⟩
  let R_cap : ℝ := min R_big (min Rd (min R₁ η_ov⁻¹))
  have hR_cap : 1 < R_cap := lt_min hR_big (lt_min hRd1 (lt_min hR₁1 hη_inv))
  let R_target : ℝ := (1 + R_cap) / 2
  have hR_target1 : 1 < R_target := by dsimp only [R_target]; linarith
  have hR_target_lt : R_target < R_cap := by dsimp only [R_target]; linarith
  let d : B2FStageData k N :=
    { δ_c := δ_c, R_c := R_c, rPt_c := rPt_c, rDir_c := rDir_c, η_c := η_c, ρ₀_c := ρ₀_c
      η_5b := η_5b, ρ₀ := ρ₀, R_hit := R_hit, T_hit := T_hit, ρg := ρg, Kg := Kg, Tg := Tg
      δ := δ, Rd := Rd, r := r, rg := rg, aff := aff, δ₁ := δ₁, R₁ := R₁, η_ov := η_ov, m := m
      ρ := ρ, ρX := ρX, ρ_jac := ρ_jac, r_ode := r_ode, ρE := ρE
      g_off := g_off, fromNormal := fromNormal, toNormal := toNormal, rawGeodesic := rawGeodesic
      F_hit := F_hit, γ_hit := γ_hit, A_tr := A_tr, formalMetric := formalMetric
      I := I, E4 := E4, dens := dens, M := M, Y_j := Y_j, Z_j := Z_j, F_0 := F_0, Y_base := Y_base
      ρ_ray := ρ_ray, δ_big := δ_big, R_big := R_big, δ_target := δ_target, R_target := R_target }
  -- Flat Moser identity at ε = 0 for every p ∈ U₀
  have hMoserFlat : ∀ p ∈ U₀, ∀ i, ∀ z ∈ k5Tube δ Rd, M i ((p, 0), z) = generationFlatToPhysical z :=
    fun p hp => b2f_moser_flat hP.1 hMoser (hU₀m ⟨hp, mem_ball_self hη_5b⟩) hR_hit hRρ
      (fun x hx => (hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).1)
      (hHF0.2.2.2.2.2.2.2.2.2.1 p hp) hδ hδn hRd1 hRddR
  -- Modulo-ε^(N+1) Cauchy section via B5c for every p ∈ U₀
  have hFinSec : ∀ p ∈ U₀, IsFiniteStoredCauchySection N (d.Y P p) (d.normalized P p) := by
    intro p hp
    have hε_in : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (q : ℂ × E),
        AnalyticAt ℂ (fun v : ℂ × E => ((p, v.1), v.2)) q :=
      fun _ => (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
    have hε_in2 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (q : (ℂ × E) × ℂ),
        AnalyticAt ℂ (fun v : (ℂ × E) × ℂ => (((p, v.1.1), v.1.2), v.2)) q :=
      fun _ => ((analyticAt_const.prod (analyticAt_fst.comp analyticAt_fst)).prod
        (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
    exact finSec P hP.1 N (a.label p) η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac r_ode ρE
      (g_off p) (fun v => F_hit ((p, v.1), v.2)) (fun v => γ_hit ((p, v.1), v.2))
      (fun v => E4 ((p, v.1), v.2)) (fun v => dens ((p, v.1), v.2))
      (fun i v => M i ((p, v.1), v.2))
      (fun i v => Y_j i (((p, v.1.1), v.1.2), v.2))
      (fun i v => Z_j i (((p, v.1.1), v.1.2), v.2))
      (fun i v => F_0 i (((p, v.1.1), v.1.2), v.2))
      (Y_base p)
      hη_5b hR_hit h3RT hRρ hδ hRd1 hr haff hm hδ₁ hR₁1 hR₁65 hη0 hη1 hρE hρ_jac hρ_jacT hr_ode hr_ode2
      hρ_eq hρX_eq hρX_jac h300 hδ₁R h18R h600T h5084E hcanonR hcanonδ
      (fun a' b' v hv => (hDev0.2.2.2.2.2.2.1 a' b' ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × Point => ((p, w.1), w.2)) (hε_in v))
      (hDev0.2.2.2.2.2.2.2.2.2.2.2 p hp).2.2.2.2.2.1
      (hHF0.2.2.2.2.2.2.2.2.2.1 p hp)
      (hHF0.2.2.2.2.2.2.2.2.2.2.1 p hp)
      (fun a' b' v hv => (hHF0.2.2.2.2.2.1 a' b' ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × Point => ((p, w.1), w.2)) (hε_in v))
      (fun v hv => (hHF0.2.2.2.2.2.2.1 ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × (Point × Point × ℂ) => ((p, w.1), w.2)) (hε_in v))
      (fun ε hε => ⟨(hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩).1,
        (hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩).2.2⟩)
      (fun v hv => (hE4A ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v))
      (fun v hv => (hdensA ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v))
      (fun i a' b' v hv => (hMjac_an i a' b' (((p, v.1.1), v.1.2), v.2) ⟨⟨⟨hp, hv.1.1⟩, hv.1.2⟩, hv.2⟩).comp
        (f := fun w : (ℂ × P9Pt) × ℂ => (((p, w.1.1), w.1.2), w.2)) (hε_in2 v))
      (fun i a' b' v hv => (hF0_an i a' b' (((p, v.1.1), v.1.2), v.2) ⟨⟨⟨hp, hv.1.1⟩, hv.1.2⟩, hv.2⟩).comp
        (f := fun w : (ℂ × P9Pt) × ℂ => (((p, w.1.1), w.1.2), w.2)) (hε_in2 v))
      (hSliceAn p hp)
      (fun i q hq => hPhysAll i ((p, q.1), q.2) ⟨⟨hp, hq.1⟩, hq.2⟩)
      (fun ε hε => hThk p hp ε hε)
      (fun ε hε x => ⟨(hEvEq p hp ε hε x).2.1, (hEvEq p hp ε hε x).2.2.1⟩)
      (fun ε hε => hOv p hp ε hε)
      (fun ε hε => let hpt := hPtAll p hp ε hε; ⟨hpt.1, hpt.2.1, hpt.2.2.1⟩)
  refine ⟨d, hδ_target, hR_target1, hρ_ray, hρ_ray_c, lt_min hρ_ray_δ₁ hρ_ray_T4, hρ_ray_R,
    hδ_big, hδ_big_c, h3δ_big, hR_big, hR_big_c, hR_big_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hrPt_c, hρ₀_rPt, hη_5b, hδ, hRd1, hr, hrE, hr_ρ₀, hr_Kg, haff, hm, hδ₁, hR₁1, hR₁65, hη0, hη1,
    hρE, hρ_jac, hρ_jacT, hr_ode, hr_ode2, hρ_eq, hρX_eq, hρX_jac, h300,
    hδ₁R, h18R, h40R, h600T, h5076T, h5084E, hcanonR, hcanonδ,
    hBuf, hSkyCore,
    fun p hp => ⟨(hStageRad p (hU₀U hp)).1, hRdCap.trans (hStageRad p (hU₀U hp)).2,
      hr_rPt.trans (hStageRad p (hU₀U hp)).1⟩,
    fun p hp x hx => (hStageDens p (hU₀U hp) x (ball_subset_ball hρ₀_rPt hx)).2,
    fun p hp => ⟨fun i w hw => let h := (hCan p hp).2.1 i w hw
      ⟨h.1, fun t ht => let ht' := h.2.2.2.2.1 t ht
        ⟨ht'.1, ht'.2.1, ht'.2.2.2.1, ht'.2.2.2.2.1, ht'.2.2.2.2.2⟩⟩,
      (hCan p hp).2.2⟩,
    hDev0, hHF0, hMoserFlat, hFinSec, hSliceAn, hMjac_an, hF0_an, hE4A, hdensA, hE4inv,
    hPhysAll, hThk, hEvEq, hOv, hPtAll⟩
  · exact (min_le_left _ _).trans_lt (by linarith)
  · refine lt_min ?_ (lt_min ?_ ?_)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))).trans_lt (by linarith)
  · have h : δ_target ≤ r / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  · have h : δ_target ≤ R_hit / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  · refine lt_min ?_ ?_
    · have h : δ_target ≤ ρ_ray / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      linarith
    · have h : δ_target ≤ T_hit / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      linarith
  · exact hR_target_lt.trans_le (min_le_left _ _)
  · exact hR_target_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · exact hR_target_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact hR_target_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

/-! ### Part 5: Main Theorem (`S_6_3_wfree_finite_norm_from_readout_v1_v1`) -/

/-- `W`-free proof of `T_6_3_wfree_finite_norm_from_readout_v1` from the 9 closed Stage 1
Block I-B / I-C cards. -/
theorem S_6_3_wfree_finite_norm_from_readout_v1_v1
    (physTrans : T_5_9_finite_physical_transport_v1)
    (rehitComp : T_5_9_rehit_optical_comparison_v1)
    (srcHit : T_5_9_source_to_physical_hit_v1)
    (tubeShrink : T_5_9_stage_tube_shrink_v1)
    (finSec : T_5_9_offshell_finite_section_v1)
    (hitFlow : T_5_9_offshell_hit_flow_v1)
    (moserFlow : T_5_9_offshell_moser_flow_v1)
    (normalDev : T_5_9_offshell_normal_dev_v1)
    (opticsGeom : T_5_9_offshell_optics_geom_v1) :
    T_6_3_wfree_finite_norm_from_readout_v1 := by
  intro P hP k a ha E₀ U hCanRec
  obtain ⟨hUo, hretU, hclU, _hKU, hFamV2₀, hSupp₀, hStageEx⟩ := hCanRec
  obtain ⟨U₀, hU₀o, hretU₀, hclU₀U, hKU₀⟩ := b2f_between_open ha.2.1 hUo hretU
  have hU₀U : U₀ ⊆ U := subset_closure.trans hclU₀U
  have hclU₀base : closure U₀ ⊆ a.base := hclU₀U.trans (subset_closure.trans hclU)
  have hU₀base : U₀ ⊆ a.base := subset_closure.trans hclU₀base
  -- Build Block I-B off-shell normalizer package at every stage N
  have hex : ∀ N : ℕ, ∃ d : B2FStageData k N, B2FStageProp P a E₀ U U₀ d := fun N =>
    b2f_build_stage finSec hitFlow moserFlow normalDev opticsGeom
      hP ha hclU hFamV2₀ hU₀o hretU₀ hclU₀U hKU₀ N (hStageEx N)
  choose d hd using hex
  -- Monotonically shrink stage tubes of E₀ via C1 while keeping E.readout = E₀.readout
  let δ_mon : ℕ → ℝ := b2f_monSeq (fun N => (d N).δ_target)
  let R_mon : ℕ → ℝ := b2f_monSeq (fun N => (d N).R_target)
  have hmon : ∀ N, 0 < δ_mon N ∧ 1 < R_mon N ∧ δ_mon (N + 1) ≤ δ_mon N ∧ R_mon (N + 1) ≤ R_mon N :=
    fun N => ⟨b2f_monSeq_gt (fun n => (hd n).1) N, b2f_monSeq_gt (fun n => (hd n).2.1) N,
      b2f_monSeq_anti _ N, b2f_monSeq_anti _ N⟩
  obtain ⟨hFamV2, hSupp, hReadEq, hChartSub, hOvSub⟩ :=
    tubeShrink P a E₀ δ_mon R_mon hFamV2₀ hSupp₀ hmon
  let E : Sec5ExecutionTranscript k := p59ShrinkTranscriptTubes E₀ δ_mon R_mon
  let F : FiniteGenerationNormalization k :=
    { nearby := U₀
      domain := fun N _ => (d N).D
      jointCore := fun N s => U₀ ×ˢ (d N).D.core s
      X := fun N p s x => jetTrunc N (fun ε => (d N).Y P p ε s x)
      formalMetric := fun N p => (d N).formalMetric p }
  -- Hoisted family-uniform transcript on the single N-independent precompact open U₀ = F.nearby
  have hFamOn : HasFamilyUniformSec5TranscriptOn P a U₀ E := by
    refine ⟨hFamV2, hU₀o, hretU₀, hclU₀base, hKU₀, fun N => ?_⟩
    obtain ⟨δ_c, R_c, rPt_c, rDir_c, η_c, _, _, hStageN, _⟩ := hStageEx N
    obtain ⟨_, _, hδ_c, hR_c, _, hrPt_c, hrDir_c, hη_c, _, hStageRad, hStageTubes,
      _, _, _, _, _, _, _, _, hRawAn, hDensAn⟩ := hStageN
    refine ⟨rPt_c, rDir_c, min δ_c (δ_mon N), min R_c (R_mon N), η_c,
      hrPt_c, hrDir_c, lt_min hδ_c (hmon N).1, lt_min hR_c (hmon N).2.1, hη_c, ?_, ?_, ?_⟩
    · intro p hp
      refine ⟨(hStageRad p (hU₀U hp)).1, (hStageRad p (hU₀U hp)).2, fun i z hz => ?_⟩
      exact ⟨(hStageTubes p (hU₀U hp)).1 i
        (b2f_k5Tube_mono (min_le_left _ _) (min_le_left _ _) hz),
        b2f_k5Tube_mono (min_le_right _ _) (min_le_right _ _) hz⟩
    · exact fun a₁ b₁ => (hRawAn a₁ b₁).mono (prod_mono hU₀U subset_rfl)
    · exact hDensAn.mono (prod_mono hU₀U subset_rfl)
  refine ⟨E, F, hFamOn, hSupp, ⟨⟨hU₀o, hretU₀, hU₀base⟩, ?_, ?_⟩,
    ⟨δ_mon, R_mon, hmon, rfl, hU₀U⟩⟩
  · intro N s
    have hSkyN : ∀ s', StoredSkyCore s' ⊆ (d N).D.core s' := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, hSkyCore, _⟩ := hd N
      exact hSkyCore
    refine ⟨hU₀o.prod (b2f_isOpen_an11DomainCore _ _ _ _ _ _ _ _ s),
      prod_mono subset_rfl (hSkyN s), fun _ hz => hz⟩
  · intro N p hp
    have hD := hd N
    -- Unpack stage-N properties cleanly
    obtain ⟨hδt_pos, hRt_gt1, hρray_pos, hρray_c, hρray_min, h8ρray,
      hδbig_pos, hδbig_c, h3δbig, hRbig_gt1, hRbig_c, hRbig_2,
      hδt_big, hδt_min, h3δt_r4, h3δt_R2, h3δt_min,
      hRt_big, hRt_Rd, hRt_R1, hRt_ηinv,
      hrPt_pos, hρ₀_rPt, hη_5b, hδ, hRd1, hr, hrE, hr_ρ₀, hr_Kg, haff, hm, hδ₁, hR₁1, hR₁65, hη0, hη1,
      hρE, hρ_jac, hρ_jacT, hr_ode, hr_ode2, hρ_eq, hρX_eq, hρX_jac, h300,
      hδ₁R, h18R, h40R, h600T, h5076T, h5084E, hcanonR, hcanonδ,
      hBuf, _hSkyCore, hRad, hDens0, hCan, hDev0, hHF0, hMoserFlat, hFinSec, hSliceAn,
      hMjac_an, hF0_an, hE4A, hdensA, hE4inv, hPhysAll, hThk, hEvEq, hOv, hPtAll⟩ := hD
    have hp_base : p ∈ a.base := hU₀base hp
    have hp_U : p ∈ U := hU₀U hp
    have hδsm_pos : 0 < δ_mon N := (hmon N).1
    have hRsm_gt1 : 1 < R_mon N := (hmon N).2.1
    have hδsm_le : δ_mon N ≤ (d N).δ_target := b2f_monSeq_le _ N
    have hRsm_le : R_mon N ≤ (d N).R_target := b2f_monSeq_le _ N
    have hδsm_big : δ_mon N < (d N).δ_big := hδsm_le.trans_lt hδt_big
    have hRsm_big : R_mon N < (d N).R_big := hRsm_le.trans_lt hRt_big
    have hRsm_Rd : R_mon N < (d N).Rd := hRsm_le.trans_lt hRt_Rd
    have hRsm_R1 : R_mon N < (d N).R₁ := hRsm_le.trans_lt hRt_R1
    have hRsm_ηinv : R_mon N < (d N).η_ov⁻¹ := hRsm_le.trans_lt hRt_ηinv
    have hRsm_2 : R_mon N < 2 := hRsm_big.trans hRbig_2
    have hδsm_min : δ_mon N < min (d N).δ (min (d N).δ₁ ((d N).r / 4)) := hδsm_le.trans_lt hδt_min
    have hR_hit : 0 < (d N).R_hit := hHF0.2.2.1
    have h3RT : 3 * (d N).R_hit ≤ (d N).T_hit := hHF0.2.2.2.1
    have hRρ : (d N).R_hit < (d N).ρ₀ := hHF0.2.2.2.2.1
    have hT_hit : 0 < (d N).T_hit := by linarith
    have hρray_T : (d N).ρ_ray < (d N).T_hit :=
      (hρray_min.trans_le (min_le_right _ _)).trans (by linarith)
    -- Extract V2 strict source-stage properties for (E.stage N p, E.readout N p)
    have hC_stage : IsFiniteContactStage (E.stage N p) :=
      (hFamV2.1.1.1.2.2.2 p hp_base).1 N
    have hStrictV2 : IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (E.stage N p) (E.readout N p) :=
      (hFamV2.1.2 p hp_base N).1
    have hCorr := hStrictV2.1
    have hR_read : IsSourceStageReadout (E.stage N p) (E.readout N p) := hCorr.1
    have hRawOpt : IsRawFiniteOpticalReadout (E.stage N p) (E.readout N p).pointRadius
        (E.readout N p).directionRadius (E.readout N p).lift (E.readout N p).rayDomain := hCorr.2.1
    have hSel : IsSourceSelectedTractor (a.label p) (E.stage N p) (E.readout N p) := hCorr.2.2.1
    have hAff : IsSourceAffineOverlap (E.stage N p) (E.readout N p) := hCorr.2.2.2.1
    have hAn : IsAnalyticSourceReadout (E.stage N p) (E.readout N p) := (hFamV2.2.1 p hp_base N).1
    have hMulV2 : IsStrictSourceContactMultiplierV2 (E.stage N p) (E.readout N p) := hStrictV2.2.1
    have hSelV2 : IsStrictSourceSelectedTractorV2 (a.label p) (E.stage N p) (E.readout N p) := hStrictV2.2.2.1
    have hAffV2 : IsStrictSourceAffineOverlapV2 (a.label p) (E.stage N p) (E.readout N p) := hStrictV2.2.2.2
    -- Rewrite E.readout = E₀.readout in readout hypotheses
    have hR_eq : E.readout N p = E₀.readout N p := congrFun (congrFun hReadEq N) p
    have hRad' := hRad p hp
    have hDens0' := hDens0 p hp
    have hCan' := hCan p hp_U
    have hDev_p := hDev0.2.2.2.2.2.2.2.2.2.2.2 p hp
    have hε_in : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (q : ℂ × E'),
        AnalyticAt ℂ (fun v : ℂ × E' => ((p, v.1), v.2)) q :=
      fun _ => (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
    have hε_in2 : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (q : (ℂ × E') × ℂ),
        AnalyticAt ℂ (fun v : (ℂ × E') × ℂ => (((p, v.1.1), v.1.2), v.2)) q :=
      fun _ => ((analyticAt_const.prod (analyticAt_fst.comp analyticAt_fst)).prod
        (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd
    -- Shared analyticity & geometry hypotheses for C3a, C3b, C4
    have hg_an_p : ∀ a' b' : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => (d N).g_off p v.1 v.2 a' b')
        (ball (0 : ℂ) (d N).η_5b ×ˢ ball (0 : Point) (d N).ρ₀) := fun a' b' v hv =>
      (hDev0.2.2.2.2.2.2.1 a' b' ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × Point => ((p, w.1), w.2)) (hε_in v)
    have htn_an_p : AnalyticOnNhd ℂ (fun v : ℂ × MPt => (d N).toNormal p v.1 v.2)
        (ball (0 : ℂ) (d N).η_5b ×ˢ ball (0 : MPt) (d N).ρ₀) := fun v hv =>
      (hDev0.2.2.2.2.2.2.2.2.1 ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v)
    have hF_an_p : ∀ a' b' : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => (d N).F_hit ((p, v.1), v.2) a' b')
        (ball (0 : ℂ) (d N).η_5b ×ˢ ball (0 : Point) (d N).R_hit) := fun a' b' v hv =>
      (hHF0.2.2.2.2.2.1 a' b' ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × Point => ((p, w.1), w.2)) (hε_in v)
    have hγ_an_p : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => (d N).γ_hit ((p, v.1), v.2))
        (ball (0 : ℂ) (d N).η_5b ×ˢ flowDom (d N).R_hit 5 (d N).T_hit) := fun v hv =>
      (hHF0.2.2.2.2.2.2.1 ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × (Point × Point × ℂ) => ((p, w.1), w.2)) (hε_in v)
    have hA_an_p : ∀ l m' : Fin 6, AnalyticOnNhd ℂ
        (fun v : ℂ × (Point × Point × ℂ) => (d N).A_tr ((p, v.1), v.2) l m')
        (ball (0 : ℂ) (d N).η_5b ×ˢ flowDom (d N).R_hit 5 (d N).T_hit) := fun l m' v hv =>
      (hHF0.2.2.2.2.2.2.2.1 l m' ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
        (f := fun w : ℂ × (Point × Point × ℂ) => ((p, w.1), w.2)) (hε_in v)
    have hBig_p : ∀ i, ∀ w ∈ k5Tube (d N).δ_big (d N).R_big,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => (E.readout N p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
        (E.readout N p).lift.rayPoint 0 i w 0 = ft2RayBase i w ∧
        ‖ft2RayBase i w‖ < (d N).R_hit ∧
        (∀ t ∈ ball (0 : ℂ) (d N).ρ_ray, (E.readout N p).lift.rayPoint 0 i w t = ft2RayPoint i w t) ∧
        ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
          (E.readout N p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, 0) := by
      intro i w hw
      have hwc : w ∈ k5Tube (d N).δ_c (d N).R_c := b2f_k5Tube_mono hδbig_c hRbig_c hw
      have hc := hCan'.1 i w hwc
      have h0c : (0 : ℂ) ∈ ball (0 : ℂ) (d N).ρ₀_c := mem_ball_self (hρray_pos.trans hρray_c)
      rw [hR_eq]
      refine ⟨(hc.2 0 h0c).1, ?_, b2f_ft2RayBase_norm_lt hδbig_pos hRbig_2.le i hw |>.trans h3δbig,
        fun t ht => (hc.2 t (ball_subset_ball hρray_c.le ht)).2.1, (hc.2 0 h0c).2.2.1⟩
      rw [(hc.2 0 h0c).2.1]; unfold ft2RayPoint; simp
    have hSm_ray : ∀ i, ∀ w ∈ k5Tube (δ_mon N) (R_mon N),
        ball (0 : ℂ) (d N).ρ_ray ⊆ (E.readout N p).rayDomain i w ∧
        ‖ft2RayBase i w‖ + (2 * (d N).ρ_ray) * ‖ft2RayDir i w‖ < (d N).R_hit ∧
        ∀ t ∈ ball (0 : ℂ) (d N).ρ_ray,
          (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
            (E.readout N p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
          (E.readout N p).lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
          (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
            (E.readout N p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
          jetTrunc N (fun ε =>
            metricPair ((E.readout N p).lift.auxMetric ε
                ((E.readout N p).lift.rayPoint ε i w t))
              (deriv ((E.readout N p).lift.rayPoint ε i w) t)
              (deriv ((E.readout N p).lift.rayPoint ε i w) t)) = 0 ∧
          ∀ m' : Index, jetTrunc N (fun ε =>
            deriv (fun s => deriv ((E.readout N p).lift.rayPoint ε i w) s m') t +
              christoffelAction ((E.readout N p).lift.auxMetric ε)
                ((E.readout N p).lift.rayPoint ε i w t)
                (deriv ((E.readout N p).lift.rayPoint ε i w) t)
                (deriv ((E.readout N p).lift.rayPoint ε i w) t) m') = 0 := by
      intro i w hw
      have hwc : w ∈ k5Tube (d N).δ_c (d N).R_c :=
        b2f_k5Tube_mono (hδsm_big.le.trans hδbig_c) (hRsm_big.le.trans hRbig_c) hw
      have hc := hCan'.1 i w hwc
      rw [hR_eq]
      refine ⟨(ball_subset_ball hρray_c.le).trans hc.1, ?_,
        fun t ht => hc.2 t (ball_subset_ball hρray_c.le ht)⟩
      have hb := b2f_ft2RayBase_norm_lt hδsm_pos hRsm_2.le i hw
      have hd' := b2f_ft2RayDir_norm_lt hRsm_2 i hw
      have hprod : (2 * (d N).ρ_ray) * ‖ft2RayDir i w‖ ≤ (2 * (d N).ρ_ray) * 4 :=
        mul_le_mul_of_nonneg_left hd'.le (by linarith)
      linarith
    have hOv_hit : ∀ i j, ∀ z ∈ (E.stage N p).overlap i j,
        (E.readout N p).lift.hitTime 0 i j z = ft2HitTime i j z ∧
        ‖ft2HitTime i j z‖ < min (d N).ρ_ray ((d N).T_hit / 4) := by
      intro i j z hz
      have hz0 : z ∈ (E₀.stage N p).overlap i j := hz.1
      have hzS : z ∈ supplementTubeOverlap (δ_mon N) (R_mon N) i j := hOvSub N p i j hz
      rw [hR_eq]
      exact ⟨hCan'.2 i j z hz0,
        (b2f_ft2HitTime_norm_lt hδsm_pos hRsm_2.le i j hzS).trans (by linarith [h3δt_min])⟩
    -- Step 1: C3a (`T_5_9_source_to_physical_hit_v1`)
    obtain ⟨physicalHitTime, chartToPhysical, chartToSource, projectedVelocityScale, affineSlope, affineOrigin,
      hFields, hOvPhys, hSingle⟩ :=
      srcHit N (a.label p) P (E.stage N p) (E.readout N p)
        (d N).η_5b (d N).ρ₀ (d N).R_hit (d N).T_hit (d N).δ_big (d N).R_big (δ_mon N) (R_mon N)
        (d N).rPt_c (d N).ρ_ray
        ((d N).g_off p) ((d N).toNormal p)
        (fun ε x => (d N).F_hit ((p, ε), x)) (fun ε x v t => (d N).γ_hit ((p, ε), x, v, t))
        hP.1 hC_stage hR_read hAn hSel hMulV2
        hη_5b hR_hit h3RT hRρ hrPt_pos (by rw [hR_eq]; exact hRad'.1) hρ₀_rPt hρray_pos hρray_T
        hδsm_pos hδsm_big hRsm_gt1 hRsm_big hRbig_2 (by rw [hR_eq]; exact hRsm_Rd.le.trans hRad'.2.1)
        (hChartSub N p) (hOvSub N p) hBig_p
        (fun i z hz => let h := hSm_ray i z (hChartSub N p i hz)
          ⟨h.1, h.2.1, fun t ht => let ht' := h.2.2 t ht; ⟨ht'.2.2.2.1, ht'.2.2.2.2⟩⟩)
        hOv_hit (fun x hx => by rw [hR_eq]; exact hDens0' x hx)
        hg_an_p htn_an_p hF_an_p hγ_an_p
        (fun x hx => ⟨(hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).1, (hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).2.2⟩)
        (hHF0.2.2.2.2.2.2.2.2.2.1 p hp) (hHF0.2.2.2.2.2.2.2.2.2.2.1 p hp)
        (fun ε hε =>
          let hr' := hDev0.2.2.2.2.2.2.2.2.2.2.1 p hp ε hε
          let hh' := hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩
          ⟨hr'.1, fun x hx a' b' => by rw [hR_eq]; exact (hr'.2.2.2.2 x hx a' b').2, hh'.1, hh'.2.2⟩)
    -- Step 2: C3b (`T_5_9_finite_physical_transport_v1`)
    obtain ⟨bundleToPhysical, hPhysTrans⟩ :=
      physTrans N (a.label p) P (E.stage N p) (d N).D (E.readout N p)
        (d N).η_5b (d N).ρ₀ (d N).R_hit (d N).T_hit (d N).ρg (d N).Kg (d N).Tg
        (d N).δ_big (d N).R_big (δ_mon N) (R_mon N) (d N).rPt_c (d N).ρ_ray
        ((d N).g_off p) ((d N).fromNormal p) ((d N).toNormal p) ((d N).rawGeodesic p)
        (fun ε x => (d N).F_hit ((p, ε), x)) (fun ε x v t => (d N).γ_hit ((p, ε), x, v, t))
        (fun ε x v t => (d N).A_tr ((p, ε), x, v, t))
        physicalHitTime chartToPhysical chartToSource projectedVelocityScale affineSlope affineOrigin
        hP.1 hC_stage hR_read hAn hMulV2 hSelV2 hAffV2
        hη_5b hR_hit h3RT hRρ hDev0.2.2.2.1 hr_Kg hDev0.2.2.2.2.2.1 hr_ρ₀
        hrPt_pos (by rw [hR_eq]; exact hRad'.1) hρ₀_rPt hρray_pos hρray_T
        hδsm_pos hδsm_big hRsm_gt1 hRsm_big hRbig_2 (hChartSub N p) (hOvSub N p)
        (fun i w hw => let h := hBig_p i w hw; ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun i z hz => let h := hSm_ray i z (hChartSub N p i hz); ⟨h.1, h.2.1⟩)
        hOv_hit (fun x hx => by rw [hR_eq]; exact hDens0' x hx)
        hg_an_p htn_an_p hF_an_p hγ_an_p hA_an_p
        (fun x hx => ⟨(hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).1, (hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).2.2⟩)
        (hHF0.2.2.2.2.2.2.2.2.2.1 p hp) (hHF0.2.2.2.2.2.2.2.2.2.2.1 p hp)
        (fun ε hε =>
          let hr' := hDev0.2.2.2.2.2.2.2.2.2.2.1 p hp ε hε
          let hh' := hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩
          ⟨hr'.1, fun x hx a' b' => by rw [hR_eq]; exact (hr'.2.2.2.2 x hx a' b').2,
            hh'.1, hh'.2.1, hh'.2.2⟩)
        (by rw [hR_eq]; exact hDev_p.2.1)
        (fun x hx q => hDev_p.2.2.1 x (ball_subset_ball (le_min hr_ρ₀ hr_Kg) hx) q)
        hDev_p.2.2.2.1 hDev_p.2.2.2.2.1 hFields hOvPhys hSingle
    let L : FiniteSourceMetricLift :=
      { toRawSourceOpticalLift := (E.readout N p).lift
        metric := (d N).g_off p
        rawGeodesic := (d N).rawGeodesic p
        fromNormal := (d N).fromNormal p
        toNormal := (d N).toNormal p
        chartToPhysical := chartToPhysical
        chartToSource := chartToSource
        bundleToPhysical := bundleToPhysical
        affineOrigin := affineOrigin
        affineSlope := affineSlope
        projectedVelocityScale := projectedVelocityScale
        physicalHitTime := physicalHitTime }
    let A : FinitePhysicalRayFlow :=
      { ambientRadius := (d N).ρ₀
        chartRadius := (d N).R_hit
        velocityBound := 5
        timeRadius := (d N).T_hit
        frame := fun ε x => (d N).F_hit ((p, ε), x)
        geodesic := fun ε x v t => (d N).γ_hit ((p, ε), x, v, t)
        parallelTractor := fun ε x v t => (d N).A_tr ((p, ε), x, v, t) }
    -- Step 3: C4 (`T_5_9_rehit_optical_comparison_v1`)
    have hRehit : IsFiniteRehitOpticalComparison (E.stage N p) L ((d N).Y P p) ((d N).normalized P p) :=
      rehitComp P hP.1 N (a.label p) (E.stage N p) (E.readout N p)
        (d N).η_5b (d N).ρ₀ (d N).R_hit (d N).T_hit (d N).δ (d N).Rd (d N).r (d N).rg (d N).aff
        (d N).δ₁ (d N).R₁ (d N).η_ov (d N).m (d N).ρ (d N).ρX (d N).ρ_jac (d N).r_ode (d N).ρE
        (δ_mon N) (R_mon N) (d N).rPt_c (d N).ρ_ray
        ((d N).g_off p) ((d N).toNormal p)
        (fun v => (d N).F_hit ((p, v.1), v.2)) (fun v => (d N).γ_hit ((p, v.1), v.2))
        (fun v => (d N).I ((p, v.1), v.2)) (fun v => (d N).E4 ((p, v.1), v.2))
        (fun v => (d N).dens ((p, v.1), v.2)) (fun i v => (d N).M i ((p, v.1), v.2))
        (fun i v => (d N).Y_j i (((p, v.1.1), v.1.2), v.2))
        (fun i v => (d N).Z_j i (((p, v.1.1), v.1.2), v.2))
        (fun i v => (d N).F_0 i (((p, v.1.1), v.1.2), v.2))
        ((d N).Y_base p) L A
        hC_stage hR_read hAn hRawOpt hMulV2 hSel hAff
        hη_5b hR_hit h3RT hRρ hδ hRd1 hr hrE haff hm hδ₁ hR₁1 hR₁65 hη0 hη1
        hρE hρ_jac hρ_jacT hr_ode hr_ode2 hρ_eq hρX_eq hρX_jac h300
        hδ₁R h18R h40R h600T h5076T h5084E hcanonR hcanonδ
        hrPt_pos (by rw [hR_eq]; exact hRad'.1) hρ₀_rPt hρray_pos hρray_min
        hδsm_pos hδsm_min hRsm_gt1 hRsm_Rd hRsm_R1 (by rw [hR_eq]; exact hRsm_Rd.le.trans hRad'.2.1)
        (hChartSub N p) (hOvSub N p)
        hg_an_p htn_an_p
        (fun x hx => ⟨(hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).1,
          (hDev0.2.2.2.2.2.2.2.2.2.1 p hp x hx).2.2, by rw [hR_eq]; exact hDens0' x hx⟩)
        hDev_p.2.2.2.2.2.1 (hHF0.2.2.2.2.2.2.2.2.2.1 p hp) (hHF0.2.2.2.2.2.2.2.2.2.2.1 p hp)
        hF_an_p hγ_an_p
        (fun ε hε =>
          let hr' := hDev0.2.2.2.2.2.2.2.2.2.2.1 p hp ε hε
          let hh' := hHF0.2.2.2.2.2.2.2.2.2.2.2 (p, ε) ⟨hp, hε⟩
          ⟨hr'.1, fun x hx a' b' => by rw [hR_eq]; exact (hr'.2.2.2.2 x hx a' b').2, hh'.1, hh'.2.2⟩)
        (fun v hv => (hE4A ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
          (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v))
        (fun v hv => (hdensA ((p, v.1), v.2) ⟨⟨hp, hv.1⟩, hv.2⟩).comp
          (f := fun w : ℂ × MPt => ((p, w.1), w.2)) (hε_in v))
        (fun ε hε => hE4inv p hp ε hε)
        (hMoserFlat p hp)
        (fun i a' b' v hv => (hMjac_an i a' b' (((p, v.1.1), v.1.2), v.2) ⟨⟨⟨hp, hv.1.1⟩, hv.1.2⟩, hv.2⟩).comp
          (f := fun w : (ℂ × P9Pt) × ℂ => (((p, w.1.1), w.1.2), w.2)) (hε_in2 v))
        (fun i a' b' v hv => (hF0_an i a' b' (((p, v.1.1), v.1.2), v.2) ⟨⟨⟨hp, hv.1.1⟩, hv.1.2⟩, hv.2⟩).comp
          (f := fun w : (ℂ × P9Pt) × ℂ => (((p, w.1.1), w.1.2), w.2)) (hε_in2 v))
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hPhysTrans (hSliceAn p hp)
        (fun i q hq => hPhysAll i ((p, q.1), q.2) ⟨⟨hp, hq.1⟩, hq.2⟩)
        (fun ε hε => hThk p hp ε hε)
        (fun ε hε => hEvEq p hp ε hε)
        (fun ε hε => hOv p hp ε hε)
        (fun ε hε => hPtAll p hp ε hε)
        (fun i w hw =>
          let hr' := hSm_ray i w hw
          let hf' := hFields i w hw
          ⟨hr'.1, hr'.2.1, fun t ht => let ht' := hr'.2.2 t ht; ⟨ht'.1, ht'.2.1, ht'.2.2.1⟩,
            hf'.1, hf'.2.1, hf'.2.2.2.1, hf'.2.2.2.2.1,
            hf'.2.2.2.2.2.1, hf'.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.2⟩)
        (fun i j z hz =>
          let ho' := hOv_hit i j z hz
          let hzS := hOvSub N p i j hz
          ⟨ho'.1, ho'.2,
            b2f_supplementOverlap_subset_launchOverlapCore
              (hδsm_min.le.trans (min_le_left _ _)) hRsm_Rd.le hη0 hRsm_ηinv i j hzS,
            hzS.2.2⟩)
        (fun i z hz =>
          let hr' := hSm_ray i z (hChartSub N p i hz)
          let hs' := hSingle i z hz
          ⟨hr'.1,
            (b2f_ft2RayBase_norm_lt hδsm_pos hRsm_2.le i (hChartSub N p i hz)).trans (by linarith [h3δt_r4]),
            fun t ht => let ht' := hr'.2.2 t ht; let hst := hs'.2.2.2.2.2.2.2.2.2.2 t ht
              ⟨ht'.2.1, hst.1, hst.2.1, hst.2.2⟩⟩)
    -- Step 4: Assemble IsFullFiniteSourceNormalizationV2 at (N, p)
    refine ⟨hBuf, hDev_p.1, L, A, (d N).normalized P p, (d N).Y P p,
      rfl, by rw [hR_eq]; exact hRad'.2.2, by rw [hR_eq]; exact hRad'.2.1,
      hPhysTrans, hRehit, hFinSec p hp,
      (hPtAll p hp 0 (mem_ball_self hη_5b)).2.2.2.2.2.2.2.2.1,
      hSliceAn p hp, ?_, hDev_p.2.2.2.2.2.2, fun _ _ _ => rfl⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη_5b)] with ε hε
    obtain ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hPtAll p hp ε hε
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
