module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_canonical_transcript_adjacent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_tube_shrink_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_transition_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_finite_nine_graph_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_step_tractor_affine_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_holo_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_uniform_transcript_adjacent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_base_stage_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_hit_landing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_ray_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_optical_ode_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_time_zero_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_generated_stage_null_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_spatial_radial_eval
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_5_9_canonical_readout_transcript_v1` (Block I-C Card C1b)

Upgrades the Block I-A family-uniform V2 strict §5 execution transcript (`A8`) by shrinking stage
tubes via `C1` (`T_5_9_stage_tube_shrink_v1`) and splicing canonical explicit ray/fundamental
readouts on a precompact open neighborhood `U₀ ⊇ a.retained` (with `closure U₀ ⊆ U`), giving:
* `p`-uniform `(δ, R, rPt, rDir, η, ρ₀)` and `FT14LightStageChartFit` at every stage `N`;
* joint `(ε, w, t)` analyticity of `rayPoint` and `fundamental` (the latter via a 5D autonomous
  variation-of-constants ODE solved by `T_5_ft14_ray_core_v1.2.2.1`);
* uniform-in-`(ε, w)` `IsOpticalFundamentalOn (ball 0 ρ₀)` and flat-limit formulas;
* modulo-`ε^(N+1)` auxiliary-metric null-geodesic equations on `ball 0 ρ₀`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Set Filter
open ActualSpinTaylor
open scoped Topology BigOperators Classical

private class C1bCtx where
  f_tubeShrink : T_5_9_stage_tube_shrink_v1
  f_trConst : T_4_2_tractor_const_data
  f_trLin : T_4_2_tractor_linear
  f_flatAn : T_5_1_flat_transition_analytic_at
  f_nineUniq : T_5_2_finite_nine_graph_readout
  f_trAffV2 : T_5_4_strict_step_tractor_affine_v2
  f_sMult : T_5_7_strict_contact_multiplier_v1
  f_holo : T_5_9_family_holo_tools_v1
  f_famTr : T_5_9_fixed_rule_uniform_transcript_adjacent_v1
  f_coc : T_5_flat_charts_cocycle
  f_ct : T_5_flat_charts_contact
  f_linCurv : T_5_ft13_linearized_curvature_v1
  f_base : T_5_ft14_base_stage_v1
  f_hit : T_5_ft14_hit_landing_v1
  f_core : T_5_ft14_ray_core_v1
  f_jetCalc : T_5_ft14_step_jet_calculus_v1
  f_optOde : T_5_ft14_step_optical_ode_v1
  f_tz : T_5_ft14_time_zero_incidence_v1
  f_jcb : T_5_jet_coeff_basic
  f_nullSky : T_5_moser_generated_stage_null_sky_v1
  f_ampD : T_6_amp_coeff_spatial_deriv
  f_jct : T_6_jet_coeff_trunc_formula
  f_compCong : T_6_jet_multivariate_comp_congruent
  f_jtl : T_6_jet_trunc_lift
  f_hom : T_6_jet_trunc_ring_hom
  f_radEv : T_c_1_spatial_radial_eval
  f_osg : T_holo_osgood

private abbrev hTube [h : C1bCtx] : T_5_9_stage_tube_shrink_v1 := h.f_tubeShrink
private abbrev hTrC [h : C1bCtx] : T_4_2_tractor_const_data := h.f_trConst
private abbrev hTrL [h : C1bCtx] : T_4_2_tractor_linear := h.f_trLin
private abbrev hFlatA [h : C1bCtx] : T_5_1_flat_transition_analytic_at := h.f_flatAn
private abbrev hNine [h : C1bCtx] : T_5_2_finite_nine_graph_readout := h.f_nineUniq
private abbrev hTrAff [h : C1bCtx] : T_5_4_strict_step_tractor_affine_v2 := h.f_trAffV2
private abbrev hSMult [h : C1bCtx] : T_5_7_strict_contact_multiplier_v1 := h.f_sMult
private abbrev hHolo [h : C1bCtx] : T_5_9_family_holo_tools_v1 := h.f_holo
private abbrev hFamTr [h : C1bCtx] : T_5_9_fixed_rule_uniform_transcript_adjacent_v1 := h.f_famTr
private abbrev hCoc [h : C1bCtx] : T_5_flat_charts_cocycle := h.f_coc
private abbrev hCt [h : C1bCtx] : T_5_flat_charts_contact := h.f_ct
private abbrev hLC [h : C1bCtx] : T_5_ft13_linearized_curvature_v1 := h.f_linCurv
private abbrev hBase [h : C1bCtx] : T_5_ft14_base_stage_v1 := h.f_base
private abbrev hHit [h : C1bCtx] : T_5_ft14_hit_landing_v1 := h.f_hit
private abbrev hCore [h : C1bCtx] : T_5_ft14_ray_core_v1 := h.f_core
private abbrev hJC [h : C1bCtx] : T_5_ft14_step_jet_calculus_v1 := h.f_jetCalc
private abbrev hOpt [h : C1bCtx] : T_5_ft14_step_optical_ode_v1 := h.f_optOde
private abbrev hTZ [h : C1bCtx] : T_5_ft14_time_zero_incidence_v1 := h.f_tz
private abbrev hJCB [h : C1bCtx] : T_5_jet_coeff_basic := h.f_jcb
private abbrev hNS [h : C1bCtx] : T_5_moser_generated_stage_null_sky_v1 := h.f_nullSky
private abbrev hAmpD [h : C1bCtx] : T_6_amp_coeff_spatial_deriv := h.f_ampD
private abbrev hJCT [h : C1bCtx] : T_6_jet_coeff_trunc_formula := h.f_jct
private abbrev hCC [h : C1bCtx] : T_6_jet_multivariate_comp_congruent := h.f_compCong
private abbrev hJTL [h : C1bCtx] : T_6_jet_trunc_lift := h.f_jtl
private abbrev hHom [h : C1bCtx] : T_6_jet_trunc_ring_hom := h.f_hom
private abbrev hRad [h : C1bCtx] : T_c_1_spatial_radial_eval := h.f_radEv
private abbrev hOsg [h : C1bCtx] : T_holo_osgood := h.f_osg

/-! ### Part 1: Basic tube, chart-fit, `jetLift`, and analyticity helpers -/

private theorem c1b_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : AnalyticAt ℂ g y) (hf : AnalyticAt ℂ f x) (hxy : f x = y) :
    AnalyticAt ℂ (fun u => g (f u)) x :=
  AnalyticAt.comp_of_eq hg hf hxy

private theorem c1b_diffOn_snd {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F → G} {U : Set E} {V : Set F} {a : E}
    (hf : DifferentiableOn ℂ (fun q : E × F => f q.1 q.2) (U ×ˢ V)) (ha : a ∈ U) :
    DifferentiableOn ℂ (f a) V :=
  hf.comp ((differentiableOn_const (c := a)).prodMk differentiableOn_id) (fun _ hy => ⟨ha, hy⟩)

private theorem c1b_jt_congr [C1bCtx] (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc M f = jetTrunc M g := hJC.1.2.1 M h

private theorem c1b_jt_mul [C1bCtx] (M : ℕ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  hJC.1.2.2.2.2.2.2.1 M hf hg

private theorem c1b_jt_sum [C1bCtx] (M : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a) :=
  hJC.1.2.2.2.2.2.2.2.2.2.1 M s f hf

private theorem c1b_jt_fderiv_zero [C1bCtx] {ι : Type} [Fintype ι] (M : ℕ)
    (H : ℂ × (ι → ℂ) → ℂ) (y₀ : ι → ℂ) (hH : AnalyticAt ℂ H (0, y₀))
    (h0 : ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => H (ε, y)) = 0) (w : ι → ℂ) :
    ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => fderiv ℂ H (ε, y) (0, w)) = 0 :=
  hJC.2.1.2.2.2.2.2.2.1 M H y₀ hH h0 w

private theorem c1b_jt_comp_zero [C1bCtx] {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (H : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ) (hH : AnalyticAt ℂ H (0, Y 0))
    (hY : ∀ a : ι, AnalyticAt ℂ (fun ε => Y ε a) 0)
    (h0 : ∀ᶠ y in 𝓝 (Y 0), jetTrunc M (fun ε => H (ε, y)) = 0) :
    jetTrunc M (fun ε => H (ε, Y ε)) = 0 :=
  hJC.2.1.2.2.2.2.2.2.2.1 M H Y hH hY h0

private theorem c1b_ricci_zero_of_flat [C1bCtx] {g : MetricField} {x : MPt}
    (hev : g =ᶠ[𝓝 x] fun _ => FixedTangent.metric) (a b : Index) :
    generationRicci g x a b = 0 :=
  (hJC.2.2.2.2.2.2.2.2.2.1 hev a b).trans (hJC.2.2.2.2.2.2.2.2.2.2.1 x a b)

private theorem c1b_k5Tube_open (δ R : ℝ) : IsOpen (k5Tube δ R) := by
  have hlt : ∀ (q : Fin 5) (c : ℝ), IsOpen {z : P9Pt | ‖z q‖ < c} := fun q c =>
    isOpen_lt (continuous_norm.comp (continuous_apply q)) continuous_const
  exact (hlt 0 δ).inter ((hlt 1 δ).inter ((hlt 3 δ).inter ((hlt 2 R).inter (hlt 4 R))))

private theorem c1b_k5Overlap_open (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have part (p : Prop) (v : Fin 5) : IsOpen {z : P9Pt | p → z v ≠ 0} := by
    by_cases h : p
    · simpa only [h, true_implies] using
        (isOpen_ne_fun (continuous_apply v) continuous_const : IsOpen {z : P9Pt | z v ≠ 0})
    · simp [h]
  exact (part (i.1 ≠ j.1) 4).inter (part (i.2 ≠ j.2) 2)

private theorem c1b_tube_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    k5Tube δ₁ R₁ ⊆ k5Tube δ₂ R₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
   hz.2.2.2.1.trans_le hR, hz.2.2.2.2.trans_le hR⟩

private theorem c1b_overlap_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂)
    (i j : K5Chart) : supplementTubeOverlap δ₁ R₁ i j ⊆ supplementTubeOverlap δ₂ R₂ i j :=
  fun _ hz => ⟨c1b_tube_mono hδ hR hz.1, hz.2.1, c1b_tube_mono hδ hR hz.2.2⟩

private theorem c1b_sign_norm (i : K5Chart) : ‖ft2Sign i‖ = 1 := by
  unfold ft2Sign; split_ifs <;> simp

private theorem c1b_rayBase_norm_le {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (i : K5Chart) {z : P9Pt} (hz : z ∈ k5Tube δ R) :
    ‖ft2RayBase i z‖ ≤ (1 + R) * δ := by
  obtain ⟨h0, h1, h3, -, h4⟩ := hz
  have hb : 0 ≤ (1 + R) * δ := by positivity
  refine (pi_norm_le_iff_of_nonneg hb).2 fun u => ?_
  have hc0 : ‖z 0 + z 4 * z 3‖ ≤ (1 + R) * δ := by
    calc ‖z 0 + z 4 * z 3‖ ≤ ‖z 0‖ + ‖z 4 * z 3‖ := norm_add_le _ _
      _ = ‖z 0‖ + ‖z 4‖ * ‖z 3‖ := by rw [norm_mul]
      _ ≤ δ + R * δ := add_le_add h0.le (mul_le_mul h4.le h3.le (norm_nonneg _) hR)
      _ = (1 + R) * δ := by ring
  have hc1 : ‖z 1‖ ≤ (1 + R) * δ := by nlinarith
  have hc2 : ‖-z 3‖ ≤ (1 + R) * δ := by rw [norm_neg]; nlinarith
  have hc3 : ‖(0 : ℂ)‖ ≤ (1 + R) * δ := by rw [norm_zero]; exact hb
  unfold ft2RayBase ft2Coord; split_ifs <;> assumption

private theorem c1b_rayDir_norm_le {δ R : ℝ} (hR : 1 ≤ R)
    (i : K5Chart) {z : P9Pt} (hz : z ∈ k5Tube δ R) :
    ‖ft2RayDir i z‖ ≤ R ^ 2 := by
  obtain ⟨-, -, -, h2, h4⟩ := hz
  have hR0 : 0 ≤ R := by linarith
  have hb : 0 ≤ R ^ 2 := by positivity
  unfold ft2RayDir; rw [norm_smul, c1b_sign_norm, one_mul]
  refine (pi_norm_le_iff_of_nonneg hb).2 fun u => ?_
  have hc0 : ‖z 2 * z 4‖ ≤ R ^ 2 := by
    rw [norm_mul, sq]; exact mul_le_mul h2.le h4.le (norm_nonneg _) hR0
  have hc1 : ‖-z 4‖ ≤ R ^ 2 := by rw [norm_neg]; nlinarith
  have hc2 : ‖-z 2‖ ≤ R ^ 2 := by rw [norm_neg]; nlinarith
  have hc3 : ‖(1 : ℂ)‖ ≤ R ^ 2 := by rw [norm_one]; nlinarith
  unfold ft2Coord; split_ifs <;> assumption

private theorem c1b_hitTime_norm_lt {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    (i j : K5Chart) {z : P9Pt} (hz : z ∈ supplementTubeOverlap δ R i j) :
    ‖ft2HitTime i j z‖ < (2 + R) * δ := by
  unfold ft2HitTime ft2RayPoint
  rw [zero_smul, add_zero, norm_mul, c1b_sign_norm, one_mul]
  have hle := (norm_le_pi_norm (ft2RayBase j (k5Transition i j z)) (p1Other i.2, p1Other i.1)).trans
    (c1b_rayBase_norm_le hδ (by linarith) j hz.2.2)
  linarith

private theorem c1b_chartFit_of_tube {M : ℕ} (C : GenerationStage M) {δ R rPt rDir ρ₀ : ℝ}
    (hδ : 0 < δ) (hR : 1 < R) (hRdir : R < rDir) (hρ₀ : ρ₀ = (2 + R) * δ)
    (hfit : (1 + R) * δ + (2 * ρ₀) * R ^ 2 < rPt)
    (hCh : C.chart = fun _ => k5Tube δ R) (hOv : C.overlap = supplementTubeOverlap δ R) :
    FT14LightStageChartFit C rPt rDir ρ₀ ∧
    ∀ i, ∀ w ∈ k5Tube δ R,
      ‖w 2‖ < rDir ∧ ‖w 4‖ < rDir ∧ ‖ft2RayBase i w‖ + (2 * ρ₀) * ‖ft2RayDir i w‖ < rPt := by
  have hρ0_pos : 0 < ρ₀ := by rw [hρ₀]; positivity
  have htube : ∀ i, ∀ w ∈ k5Tube δ R,
      ‖w 2‖ < rDir ∧ ‖w 4‖ < rDir ∧ ‖ft2RayBase i w‖ + (2 * ρ₀) * ‖ft2RayDir i w‖ < rPt := by
    intro i w hw
    refine ⟨hw.2.2.2.1.trans hRdir, hw.2.2.2.2.trans hRdir, ?_⟩
    have hb := c1b_rayBase_norm_le hδ (by linarith) i hw
    have hd := c1b_rayDir_norm_le hR.le i hw
    nlinarith
  refine ⟨⟨hρ0_pos, fun i z hz => htube i z (by rwa [hCh] at hz), fun i j z hz => ?_⟩, htube⟩
  rw [hOv] at hz
  rw [hρ₀]
  exact c1b_hitTime_norm_lt hδ hR i j hz

private theorem c1b_k5Transition_2 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

private theorem c1b_k5Transition_4 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

private theorem c1b_annulus_of_overlap {δ R rDir : ℝ} (hR : 1 < R) (hRdir : R ≤ rDir)
    (i j : K5Chart) {z : P9Pt} (hz : z ∈ supplementTubeOverlap δ R i j) :
    (i.2 ≠ j.2 → rDir⁻¹ < ‖z 2‖) ∧ (i.1 ≠ j.1 → rDir⁻¹ < ‖z 4‖) := by
  have hr0 : 0 < rDir := by linarith
  refine ⟨fun h2 => ?_, fun h4 => ?_⟩
  · have htr : ‖(z 2)⁻¹‖ < R := by
      have h := hz.2.2.2.2.2.1
      simp only [c1b_k5Transition_2, h2, ↓reduceIte] at h; exact h
    have hz2_ne : z 2 ≠ 0 := hz.2.1.2 h2
    have hpos : 0 < ‖z 2‖ := norm_pos_iff.2 hz2_ne
    rw [norm_inv] at htr
    have hlt : ‖z 2‖⁻¹ < rDir := htr.trans_le hRdir
    have h1 := mul_lt_mul_of_pos_right hlt hpos
    rw [inv_mul_cancel₀ hpos.ne'] at h1
    have h2' := mul_lt_mul_of_pos_left h1 (inv_pos.2 hr0)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul] at h2'
  · have htr : ‖(z 4)⁻¹‖ < R := by
      have h := hz.2.2.2.2.2.2
      simp only [c1b_k5Transition_4, h4, ↓reduceIte] at h; exact h
    have hz4_ne : z 4 ≠ 0 := hz.2.1.1 h4
    have hpos : 0 < ‖z 4‖ := norm_pos_iff.2 hz4_ne
    rw [norm_inv] at htr
    have hlt : ‖z 4‖⁻¹ < rDir := htr.trans_le hRdir
    have h1 := mul_lt_mul_of_pos_right hlt hpos
    rw [inv_mul_cancel₀ hpos.ne'] at h1
    have h2' := mul_lt_mul_of_pos_left h1 (inv_pos.2 hr0)
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul] at h2'

private theorem c1b_jetLift_zero [C1bCtx] (M : ℕ) (a : JetAlgebra M) :
    jetLift M a 0 = residue M a :=
  hJC.1.1 M a

private theorem c1b_jetLift_eq_sum [C1bCtx] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact (hJCB M).2.2.1 a k hk

private theorem c1b_jetCoeff_all_diff [C1bCtx] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℕ} {U : Set E} {f : E → JetAlgebra M}
    (hf : ∀ l ≤ M, DifferentiableOn ℂ (fun x => jetCoeff M (f x) l) U) :
    JetHolomorphicOn M f U := by
  intro l
  by_cases hl : l ≤ M
  · exact hf l hl
  · have hzero : (fun x => jetCoeff M (f x) l) = fun _ => 0 :=
      funext fun x => (hJCB M).2.2.1 (f x) l (Nat.lt_of_not_ge hl)
    rw [hzero]
    exact differentiableOn_const 0

private theorem c1b_polyLift_analyticAt [C1bCtx]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) (ε₀ : ℂ) {z : E} (hz : z ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (ε₀, z) := by
  have e : (fun p : ℂ × E => jetLift M (f p.2) p.1) =
      fun p => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f p.2) l * p.1 ^ l :=
    funext fun p => c1b_jetLift_eq_sum M (f p.2) p.1
  rw [e]
  refine Finset.analyticAt_fun_sum (Finset.range (M + 1)) fun l _ => ?_
  have hc : AnalyticAt ℂ (fun w : E => jetCoeff M (f w) l) z :=
    hOsg E U (fun w => jetCoeff M (f w) l) hU (hf l) z hz
  exact (c1b_comp hc analyticAt_snd rfl).fun_mul (analyticAt_fst.pow l)

private theorem c1b_polyLift_diffOn [C1bCtx]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) :
    DifferentiableOn ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (Set.univ ×ˢ U) :=
  fun p hp => (c1b_polyLift_analyticAt hU f hf p.1 hp.2).differentiableAt.differentiableWithinAt

private theorem c1b_eqOn_ball_of_eventuallyEq {r : ℝ} (hr : 0 < r) {f g : MPt → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : MPt) r))
    (hg : AnalyticOnNhd ℂ g (ball (0 : MPt) r))
    (hev : f =ᶠ[𝓝 (0 : MPt)] g) :
    ∀ x ∈ ball (0 : MPt) r, f x = g x :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball (0 : MPt) r).isPreconnected
    (mem_ball_self hr) hev

private theorem c1b_jetAlgebra0_eq_algebraMap [C1bCtx] (a : JetAlgebra 0) :
    a = algebraMap ℂ (JetAlgebra 0) (residue 0 a) := by
  apply (hJCB 0).2.2.2.2.2
  intro l hl
  have hl0 : l = 0 := Nat.le_zero.mp hl
  subst hl0
  rw [(hJCB 0).2.2.2.1]
  simp only [↓reduceIte]
  have h0 := c1b_jetLift_zero 0 a
  rw [c1b_jetLift_eq_sum 0 a 0] at h0
  simpa using h0

private theorem c1b_fderiv_flat (i : K5Chart) (q : K5Dir) (x : MPt) :
    fderiv ℂ (fun y => ft2FlatScalar i y q) x = ft2ScalarCLM i q := by
  have e : (fun y => ft2FlatScalar i y q) = ⇑(ft2ScalarCLM i q) :=
    funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
  rw [e]
  exact (ft2ScalarCLM i q).fderiv

private theorem c1b_metric_mulVec_ft2RayDir (i : K5Chart) (z : P9Pt) :
    FixedTangent.metric *ᵥ ft2RayDir i z =
      fun j => ft2FlatScalar i (Pi.single j 1) ![z 2, z 4] := by
  funext ⟨a, b⟩
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      FixedTangent.metric, epsilonLower, ft2RayDir, ft2Coord, ft2Sign, ft2FlatScalar,
      p1Hat, p1Other]

private theorem c1b_vel_eq_ft2RayDir (i : K5Chart) (z : P9Pt) :
    (FixedTangent.metric)⁻¹ *ᵥ (fun j => ft2FlatScalar i (Pi.single j 1) ![z 2, z 4]) =
      ft2RayDir i z := by
  rw [← c1b_metric_mulVec_ft2RayDir i z, Matrix.mulVec_mulVec,
    Matrix.inv_eq_right_inv metric_mul_self, metric_mul_self, Matrix.one_mulVec]

/-! ### Part 2: Stage `N = 0` canonical flat readout at arbitrary `(δ, R, rPt, rDir, ρ₀)` -/

private def c1bFlatConnVec (lam : ℂ) (k : Point) (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  trVec (-metricPair FixedTangent.metric k (trMu u))
    (((lam / 6) * u 0 + u 5) • k)
    (-(lam / 6) * metricPair FixedTangent.metric k (trMu u))

private def c1bFlatConnMat (lam : ℂ) (k : Point) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun l m => c1bFlatConnVec lam k (Pi.single m 1) l

private def c1bFlatTractorTransport (lam : ℂ) (k : Point) (t : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  1 - t • c1bFlatConnMat lam k +
    (t ^ 2 / 2) • (c1bFlatConnMat lam k * c1bFlatConnMat lam k)

private def c1bFlatRaw (Λ ε : ℂ) : RayTuple K5Chart :=
  (fun _ => Set.univ, k5Overlap, k5Transition, fun _ z => k5AlphaCLM z, k5Multiplier,
    fun _ _ _ _ => ((false, false), 0),
    fun i j z => c1bFlatTractorTransport (ε * Λ) (ft2RayDir i z) (ft2HitTime i j z),
    fun _ _ => trFormMatAt FixedTangent.metric,
    fun _ _ => trI (ε * Λ),
    fun _ _ => trX,
    fun i z => trTheta (ft2RayDir i z))

private def c1bFlatReadout (Λ : ℂ) (rPt rDir ρ₀ : ℝ) : SourceStageReadout where
  pointRadius := rPt
  directionRadius := rDir
  lift := { ft2Lift with raw := c1bFlatRaw Λ }
  rayDomain := fun _ _ => Metric.ball (0 : ℂ) ρ₀

private theorem c1bFlat_christoffel_zero (x v μ : Point) :
    christoffelAction (fun _ => FixedTangent.metric) x v μ = 0 := by
  funext m
  simp only [christoffelAction, Pi.zero_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have hc : connection (fun _ => FixedTangent.metric)
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun _ => FixedTangent.metric))
      x a b m = 0 := by
    simp [connection, metricFirst, CoordinateCurvature.lowerConnection, coordPartial]
    exact congrFun (Matrix.mulVec_zero _) m
  rw [hc, zero_mul, zero_mul]

private theorem c1bFlat_trConn_eq (lam : ℂ) (x k : Point) (u : Fin 6 → ℂ) :
    trConn lam (fun _ => FixedTangent.metric) x k u = c1bFlatConnVec lam k u := by
  unfold trConn c1bFlatConnVec
  rw [c1bFlat_christoffel_zero, zero_add]

private theorem c1bFlat_connMat_mulVec [C1bCtx] (lam : ℂ) (k : Point) (u : Fin 6 → ℂ) :
    (c1bFlatConnMat lam k).mulVec u = c1bFlatConnVec lam k u := by
  funext l
  rw [← c1bFlat_trConn_eq lam 0 k u, hTrL.2.2.2.2.1]
  simp only [Matrix.mulVec, dotProduct, c1bFlatConnMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun m _ => by rw [c1bFlat_trConn_eq lam 0 k]

private theorem c1bFlat_connMat_smul [C1bCtx] (lam c : ℂ) (k : Point) :
    c1bFlatConnMat lam (c • k) = c • c1bFlatConnMat lam k := by
  ext l m
  simp only [c1bFlatConnMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← c1bFlat_trConn_eq lam 0 (c • k), ← c1bFlat_trConn_eq lam 0 k,
    (hTrL.2.2.2.1 lam (fun _ => FixedTangent.metric) 0 k 0 (Pi.single m 1) 0 c).2.2.2]
  rfl

private theorem c1bFlat_connVec_trI [C1bCtx] (lam : ℂ) (k : Point) :
    c1bFlatConnVec lam k (trI lam) = 0 := by
  have h1 := hTrC.1 1 (-lam / 6) 0
  unfold c1bFlatConnVec trI
  rw [h1.1, h1.2.1, h1.2.2]
  have hmp : metricPair FixedTangent.metric k 0 = 0 := by simp [metricPair]
  have hsc : (lam / 6) * 1 + -lam / 6 = 0 := by ring
  rw [hmp, hsc, neg_zero, mul_zero, zero_smul]
  funext l; unfold trVec; split_ifs <;> rfl

private theorem c1bFlat_connVec_trTheta [C1bCtx] (lam : ℂ) (k : Point)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    c1bFlatConnVec lam k (trTheta k) = 0 := by
  have h1 := hTrC.1 0 0 k
  unfold c1bFlatConnVec trTheta
  rw [h1.1, h1.2.1, h1.2.2, hnull]
  funext l; unfold trVec; split_ifs <;> simp

private theorem c1bFlat_connVec_trX [C1bCtx] (lam : ℂ) (k : Point) :
    c1bFlatConnVec lam k trX = trTheta k := by
  have h1 := hTrC.1 0 1 0
  unfold c1bFlatConnVec trX trTheta
  rw [h1.1, h1.2.1, h1.2.2]
  have hmp : metricPair FixedTangent.metric k 0 = 0 := by simp [metricPair]
  rw [hmp]; simp

private theorem c1bFlat_connMat_cube [C1bCtx] (lam : ℂ) (k : Point)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    c1bFlatConnMat lam k * c1bFlatConnMat lam k * c1bFlatConnMat lam k = 0 := by
  have hvec : ∀ u : Fin 6 → ℂ,
      (c1bFlatConnMat lam k).mulVec ((c1bFlatConnMat lam k).mulVec ((c1bFlatConnMat lam k).mulVec u)) = 0 := by
    intro u
    rw [c1bFlat_connMat_mulVec, c1bFlat_connMat_mulVec, c1bFlat_connMat_mulVec]
    have h1 := hTrC.1 (-metricPair FixedTangent.metric k (trMu u))
      (-(lam / 6) * metricPair FixedTangent.metric k (trMu u))
      (((lam / 6) * u 0 + u 5) • k)
    have hmp1 : metricPair FixedTangent.metric k (((lam / 6) * u 0 + u 5) • k) = 0 := by
      simp only [metricPair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [show dotProduct k (FixedTangent.metric.mulVec k) = 0 from hnull, mul_zero]
    have hA2 : c1bFlatConnVec lam k (c1bFlatConnVec lam k u) =
        (-(lam / 3) * metricPair FixedTangent.metric k (trMu u)) • trTheta k := by
      unfold c1bFlatConnVec; rw [h1.1, h1.2.1, h1.2.2, hmp1]
      funext l; simp only [Pi.smul_apply, smul_eq_mul, trTheta, trVec]; split_ifs <;> ring
    rw [hA2, ← c1bFlat_connMat_mulVec, Matrix.mulVec_smul, c1bFlat_connMat_mulVec,
      c1bFlat_connVec_trTheta lam k hnull, smul_zero]
  ext l m
  have h1 : (c1bFlatConnMat lam k * c1bFlatConnMat lam k * c1bFlatConnMat lam k).mulVec
      (Pi.single m 1) l = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrFun (hvec (Pi.single m 1)) l
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1

private theorem c1bFlat_connMat_skew [C1bCtx] (lam : ℂ) (k : Point) :
    (c1bFlatConnMat lam k).transpose * trFormMatAt FixedTangent.metric =
      -(trFormMatAt FixedTangent.metric * c1bFlatConnMat lam k) := by
  have hbil : ∀ u v : Fin 6 → ℂ,
      trFormAt FixedTangent.metric (c1bFlatConnVec lam k u) v +
        trFormAt FixedTangent.metric u (c1bFlatConnVec lam k v) = 0 := by
    intro u v
    have hu := hTrC.1 (-metricPair FixedTangent.metric k (trMu u))
      (-(lam / 6) * metricPair FixedTangent.metric k (trMu u)) (((lam / 6) * u 0 + u 5) • k)
    have hv := hTrC.1 (-metricPair FixedTangent.metric k (trMu v))
      (-(lam / 6) * metricPair FixedTangent.metric k (trMu v)) (((lam / 6) * v 0 + v 5) • k)
    have hmp_l : ∀ (a : ℂ) (w : Point),
        metricPair FixedTangent.metric (a • k) w = a * metricPair FixedTangent.metric k w :=
      fun a w => by simp [metricPair, smul_dotProduct, smul_eq_mul]
    have hmp_r : ∀ (a : ℂ) (w : Point),
        metricPair FixedTangent.metric w (a • k) = a * metricPair FixedTangent.metric k w := by
      intro a w
      simp only [metricPair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [FixedTangent.metric_symmetric b c]; ring
    unfold trFormAt c1bFlatConnVec
    rw [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2, hmp_l, hmp_r]; ring
  ext l m
  have h := hbil (Pi.single l 1) (Pi.single m 1)
  rw [← c1bFlat_connMat_mulVec, ← c1bFlat_connMat_mulVec, ← hTrL.2.1, ← hTrL.2.1] at h
  have h1 : bundleForm (trFormMatAt FixedTangent.metric)
      ((c1bFlatConnMat lam k).mulVec (Pi.single l 1)) (Pi.single m 1) =
      ((c1bFlatConnMat lam k).transpose * trFormMatAt FixedTangent.metric) l m := by
    simp only [bundleForm, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : bundleForm (trFormMatAt FixedTangent.metric)
      (Pi.single l 1) ((c1bFlatConnMat lam k).mulVec (Pi.single m 1)) =
      (trFormMatAt FixedTangent.metric * c1bFlatConnMat lam k) l m := by
    simp only [bundleForm, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2] at h; simp only [Matrix.neg_apply]; linear_combination h

private theorem c1bFlat_transport_preserves_H [C1bCtx] (lam : ℂ) (k : Point) (t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    (c1bFlatTractorTransport lam k t).transpose * trFormMatAt FixedTangent.metric *
      c1bFlatTractorTransport lam k t = trFormMatAt FixedTangent.metric := by
  unfold c1bFlatTractorTransport
  set A := c1bFlatConnMat lam k
  set H := trFormMatAt FixedTangent.metric
  have hA3 : A * A * A = 0 := c1bFlat_connMat_cube lam k hnull
  have h3l : A * (A * A) = 0 := by rw [← Matrix.mul_assoc, hA3]
  have hA4 : A * A * (A * A) = 0 := by calc A * A * (A * A) = (A * A * A) * A := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hA3, Matrix.zero_mul]
  have hskew : A.transpose * H = -(H * A) := c1bFlat_connMat_skew lam k
  have hskew2 : (A * A).transpose * H = H * (A * A) := by
    calc (A * A).transpose * H = A.transpose * (A.transpose * H) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A.transpose * (-(H * A)) := by rw [hskew]
      _ = -((A.transpose * H) * A) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(-(H * A) * A) := by rw [hskew]
      _ = H * (A * A) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hLHS : (1 - t • A + (t ^ 2 / 2) • (A * A)).transpose * H =
      H * (1 + t • A + (t ^ 2 / 2) • (A * A)) := by
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      hskew, hskew2, smul_neg, sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rw [hLHS, Matrix.mul_assoc]
  have hprod : (1 + t • A + (t ^ 2 / 2) • (A * A)) * (1 - t • A + (t ^ 2 / 2) • (A * A)) = 1 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hA3, h3l, hA4, smul_zero]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  rw [hprod, Matrix.mul_one]

private theorem c1bFlat_transport_mul [C1bCtx] (lam : ℂ) (k : Point) (s t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    c1bFlatTractorTransport lam k s * c1bFlatTractorTransport lam k t =
      c1bFlatTractorTransport lam k (s + t) := by
  unfold c1bFlatTractorTransport
  set A := c1bFlatConnMat lam k
  have hA3 : A * A * A = 0 := c1bFlat_connMat_cube lam k hnull
  have h3l : A * (A * A) = 0 := by rw [← Matrix.mul_assoc, hA3]
  have hA4 : A * A * (A * A) = 0 := by calc A * A * (A * A) = (A * A * A) * A := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hA3, Matrix.zero_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hA3, h3l, hA4, smul_zero]
  ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring

private theorem c1bFlat_transport_smul [C1bCtx] (lam c : ℂ) (k : Point) (t : ℂ) :
    c1bFlatTractorTransport lam (c • k) t = c1bFlatTractorTransport lam k (c * t) := by
  ext a b
  simp only [c1bFlatTractorTransport, c1bFlat_connMat_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private theorem c1bFlat_transport_trI [C1bCtx] (lam : ℂ) (k : Point) (t : ℂ) :
    (c1bFlatTractorTransport lam k t).mulVec (trI lam) = trI lam := by
  have hz : c1bFlatConnVec lam k 0 = 0 := by rw [← c1bFlat_connMat_mulVec, Matrix.mulVec_zero]
  simp only [c1bFlatTractorTransport, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, c1bFlat_connMat_mulVec, c1bFlat_connVec_trI,
    hz, smul_zero, sub_zero, add_zero]

private theorem c1bFlat_transport_trTheta [C1bCtx] (lam : ℂ) (k : Point) (t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    (c1bFlatTractorTransport lam k t).mulVec (trTheta k) = trTheta k := by
  have hz : c1bFlatConnVec lam k 0 = 0 := by rw [← c1bFlat_connMat_mulVec, Matrix.mulVec_zero]
  simp only [c1bFlatTractorTransport, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, c1bFlat_connMat_mulVec,
    c1bFlat_connVec_trTheta lam k hnull, hz, smul_zero, sub_zero, add_zero]

private theorem c1bFlat_transport_trX [C1bCtx] (lam : ℂ) (k : Point) (t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) :
    (c1bFlatTractorTransport lam k t).mulVec trX = trX - t • trTheta k := by
  simp only [c1bFlatTractorTransport, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, c1bFlat_connMat_mulVec, c1bFlat_connVec_trX,
    c1bFlat_connVec_trTheta lam k hnull, smul_zero, add_zero]

private theorem c1bFlat_transport_hasDerivAt [C1bCtx] (lam : ℂ) (k : Point) (t : ℂ)
    (hnull : metricPair FixedTangent.metric k k = 0) (u : Fin 6 → ℂ) :
    HasDerivAt (fun s => (c1bFlatTractorTransport lam k s).mulVec u)
      (-c1bFlatConnVec lam k ((c1bFlatTractorTransport lam k t).mulVec u)) t := by
  refine hJC.2.1.1 fun l => ?_
  set A := c1bFlatConnMat lam k
  have hA3 : A * A * A = 0 := c1bFlat_connMat_cube lam k hnull
  have hfun : (fun s => (c1bFlatTractorTransport lam k s).mulVec u l) =
      fun s => u l - s * A.mulVec u l + (s ^ 2 / 2) * (A * A).mulVec u l := funext fun s => by
    change ((1 - s • A + (s ^ 2 / 2) • (A * A)).mulVec u) l = _
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  have hd1 : HasDerivAt (fun s : ℂ => u l - s * A.mulVec u l) (-(A.mulVec u l)) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (A.mulVec u l)).const_sub (u l)
  have hd2 : HasDerivAt (fun s : ℂ => (s ^ 2 / 2) * (A * A).mulVec u l)
      (t * (A * A).mulVec u l) t := by
    have hp : HasDerivAt (fun s : ℂ => s ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const (2 : ℂ)
      convert h using 1; ring
    exact hp.mul_const ((A * A).mulVec u l)
  have hval : (-c1bFlatConnVec lam k ((c1bFlatTractorTransport lam k t).mulVec u)) l =
      -(A.mulVec u l) + t * (A * A).mulVec u l := by
    rw [Pi.neg_apply, ← c1bFlat_connMat_mulVec]
    change -(A.mulVec ((1 - t • A + (t ^ 2 / 2) • (A * A)).mulVec u) l) = _
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hA3, Matrix.zero_mulVec, smul_zero, add_zero,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hval]; exact hd1.add hd2

private theorem c1bFlat_ray_deriv (i : K5Chart) (z : P9Pt) (t : ℂ) :
    deriv (ft2RayPoint i z) t = ft2RayDir i z := by
  have h := ((hasDerivAt_id' t).smul_const (ft2RayDir i z)).const_add (ft2RayBase i z)
  rw [one_smul] at h; exact h.deriv

private theorem c1bFlat_hitTime_self [C1bCtx] (i : K5Chart) (z : P9Pt) :
    ft2HitTime i i z = 0 := by
  have htr : k5Transition i i z = z := (hCoc.1 i z).2.1
  unfold ft2HitTime ft2RayPoint; rw [htr, zero_smul, add_zero]
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayBase, ft2Coord, p1Hat, p1Other]

private theorem c1bFlat_hitTime_cocycle [C1bCtx] (i j l : K5Chart) (z : P9Pt)
    (hij : z ∈ k5Overlap i j) (hjl : k5Transition i j z ∈ k5Overlap j l) :
    ft2HitTime i l z =
      ft2HitTime i j z + k5Multiplier i j z * ft2HitTime j l (k5Transition i j z) := by
  have hil : z ∈ k5Overlap i l := (hCoc.2.2.1 i j l z hij hjl).1
  have hcomp : k5Transition j l (k5Transition i j z) = k5Transition i l z :=
    (hCoc.2.2.1 i j l z hij hjl).2.1
  have h1 := (hTZ.2.2.2.2.2.1 i j z hij).trans (hTZ.2.2.2.1 j _)
  have h2 := (hTZ.2.2.2.2.2.1 j l (k5Transition i j z) hjl).trans (hTZ.2.2.2.1 l _)
  have h3 := (hTZ.2.2.2.2.2.1 i l z hil).trans (hTZ.2.2.2.1 l _)
  rw [hcomp] at h2
  have hmul : ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • ft2RayDir i z :=
    hJC.2.2.2.2.2.1 i j z hij
  have hpt : ft2RayPoint i z (ft2HitTime i l z) =
      ft2RayPoint i z (ft2HitTime i j z +
        k5Multiplier i j z * ft2HitTime j l (k5Transition i j z)) := by
    calc ft2RayPoint i z (ft2HitTime i l z)
        = ft2RayBase l (k5Transition i l z) := h3
      _ = ft2RayPoint j (k5Transition i j z) (ft2HitTime j l (k5Transition i j z)) := h2.symm
      _ = ft2RayBase j (k5Transition i j z) +
            ft2HitTime j l (k5Transition i j z) • ft2RayDir j (k5Transition i j z) := rfl
      _ = ft2RayPoint i z (ft2HitTime i j z) +
            ft2HitTime j l (k5Transition i j z) • (k5Multiplier i j z • ft2RayDir i z) := by
            rw [← h1, hmul]
      _ = ft2RayPoint i z (ft2HitTime i j z +
            k5Multiplier i j z * ft2HitTime j l (k5Transition i j z)) := by
            simp only [ft2RayPoint, smul_smul, add_assoc, ← add_smul]; congr 2; ring
  have hcoord := congrFun hpt (p1Other i.2, p1Other i.1)
  have hb0 : ft2RayBase i z (p1Other i.2, p1Other i.1) = 0 := by
    rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayBase, ft2Coord, p1Hat, p1Other]
  have hd0 : ft2RayDir i z (p1Other i.2, p1Other i.1) = ft2Sign i := by
    rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other]
  have hs0 : ft2Sign i ≠ 0 := by rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2Sign]
  simp only [ft2RayPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb0, zero_add, hd0] at hcoord
  exact mul_right_cancel₀ hs0 hcoord

private theorem c1bFlat_k5Multiplier_analyticAt (i j : K5Chart) {z : P9Pt}
    (hz : z ∈ k5Overlap i j) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt => k5Multiplier i j v.2) (0, z) := by
  have hp : ∀ m : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => v.2 m) (0, z) := fun m =>
    c1b_comp ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt z) analyticAt_snd rfl
  unfold k5Multiplier
  refine AnalyticAt.fun_mul ?_ ?_
  · by_cases h1 : i.1 = j.1
    · simp only [h1, ↓reduceIte]; exact analyticAt_const
    · simp only [h1, ↓reduceIte]; exact (hp 4).fun_inv (hz.1 h1)
  · by_cases h2 : i.2 = j.2
    · simp only [h2, ↓reduceIte]; exact analyticAt_const
    · simp only [h2, ↓reduceIte]; exact (hp 2).fun_inv (hz.2 h2)

private theorem c1bFlat_hitTime_analyticAt [C1bCtx] (i j : K5Chart) {z : P9Pt}
    (hz : z ∈ k5Overlap i j) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt => ft2HitTime i j v.2) (0, z) := by
  have htr : AnalyticAt ℂ (k5Transition i j) z :=
    hFlatA i j (c1b_k5Overlap_open i j) subset_rfl z hz
  have hbase : AnalyticAt ℂ (fun w : P9Pt => ft2RayBase j w (p1Other i.2, p1Other i.1))
      (k5Transition i j z) := by
    have hp : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) (k5Transition i j z) := fun m =>
      (ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _
    unfold ft2RayBase ft2Coord
    split_ifs
    · exact (hp 0).fun_add ((hp 4).fun_mul (hp 3))
    · exact hp 1
    · exact (hp 3).fun_neg
    · exact analyticAt_const
  have heq : (fun v : ℂ × P9Pt => ft2HitTime i j v.2) =
      fun v => ft2Sign i * ft2RayBase j (k5Transition i j v.2) (p1Other i.2, p1Other i.1) := by
    funext v; unfold ft2HitTime ft2RayPoint; simp only [zero_smul, add_zero]
  rw [heq]
  exact analyticAt_const.fun_mul
    (c1b_comp hbase (c1b_comp htr analyticAt_snd rfl) rfl)

private theorem c1bFlat_rayDir_analyticAt (i : K5Chart) (z : P9Pt) (a : Index) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt => ft2RayDir i v.2 a) (0, z) := by
  have hp : ∀ m : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => v.2 m) (0, z) := fun m =>
    c1b_comp ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt z) analyticAt_snd rfl
  have heq : (fun v : ℂ × P9Pt => ft2RayDir i v.2 a) =
      fun v => ft2Sign i * ft2Coord i (v.2 2 * v.2 4) (-v.2 4) (-v.2 2) 1 a := funext fun _ => by
    simp [ft2RayDir]
  rw [heq]
  refine analyticAt_const.fun_mul ?_
  unfold ft2Coord; split_ifs
  · exact (hp 2).fun_mul (hp 4)
  · exact (hp 4).fun_neg
  · exact (hp 2).fun_neg
  · exact analyticAt_const

private theorem c1bFlat_transport_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : E → ℂ} {k : E → Point} {t : E → ℂ} {p : E}
    (hlam : AnalyticAt ℂ lam p) (hk : ∀ a : Index, AnalyticAt ℂ (fun v => k v a) p)
    (ht : AnalyticAt ℂ t p) (a b : Fin 6) :
    AnalyticAt ℂ (fun v => c1bFlatTractorTransport (lam v) (k v) (t v) a b) p := by
  have hA : ∀ l m, AnalyticAt ℂ (fun v => c1bFlatConnMat (lam v) (k v) l m) p := fun l m => by
    have hmp : ∀ u : Fin 6 → ℂ,
        AnalyticAt ℂ (fun v => metricPair FixedTangent.metric (k v) (trMu u)) p := fun u => by
      have e : (fun v => metricPair FixedTangent.metric (k v) (trMu u)) =
          fun v => ∑ c : Index, k v c * FixedTangent.metric.mulVec (trMu u) c := funext fun _ => rfl
      rw [e]; exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hk c).fun_mul analyticAt_const
    unfold c1bFlatConnMat c1bFlatConnVec trVec; simp only [Matrix.of_apply]
    split_ifs
    · exact (hmp (Pi.single m 1)).fun_neg
    · exact ((hlam.div_const).fun_neg).fun_mul (hmp (Pi.single m 1))
    · exact (((hlam.div_const).fun_mul analyticAt_const).fun_add analyticAt_const).fun_mul (hk (trUnIdx l))
  have hA2 : AnalyticAt ℂ (fun v => (c1bFlatConnMat (lam v) (k v) *
      c1bFlatConnMat (lam v) (k v)) a b) p :=
    Finset.analyticAt_fun_sum Finset.univ fun c _ => (hA a c).fun_mul (hA c b)
  have e : (fun v => c1bFlatTractorTransport (lam v) (k v) (t v) a b) =
      fun v => (1 : Matrix (Fin 6) (Fin 6) ℂ) a b - t v * c1bFlatConnMat (lam v) (k v) a b +
        (t v ^ 2 / 2) * (c1bFlatConnMat (lam v) (k v) * c1bFlatConnMat (lam v) (k v)) a b :=
    funext fun _ => by simp [c1bFlatTractorTransport]
  rw [e]
  exact (analyticAt_const.fun_sub (ht.fun_mul (hA a b))).fun_add (((ht.pow 2).div_const).fun_mul hA2)

private theorem c1b_flat_k5Jet1_eq (i : K5Chart) (x : MPt) (q : K5Dir) :
    k5Jet1 (ft2FlatScalar i x) q =
      ![x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1),
        x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1),
        q 0,
        -(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)),
        q 1] := by
  let L : K5Dir →L[ℂ] ℂ :=
    x (p1Other i.2, p1Hat i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) +
    x (p1Hat i.2, p1Other i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) +
    x (p1Other i.2, p1Other i.1) •
      (q 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) +
       q 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2))
  have h1 : HasFDerivAt (ft2FlatScalar i x) L q := by
    have ha : HasFDerivAt (fun _ : K5Dir => x (p1Hat i.2, p1Hat i.1)) (0 : K5Dir →L[ℂ] ℂ) q :=
      hasFDerivAt_const (𝕜 := ℂ) (x (p1Hat i.2, p1Hat i.1)) q
    have hb : HasFDerivAt (fun u : K5Dir => u 0 * x (p1Other i.2, p1Hat i.1))
        (x (p1Other i.2, p1Hat i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) q := by
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt (x := q)).mul_const
        (x (p1Other i.2, p1Hat i.1))
      convert h using 1; ext v; simp
    have hc : HasFDerivAt (fun u : K5Dir => u 1 * x (p1Hat i.2, p1Other i.1))
        (x (p1Hat i.2, p1Other i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) q := by
      have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).hasFDerivAt (x := q)).mul_const
        (x (p1Hat i.2, p1Other i.1))
      convert h using 1; ext v; simp
    have hd : HasFDerivAt (fun u : K5Dir => u 0 * u 1 * x (p1Other i.2, p1Other i.1))
        (x (p1Other i.2, p1Other i.1) •
          (q 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) +
           q 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2))) q := by
      have hp := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).hasFDerivAt (x := q)).fun_mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).hasFDerivAt (x := q))).const_mul
        (x (p1Other i.2, p1Other i.1))
      convert hp using 1
      · funext u; simp only [ContinuousLinearMap.proj_apply]; ring
      · simp only [ContinuousLinearMap.proj_apply]
    have htot := ((ha.add hb).add hc).add hd
    convert htot using 1
    · funext u; simp [ft2FlatScalar]
    · ext v; simp [L]
  have hd0 : fderiv ℂ (ft2FlatScalar i x) q (Pi.single 0 1) =
      x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1) := by
    rw [h1.fderiv]; simp [L]; ring
  have hd1 : fderiv ℂ (ft2FlatScalar i x) q (Pi.single 1 1) =
      x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1) := by
    rw [h1.fderiv]; simp [L]; ring
  funext m; fin_cases m
  · simp [k5Jet1, hd0, ft2FlatScalar]; ring
  · simp [k5Jet1, hd0]
  · rfl
  · simp [k5Jet1, hd1]
  · rfl

private theorem c1b_stage0_raw_sr_opt [C1bCtx]
    (Λ : ℂ) (a_in : OriginalInputRep) (C : GenerationStage 0)
    {δ R rPt rDir ρ₀ : ℝ} (hrPt : 0 < rPt) (hrDir : 1 < rDir) (hρ₀ : 0 < ρ₀)
    (hOv : C.overlap = supplementTubeOverlap δ R)
    (hPt : ∀ i j, ∀ z ∈ C.overlap i j, ∀ q, C.point i j z q = algebraMap ℂ _ (k5Transition i j z q))
    (hDen : ∀ x, C.density x = 1)
    (hGrFlat : ∀ x ∈ ball (0 : MPt) rPt, ∀ i q, residue 0 (C.graph i x q) = ft2FlatScalar i x q)
    (hFit : FT14LightStageChartFit C rPt rDir ρ₀) :
    let R0 := c1bFlatReadout Λ rPt rDir ρ₀
    let C' : GenerationStage 0 :=
      { C with cauchy := fun i z q => jetTrunc 0 (fun ε => finiteSourceState R0.lift ε i z q) }
    IsSourceStageReadout C' R0 ∧
    IsRawFiniteOpticalReadout C' rPt rDir R0.lift R0.rayDomain ∧
    IsStrictSourceContactMultiplierV2 C' R0 := by
  intro R0 C'
  have hJetZero := hJC.1.2.2.2.1
  have hJetOne := hJC.1.2.2.2.2.1
  let hdummyP : GenerationPresentation :=
    ⟨Equiv.refl _, fun _ w => w, fun _ w => w, fun _ _ => False,
      fun _ _ _ _ _ => 0, fun _ _ _ _ => 0⟩
  let hdummyIn : GenerationInput 0 :=
    ⟨Set.univ, {Fin.elim0}, fun _ => Λ, fun _ => a_in, fun _ _ => 1, fun _ _ => 1⟩
  have hR1 := (hBase.1 hdummyP hdummyIn Fin.elim0).1.1.1.2.2.1
  have hState : ∀ ε i z, finiteSourceState R0.lift ε i z = ![1, 0] := fun ε i z => by
    ext s; fin_cases s <;>
      simp [finiteSourceState, opticalCauchyJet, R0, c1bFlatReadout, ft2Lift, Function.comp_def]
  have hRaw : IsRawIncidenceOpticalReadout C' rPt rDir R0.lift R0.rayDomain := by
    refine ⟨?_, ?_, ?_, ?_, fun _ _ _ _ => rfl, fun i j z hz => ?_⟩
    · intro i x hx q _
      change C.graph i x q = jetTrunc 0 (fun _ => ft2FlatScalar i x q)
      rw [hJC.1.2.2.1, ← hGrFlat x hx i q]
      exact c1b_jetAlgebra0_eq_algebraMap _
    · intro x _
      have h0 := hR1.2.1 0 (mem_ball_self zero_lt_one)
      exact ⟨h0.1, h0.2.1, fun u v hu hv => by
        have h1 := h0.2.2 u v hu hv
        have heq : ∀ b : Index, fderiv ℂ (fun y => ft2FlatScalar (false, false) y ![u, v]) x (Pi.single b 1) =
            fderiv ℂ (fun y => ft2FlatScalar (false, false) y ![u, v]) 0 (Pi.single b 1) := fun b => by
          rw [c1b_fderiv_flat, c1b_fderiv_flat]
        change jetTrunc 0 (fun _ =>
          (fun b => fderiv ℂ (fun y => ft2FlatScalar (false, false) y ![u, v]) 0 (Pi.single b 1)) ⬝ᵥ
            FixedTangent.metric⁻¹ *ᵥ (fun b => fderiv ℂ (fun y => ft2FlatScalar (false, false) y ![u, v]) 0 (Pi.single b 1))) = 0 at h1
        change jetTrunc 0 (fun _ =>
          (fun b => fderiv ℂ (fun y => ft2FlatScalar (false, false) y ![u, v]) x (Pi.single b 1)) ⬝ᵥ
            FixedTangent.metric⁻¹ *ᵥ (fun b => fderiv ℂ (fun y => ft2FlatScalar (false, false) y ![u, v]) x (Pi.single b 1))) = 0
        simpa only [heq] using h1⟩
    · intro i j x _ q _ hj m
      have hj' : k5Jet1 (ft2FlatScalar i x) q ∈ k5Overlap i j := by rw [hOv] at hj; exact hj.2.1
      have hflatLaw : k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) m =
          k5Jet1 (ft2FlatScalar j x) (k5DirProj (k5Transition i j) (ft2FlatScalar i x) q) m := by
        let z₀ : P9Pt := k5Jet1 (ft2FlatScalar i x) q
        let t₀ : ℂ := ft2Sign i * x (p1Other i.2, p1Other i.1)
        have hcon := hTZ.2.2.2.2.2.1 i j z₀ hj'
        have hbase_eq : ft2RayPoint i z₀ t₀ = x := by
          dsimp only [z₀, t₀]; rw [c1b_flat_k5Jet1_eq]
          funext ⟨a, b⟩
          rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases a <;> fin_cases b <;>
            simp [ft2RayPoint, ft2RayBase, ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other] <;> ring
        have hptj : ft2RayPoint j (k5Transition i j z₀)
            ((k5Multiplier i j z₀)⁻¹ * (t₀ - ft2HitTime i j z₀)) = x := by
          have hm0 : k5Multiplier i j z₀ ≠ 0 := by
            unfold k5Multiplier
            refine mul_ne_zero ?_ ?_
            · by_cases h1 : i.1 = j.1 <;> [simp [h1]; (simp [h1]; exact hj'.1 h1)]
            · by_cases h2 : i.2 = j.2 <;> [simp [h2]; (simp [h2]; exact hj'.2 h2)]
          have hdir := hJC.2.2.2.2.2.1 i j z₀ hj'
          calc ft2RayPoint j (k5Transition i j z₀) ((k5Multiplier i j z₀)⁻¹ * (t₀ - ft2HitTime i j z₀))
              = ft2RayBase j (k5Transition i j z₀) +
                  ((k5Multiplier i j z₀)⁻¹ * (t₀ - ft2HitTime i j z₀)) •
                    (k5Multiplier i j z₀ • ft2RayDir i z₀) := by rw [ft2RayPoint, hdir]
            _ = ft2RayPoint i z₀ (ft2HitTime i j z₀) + (t₀ - ft2HitTime i j z₀) • ft2RayDir i z₀ := by
                  rw [← hTZ.2.2.2.1, ← hcon, smul_smul]
                  have hsc : (k5Multiplier i j z₀)⁻¹ * (t₀ - ft2HitTime i j z₀) * k5Multiplier i j z₀ =
                      t₀ - ft2HitTime i j z₀ := by
                    rw [mul_comm (k5Multiplier i j z₀)⁻¹, mul_assoc, inv_mul_cancel₀ hm0, mul_one]
                  rw [hsc]
            _ = ft2RayPoint i z₀ t₀ := by
                  simp only [ft2RayPoint, add_assoc, ← add_smul, add_sub_cancel]
            _ = x := hbase_eq
        have hincj := hTZ.2.2.2.2.1 j (k5Transition i j z₀) ((k5Multiplier i j z₀)⁻¹ * (t₀ - ft2HitTime i j z₀))
        rw [hptj] at hincj
        have hdp : k5DirProj (k5Transition i j) (ft2FlatScalar i x) q =
            ![k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) 2,
              k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) 4] := rfl
        rw [hdp, hincj]
      simp only [R0, c1bFlatReadout, c1bFlatRaw, ft2Lift, hflatLaw]
    · intro x _
      exact ⟨by change C.density x = jetTrunc 0 (fun _ => (1 : ℂ)); rw [hDen x, hJetOne 0],
        fun a b => by simp [R0, c1bFlatReadout, ft2Lift]⟩
    · have hz_ov : z ∈ supplementTubeOverlap δ R i j := by rwa [hOv] at hz
      have htr := hR1.2.2.2.2.2 i j z hz_ov.2.1
      refine ⟨mem_ball_zero_iff.2 (hFit.2.2 i j z hz), (convex_ball (0 : ℂ) ρ₀).isPreconnected,
        fun t _ m => htr.2.2.1 t trivial m,
        fun t _ v => htr.2.2.2.1 t trivial v,
        htr.2.2.2.2.1,
        htr.2.2.2.2.2.mono fun ε hF =>
          ⟨isOpen_ball, mem_ball_self hρ₀, hF.2.2.1, fun t _ => hF.2.2.2 t trivial⟩⟩
  have hSR : IsSourceStageReadout C' R0 := by
    refine ⟨hrPt, hrDir, hRaw, fun _ _ => ⟨analyticAt_const, fun _ _ => analyticAt_const⟩,
      fun i j z hz q => ?_⟩
    have hz_ov : z ∈ supplementTubeOverlap δ R i j := by rwa [hOv] at hz
    refine ⟨c1b_comp (c1b_comp ((ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ).analyticAt _)
        (hFlatA i j (c1b_k5Overlap_open i j) subset_rfl z hz_ov.2.1) rfl) analyticAt_snd rfl, ?_⟩
    change C.point i j z q = jetTrunc 0 (fun _ => k5Transition i j z q)
    rw [hPt i j z hz q, hJC.1.2.2.1]
  have hOpt : IsRawFiniteOpticalReadout C' rPt rDir R0.lift R0.rayDomain := by
    refine ⟨hRaw, by change jetTrunc 0 (fun _ => (1 : ℂ)) = 1; exact hJetOne 0, fun i j z _ q => ?_⟩
    have hdef : ∀ ε, finiteSourceOpticalDefect R0.lift ε i j z q = 0 := fun ε => by
      simp only [finiteSourceOpticalDefect, finiteSourceOpticalMatrix, hState]
      dsimp only [R0, c1bFlatReadout, c1bFlatRaw, ft2Lift]
      rw [← Matrix.mulVec_mulVec]
      fin_cases q <;> simp [ft2Fund, dotProduct]
    simp only [hdef, hJetZero]
  have hMult2 : IsStrictSourceContactMultiplierV2 C' R0 := by
    refine ⟨⟨fun i j z hz => ⟨c1bFlat_k5Multiplier_analyticAt i j (by rw [hOv] at hz; exact hz.2.1), rfl⟩,
      fun i j z hz v => by
        have hz' : z ∈ k5Overlap i j := by rw [hOv] at hz; exact hz.2.1
        simp only [R0, c1bFlatReadout, c1bFlatRaw]; simp_rw [(hCt.1 i j z hz').2 v],
      fun i z _ => by simp only [R0, c1bFlatReadout, c1bFlatRaw, (hCoc.1 i z).2.2, hJetOne],
      fun i j l z hij _ hjl => by
        have hij' : z ∈ k5Overlap i j := by rw [hOv] at hij; exact hij.2.1
        have hjl' : k5Transition i j z ∈ k5Overlap j l := by rw [hOv] at hjl; exact hjl.2.1
        simp only [R0, c1bFlatReadout, c1bFlatRaw, (hCoc.2.2.1 i j l z hij' hjl').2.2]⟩,
      fun i j z hz => by rw [hOv] at hz; exact hz.2.1,
      fun _ _ _ _ => rfl⟩
  exact ⟨hSR, hOpt, hMult2⟩

private theorem c1b_stage0_sel1_ray [C1bCtx]
    (Λ : ℂ) {rPt rDir ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (i : K5Chart) (z : P9Pt) :
    let R0 := c1bFlatReadout Λ rPt rDir ρ₀
    IsOpen (R0.rayDomain i z) ∧ IsPreconnected (R0.rayDomain i z) ∧ (0 : ℂ) ∈ R0.rayDomain i z ∧
    jetTrunc 0 (fun ε => sourceReadoutAffineOffset R0 ε i z 0) = 0 ∧
    let sectionPair := fun ε (u : Fin 6 → ℂ) => match R0.lift.raw ε with
      | (_, _, _, _, _, _, _, H, I, _, _) => bundleForm (H i z) (I i z) u
    jetTrunc 0 (fun ε => match R0.lift.raw ε with | (_, _, _, _, _, _, _, _, _, Y, _) => sectionPair ε (Y i z)) = 1 ∧
    jetTrunc 0 (fun ε => match R0.lift.raw ε with | (_, _, _, _, _, _, _, _, _, _, T) => sectionPair ε (T i z)) = 0 ∧
    jetTrunc 0 (fun ε => match R0.lift.raw ε with | (_, _, _, _, _, _, _, _, I, _, _) => sectionPair ε (I i z)) =
      jetTrunc 0 (fun ε => -(ε * Λ) / 3) ∧
    jetTrunc 0 (fun ε => finiteSourceState R0.lift ε i z 0) =
      jetTrunc 0 (fun ε => sectionPair ε (sourceRayDensity R0.lift ε i z 0 • sourceReadoutPosition R0 ε i z 0)) ∧
    jetTrunc 0 (fun ε => finiteSourceState R0.lift ε i z 1) =
      jetTrunc 0 (fun ε => sectionPair ε (deriv (fun t => sourceRayDensity R0.lift ε i z t • sourceReadoutPosition R0 ε i z t) 0)) ∧
    ∀ t ∈ R0.rayDomain i z,
      AnalyticAt ℂ (fun p : ℂ × ℂ => sourceRayDensity R0.lift p.1 i z p.2) (0, t) ∧
      (∀ q r : Fin 2, AnalyticAt ℂ (fun p : ℂ × ℂ => R0.lift.fundamental p.1 i p.2 z q r) (0, t)) ∧
      sourceRayDensity R0.lift 0 i z t ≠ 0 ∧
      jetTrunc 0 (fun ε => (R0.lift.fundamental ε i t z).det) = 1 ∧
      (∀ q : Fin 2, jetTrunc 0 (fun ε => ((R0.lift.fundamental ε i t z).mulVec (finiteSourceState R0.lift ε i z)) q) =
        jetTrunc 0 (fun ε => opticalCauchyJet (sourceRayDensity R0.lift ε i z) t q)) ∧
      jetTrunc 0 (fun ε => deriv (sourceReadoutAffineOffset R0 ε i z) t) =
        jetTrunc 0 (fun ε => (sourceRayDensity R0.lift ε i z t)⁻¹ ^ 2) ∧
      jetTrunc 0 (fun ε => sectionPair ε (sourceRayDensity R0.lift ε i z t • sourceReadoutPosition R0 ε i z t)) =
        jetTrunc 0 (fun ε => sourceRayDensity R0.lift ε i z t) ∧
      jetTrunc 0 (fun ε => sectionPair ε (deriv (fun s => sourceRayDensity R0.lift ε i z s • sourceReadoutPosition R0 ε i z s) t)) =
        jetTrunc 0 (fun ε => deriv (sourceRayDensity R0.lift ε i z) t) ∧
      jetTrunc 0 (fun ε => sectionPair ε (deriv (sourceReadoutPosition R0 ε i z) t)) = 0 := by
  intro R0
  have hJetZero := hJC.1.2.2.2.1
  have hJetOne := hJC.1.2.2.2.2.1
  have hOff : ∀ ε t, sourceReadoutAffineOffset R0 ε i z t = t := fun ε t => by
    simp [sourceReadoutAffineOffset, generationAffineDisplacement, sourceRayDensity,
      R0, c1bFlatReadout, ft2Lift, ft2Fund]
  have hPos : ∀ ε t, sourceReadoutPosition R0 ε i z t = trX + t • trTheta (ft2RayDir i z) :=
    fun ε t => by unfold sourceReadoutPosition; rw [hOff]; rfl
  have hState : ∀ ε, finiteSourceState R0.lift ε i z = ![1, 0] := fun ε => by
    ext s; fin_cases s <;>
      simp [finiteSourceState, opticalCauchyJet, R0, c1bFlatReadout, ft2Lift, Function.comp_def]
  have hI_pair : ∀ ε u, bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) u =
      trFormAt FixedTangent.metric (trI (ε * Λ)) u := fun ε u => hTrL.2.1 FixedTangent.metric (trI (ε * Λ)) u
  have hIY : ∀ ε, bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) trX = 1 := fun ε => by
    rw [hI_pair]; have h1 := hTrC.1 1 (-(ε * Λ) / 6) 0; have h2 := hTrC.1 0 1 0
    unfold trFormAt trI trX; rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]; simp [metricPair]
  have hIT : ∀ ε, bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) (trTheta (ft2RayDir i z)) = 0 := fun ε => by
    rw [hI_pair]; have h1 := hTrC.1 1 (-(ε * Λ) / 6) 0; have h2 := hTrC.1 0 0 (ft2RayDir i z)
    unfold trFormAt trI trTheta; rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]; simp [metricPair]
  have hII : ∀ ε, bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) (trI (ε * Λ)) = -(ε * Λ) / 3 := fun ε => by
    rw [hI_pair]; have h1 := hTrC.1 1 (-(ε * Λ) / 6) 0
    unfold trFormAt trI; rw [h1.1, h1.2.1, h1.2.2]
    simp only [metricPair, Matrix.mulVec_zero, dotProduct_zero, add_zero]; ring
  have hIp : ∀ (ε t : ℂ), bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) (trX + t • trTheta (ft2RayDir i z)) = 1 := fun ε t => by
    have hadd := (hTrL.1 FixedTangent.metric trX (t • trTheta (ft2RayDir i z)) (trI (ε * Λ)) (0 : ℂ)).2.2.1
    have hsm := (hTrL.1 FixedTangent.metric (trTheta (ft2RayDir i z)) 0 (trI (ε * Λ)) t).2.2.2
    rw [hI_pair, hadd, hsm, ← hI_pair, ← hI_pair, hIY, hIT, mul_zero, add_zero]
  have hdpos : ∀ t, deriv (fun s : ℂ => trX + s • trTheta (ft2RayDir i z)) t = trTheta (ft2RayDir i z) := fun t => by
    have h := ((hasDerivAt_id' t).smul_const (trTheta (ft2RayDir i z))).const_add trX
    rw [one_smul] at h; exact h.deriv
  have hσ_eq : ∀ ε, sourceRayDensity R0.lift ε i z = fun _ => 1 := fun _ => funext fun _ => rfl
  have hpos_eq : ∀ ε, sourceReadoutPosition R0 ε i z = fun s => trX + s • trTheta (ft2RayDir i z) :=
    fun ε => funext (hPos ε)
  have hsm_pos : ∀ ε, (fun s => sourceRayDensity R0.lift ε i z s • sourceReadoutPosition R0 ε i z s) =
      fun s => trX + s • trTheta (ft2RayDir i z) := fun ε => funext fun s => by rw [hσ_eq, hPos, one_smul]
  refine ⟨isOpen_ball, (convex_ball (0 : ℂ) ρ₀).isPreconnected, mem_ball_self hρ₀,
    by simp [hOff, hJetZero], ?_⟩
  intro sectionPair
  refine ⟨by simp [sectionPair, R0, c1bFlatReadout, c1bFlatRaw, hIY, hJetOne],
    by simp [sectionPair, R0, c1bFlatReadout, c1bFlatRaw, hIT, hJetZero],
    by simp [sectionPair, R0, c1bFlatReadout, c1bFlatRaw, hII], ?_, ?_, fun t _ => ?_⟩
  · simp_rw [hState, hσ_eq, hPos, one_smul, zero_smul, add_zero]
    change jetTrunc 0 (fun _ => (1 : ℂ)) = jetTrunc 0 (fun ε => bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) trX)
    simp_rw [hIY]
  · simp_rw [hState, hsm_pos, hdpos]
    change jetTrunc 0 (fun _ => (0 : ℂ)) = jetTrunc 0 (fun ε => bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) (trTheta (ft2RayDir i z)))
    simp_rw [hIT]
  · refine ⟨analyticAt_const, fun q r => ?_, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases q <;> fin_cases r <;> [exact analyticAt_const; exact analyticAt_snd;
        exact analyticAt_const; exact analyticAt_const]
    · have hdet : (ft2Fund t).det = 1 := by simp [ft2Fund, Matrix.det_fin_two_of]
      simp [R0, c1bFlatReadout, ft2Lift, hdet, hJetOne]
    · intro q
      have hcau : ∀ ε, opticalCauchyJet (sourceRayDensity R0.lift ε i z) t = ![1, 0] := fun ε => by
        ext s; fin_cases s
        · simp [opticalCauchyJet, hσ_eq]
        · simp only [opticalCauchyJet, hσ_eq]; exact deriv_const t (1 : ℂ)
      simp_rw [hState, hcau]
      change jetTrunc 0 (fun _ => (ft2Fund t *ᵥ ![1, 0]) q) = jetTrunc 0 (fun _ => ![1, 0] q)
      fin_cases q <;> simp [ft2Fund, Matrix.mulVec, dotProduct]
    · have hd : ∀ ε, deriv (sourceReadoutAffineOffset R0 ε i z) t = 1 := fun ε => by
        have e : sourceReadoutAffineOffset R0 ε i z = fun s => s := funext (hOff ε)
        rw [e, deriv_id'']
      simp_rw [hd, hσ_eq]; simp
    · simp_rw [hσ_eq, hPos, one_smul]
      change jetTrunc 0 (fun ε => bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) (trX + t • trTheta (ft2RayDir i z))) = jetTrunc 0 (fun _ => (1 : ℂ))
      simp_rw [hIp]
    · simp_rw [hsm_pos, hσ_eq, hdpos, deriv_const]
      change jetTrunc 0 (fun ε => bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) (trTheta (ft2RayDir i z))) = jetTrunc 0 (fun _ => (0 : ℂ))
      simp_rw [hIT]
    · simp_rw [hpos_eq, hdpos]
      change jetTrunc 0 (fun ε => bundleForm (trFormMatAt FixedTangent.metric) (trI (ε * Λ)) (trTheta (ft2RayDir i z))) = 0
      simp_rw [hIT]; exact hJetZero 0

private theorem c1b_stage0_sel2 [C1bCtx]
    (Λ : ℂ) (C : GenerationStage 0) {δ R rPt rDir ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hCh : C.chart = fun _ => k5Tube δ R) (hOv : C.overlap = supplementTubeOverlap δ R)
    (hFit : FT14LightStageChartFit C rPt rDir ρ₀) :
    let R0 := c1bFlatReadout Λ rPt rDir ρ₀
    let C' : GenerationStage 0 :=
      { C with cauchy := fun i z q => jetTrunc 0 (fun ε => finiteSourceState R0.lift ε i z q) }
    IsStrictSourceSelectedTractorV2 Λ C' R0 := by
  intro R0 C'
  have hJetZero := hJC.1.2.2.2.1
  have hNull : ∀ i z, metricPair FixedTangent.metric (ft2RayDir i z) (ft2RayDir i z) = 0 := hJC.2.2.2.2.1
  have hSel1 : IsStrictSourceSelectedTractor Λ C' R0 := by
    refine ⟨fun i z _ => c1b_stage0_sel1_ray Λ hρ₀ i z, fun i z _ => ?_⟩
    have hHsym := hTrC.2.2.2.1 FixedTangent.metric (by ext a b; exact FixedTangent.metric_symmetric b a)
    have hmdet : FixedTangent.metric.det ≠ 0 := by
      have h := congrArg Matrix.det FixedTangent.metric_mul_self
      rw [Matrix.det_mul, Matrix.det_one] at h; intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
    have hHdet := hTrC.2.2.2.2.1 FixedTangent.metric hmdet
    have hYY : bundleForm (trFormMatAt FixedTangent.metric) trX trX = 0 := by
      rw [hTrL.2.1]; have h1 := hTrC.1 0 1 0
      unfold trFormAt trX; rw [h1.1, h1.2.1, h1.2.2]; simp [metricPair]
    have hYT : bundleForm (trFormMatAt FixedTangent.metric) trX (trTheta (ft2RayDir i z)) = 0 := by
      rw [hTrL.2.1]; have h1 := hTrC.1 0 1 0; have h2 := hTrC.1 0 0 (ft2RayDir i z)
      unfold trFormAt trX trTheta; rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]; simp [metricPair]
    have hTT : bundleForm (trFormMatAt FixedTangent.metric) (trTheta (ft2RayDir i z)) (trTheta (ft2RayDir i z)) = 0 := by
      rw [hTrL.2.1]; have h2 := hTrC.1 0 0 (ft2RayDir i z)
      unfold trFormAt trTheta; rw [h2.1, h2.2.1, h2.2.2, hNull i z]; ring
    have hTne : trTheta (ft2RayDir i z) ≠ 0 := by
      intro h0
      have hmu : trMu (trTheta (ft2RayDir i z)) = ft2RayDir i z := (hTrC.1 0 0 (ft2RayDir i z)).2.2
      rw [h0] at hmu
      have hv : ft2RayDir i z (p1Other i.2, p1Other i.1) = 0 := by
        have := congrFun hmu.symm (p1Other i.2, p1Other i.1); simpa [trMu] using this
      rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other] at hv
    refine ⟨fun a b => by
        change jetTrunc 0 (fun _ => trFormMatAt FixedTangent.metric a b) = jetTrunc 0 (fun _ => trFormMatAt FixedTangent.metric b a)
        exact congrArg (fun c => jetTrunc 0 (fun _ => c)) (by simpa only [Matrix.transpose_apply] using congrFun (congrFun hHsym b) a),
      hHdet, by simp [R0, c1bFlatReadout, c1bFlatRaw, hYY, hJetZero],
      by simp [R0, c1bFlatReadout, c1bFlatRaw, hYT, hJetZero], hTne,
      by simp [R0, c1bFlatReadout, c1bFlatRaw, hTT, hJetZero],
      fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => by simp only [R0, c1bFlatReadout, c1bFlatRaw, ft2Lift, one_pow, one_smul, c1bFlat_ray_deriv]⟩
  refine ⟨hSel1, fun i z hz t ht => ?_⟩
  have hzc : z ∈ C.chart i := by
    rcases hz with hc | ho
    · exact hc
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ho
      rw [hOv] at hj; rw [hCh]; exact hj.1
  exact hJC.2.2.2.2.2.2.2.1 hFit hzc ht

private theorem c1b_stage0_flat_transport [C1bCtx]
    (Λ : ℂ) (C : GenerationStage 0) {rPt rDir ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hFit : FT14LightStageChartFit C rPt rDir ρ₀) (i : K5Chart) {z : P9Pt} (hz : z ∈ C.chart i) :
    IsSourceRayTractorTransportV2 Λ (c1bFlatReadout Λ rPt rDir ρ₀) i z
      (fun ε t => c1bFlatTractorTransport (ε * Λ) (ft2RayDir i z) t) := by
  have hNull : metricPair FixedTangent.metric (ft2RayDir i z) (ft2RayDir i z) = 0 := hJC.2.2.2.2.1 i z
  refine ⟨isOpen_ball, (convex_ball (0 : ℂ) ρ₀).isPreconnected, mem_ball_self hρ₀,
    fun t ht => hJC.2.2.2.2.2.2.2.1 hFit hz ht,
    fun t _ a b => c1bFlat_transport_analyticAt (E := ℂ × ℂ)
      (lam := fun p : ℂ × ℂ => p.1 * Λ) (k := fun _ : ℂ × ℂ => ft2RayDir i z) (t := fun p : ℂ × ℂ => p.2)
      (analyticAt_fst.fun_mul (analyticAt_const (v := Λ)))
      (fun m => analyticAt_const (v := ft2RayDir i z m)) analyticAt_snd a b,
    Filter.Eventually.of_forall fun ε => by simp [c1bFlatTractorTransport],
    fun t _ => Filter.Eventually.of_forall fun p u => by
      simp only [c1bFlatReadout, ft2Lift, c1bFlat_ray_deriv, c1bFlat_trConn_eq]
      exact c1bFlat_transport_hasDerivAt (p.1 * Λ) (ft2RayDir i z) p.2 hNull u⟩

private theorem c1b_stage0_aff2 [C1bCtx]
    (Λ : ℂ) (C : GenerationStage 0) {δ R rPt rDir ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hCh : C.chart = fun _ => k5Tube δ R) (hOv : C.overlap = supplementTubeOverlap δ R)
    (hFit : FT14LightStageChartFit C rPt rDir ρ₀) :
    let R0 := c1bFlatReadout Λ rPt rDir ρ₀
    let C' : GenerationStage 0 :=
      { C with cauchy := fun i z q => jetTrunc 0 (fun ε => finiteSourceState R0.lift ε i z q) }
    IsStrictSourceAffineOverlapV2 Λ C' R0 := by
  intro R0 C'
  have hNull : ∀ i z, metricPair FixedTangent.metric (ft2RayDir i z) (ft2RayDir i z) = 0 := hJC.2.2.2.2.1
  have hOff : ∀ ε i z t, sourceReadoutAffineOffset R0 ε i z t = t := fun ε i z t => by
    simp [sourceReadoutAffineOffset, generationAffineDisplacement, sourceRayDensity,
      R0, c1bFlatReadout, ft2Lift, ft2Fund]
  have hPos : ∀ ε i z t, sourceReadoutPosition R0 ε i z t = trX + t • trTheta (ft2RayDir i z) :=
    fun ε i z t => by unfold sourceReadoutPosition; rw [hOff]; rfl
  have hAff1 : IsStrictSourceAffineOverlap Λ C' R0 := by
    refine ⟨fun i j z hz => ?_, fun i j z hz => ?_, fun i z _ a b => ?_, fun i j l z hij _ hjl a b => ?_⟩
    · have hz' : z ∈ k5Overlap i j := by rw [hOv] at hz; exact hz.2.1
      refine ⟨by simp [R0, c1bFlatReadout, c1bFlatRaw, ft2Lift, sourceReadoutAffineOffset, sourceRayDensity,
          generationAffineDisplacement, ft2Fund], fun q => ⟨?_, ?_⟩⟩
      · simp_rw [hPos]; dsimp only [R0, c1bFlatReadout, c1bFlatRaw, ft2Lift]
        have hact : ∀ ε, (c1bFlatTractorTransport (ε * Λ) (ft2RayDir i z) (ft2HitTime i j z)).mulVec
            (trX + ft2HitTime i j z • trTheta (ft2RayDir i z)) = trX := fun ε => by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul,
            c1bFlat_transport_trX _ _ _ (hNull i z), c1bFlat_transport_trTheta _ _ _ (hNull i z)]; abel
        simp_rw [hact]
      · dsimp only [R0, c1bFlatReadout, c1bFlatRaw, ft2Lift]
        have hmul := hJC.2.2.2.2.2.1 i j z hz'
        have hm0 : k5Multiplier i j z ≠ 0 := by
          unfold k5Multiplier; refine mul_ne_zero ?_ ?_
          · by_cases h1 : i.1 = j.1 <;> [simp [h1]; (simp [h1]; exact hz'.1 h1)]
          · by_cases h2 : i.2 = j.2 <;> [simp [h2]; (simp [h2]; exact hz'.2 h2)]
        have hact : ∀ ε, (c1bFlatTractorTransport (ε * Λ) (ft2RayDir i z) (ft2HitTime i j z)).mulVec
            (trTheta (ft2RayDir i z)) q =
            (k5Multiplier i j z)⁻¹ * trTheta (ft2RayDir j (k5Transition i j z)) q := fun ε => by
          rw [c1bFlat_transport_trTheta _ _ _ (hNull i z), hmul]
          have hth : trTheta (k5Multiplier i j z • ft2RayDir i z) q =
              k5Multiplier i j z * trTheta (ft2RayDir i z) q := by unfold trTheta trVec; split_ifs <;> simp
          rw [hth]; field_simp [hm0]
        simp_rw [hact]
    · have hzc : z ∈ C.chart i := by rw [hOv] at hz; rw [hCh]; exact hz.1
      exact ⟨fun _ _ => by simp only [R0, c1bFlatReadout, c1bFlatRaw,
          c1bFlat_transport_preserves_H _ _ _ (hNull i z)],
        fun _ => by simp only [R0, c1bFlatReadout, c1bFlatRaw, c1bFlat_transport_trI],
        ⟨fun ε t => c1bFlatTractorTransport (ε * Λ) (ft2RayDir i z) t,
          (c1b_stage0_flat_transport Λ C hρ₀ hFit i hzc).2.2.2.2, fun _ _ => rfl⟩⟩
    · simp only [R0, c1bFlatReadout, c1bFlatRaw, c1bFlat_hitTime_self, c1bFlatTractorTransport,
        zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
    · have hij' : z ∈ k5Overlap i j := by rw [hOv] at hij; exact hij.2.1
      have hjl' : k5Transition i j z ∈ k5Overlap j l := by rw [hOv] at hjl; exact hjl.2.1
      dsimp only [R0, c1bFlatReadout, c1bFlatRaw]
      have hmul := hJC.2.2.2.2.2.1 i j z hij'
      have hcoc : ∀ ε, c1bFlatTractorTransport (ε * Λ) (ft2RayDir j (k5Transition i j z))
          (ft2HitTime j l (k5Transition i j z)) *
          c1bFlatTractorTransport (ε * Λ) (ft2RayDir i z) (ft2HitTime i j z) =
          c1bFlatTractorTransport (ε * Λ) (ft2RayDir i z) (ft2HitTime i l z) := fun ε => by
        rw [hmul, c1bFlat_transport_smul, c1bFlat_transport_mul _ _ _ _ (hNull i z),
          add_comm, ← c1bFlat_hitTime_cocycle i j l z hij' hjl']
      simp_rw [hcoc]
  exact ⟨hAff1, fun i z hz => ⟨fun ε t => c1bFlatTractorTransport (ε * Λ) (ft2RayDir i z) t,
    c1b_stage0_flat_transport Λ C hρ₀ hFit i hz, fun _ _ _ _ => rfl⟩⟩

private theorem c1b_stage0_analytic [C1bCtx]
    (Λ : ℂ) (C : GenerationStage 0) {δ R rPt rDir ρ₀ : ℝ}
    (hOv : C.overlap = supplementTubeOverlap δ R) :
    let R0 := c1bFlatReadout Λ rPt rDir ρ₀
    let C' : GenerationStage 0 :=
      { C with cauchy := fun i z q => jetTrunc 0 (fun ε => finiteSourceState R0.lift ε i z q) }
    IsAnalyticSourceReadout C' R0 := by
  intro R0 C'
  have hbaseAn := hBase.2.2.1
  have hGrAn : ∀ i x q, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => ft2FlatScalar i v.2.1 v.2.2) (0, x, q) := by
    intro i x q
    have hx : ∀ u : Index, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => v.2.1 u) (0, x, q) := fun u =>
      c1b_comp ((ContinuousLinearMap.proj u : MPt →L[ℂ] ℂ).analyticAt x)
        (c1b_comp analyticAt_fst analyticAt_snd rfl) rfl
    have hq : ∀ m : Fin 2, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => v.2.2 m) (0, x, q) := fun m =>
      c1b_comp ((ContinuousLinearMap.proj m : K5Dir →L[ℂ] ℂ).analyticAt q)
        (c1b_comp analyticAt_snd analyticAt_snd rfl) rfl
    unfold ft2FlatScalar
    exact (((hx _).fun_add ((hq 0).fun_mul (hx _))).fun_add ((hq 1).fun_mul (hx _))).fun_add
      (((hq 0).fun_mul (hq 1)).fun_mul (hx _))
  refine ⟨fun i x _ q _ => hGrAn i x q, fun i j x _ q _ _ => hGrAn j x _,
    fun _ _ _ _ => analyticAt_const, fun i z _ t _ => ?_, fun i z _ => ?_,
    fun i j z hz => ?_, fun i z _ q => ?_⟩
  · refine ⟨fun b => ?_, analyticAt_const, fun q r => ?_, hGrAn i _ _, fun _ _ => analyticAt_const⟩
    · show AnalyticAt ℂ (fun v : ℂ × ℂ => ft2RayBase i z b + v.2 * ft2RayDir i z b) (0, t)
      exact analyticAt_const.fun_add (analyticAt_snd.fun_mul analyticAt_const)
    · fin_cases q <;> fin_cases r <;> [exact analyticAt_const; exact analyticAt_snd;
        exact analyticAt_const; exact analyticAt_const]
  · refine ⟨fun b => ?_, analyticAt_const⟩
    have hp : ∀ m : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => v.2.1 m) (0, z, 0) := fun m =>
      c1b_comp ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt z)
        (c1b_comp analyticAt_fst analyticAt_snd rfl) rfl
    have ht_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => v.2.2) (0, z, 0) :=
      c1b_comp analyticAt_snd analyticAt_snd rfl
    have hb_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ft2RayBase i v.2.1 b) (0, z, 0) := by
      unfold ft2RayBase ft2Coord; split_ifs
      · exact (hp 0).fun_add ((hp 4).fun_mul (hp 3))
      · exact hp 1
      · exact (hp 3).fun_neg
      · exact analyticAt_const
    have hd_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ft2RayDir i v.2.1 b) (0, z, 0) := by
      have e : (fun v : ℂ × P9Pt × ℂ => ft2RayDir i v.2.1 b) =
          fun v => ft2Sign i * ft2Coord i (v.2.1 2 * v.2.1 4) (-v.2.1 4) (-v.2.1 2) 1 b :=
        funext fun _ => by simp [ft2RayDir]
      rw [e]; refine analyticAt_const.fun_mul ?_; unfold ft2Coord; split_ifs
      · exact (hp 2).fun_mul (hp 4)
      · exact (hp 4).fun_neg
      · exact (hp 2).fun_neg
      · exact analyticAt_const
    show AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ft2RayBase i v.2.1 b + v.2.2 * ft2RayDir i v.2.1 b) (0, z, 0)
    exact hb_an.fun_add (ht_an.fun_mul hd_an)
  · have hz' : z ∈ k5Overlap i j := by rw [hOv] at hz; exact hz.2.1
    exact ⟨(hbaseAn.2.2.2.2.2.1 i j z hz').1, c1bFlat_k5Multiplier_analyticAt i j hz',
      fun q r => c1bFlat_transport_analyticAt (analyticAt_fst.fun_mul analyticAt_const)
        (c1bFlat_rayDir_analyticAt i z) (c1bFlat_hitTime_analyticAt i j hz') q r⟩
  · refine ⟨fun _ => analyticAt_const, ?_, analyticAt_const, ?_⟩
    · simp only [R0, c1bFlatReadout, c1bFlatRaw]; unfold trI trVec; split_ifs
      · exact analyticAt_const
      · exact (analyticAt_fst.fun_mul analyticAt_const).fun_neg.div_const
      · exact analyticAt_const
    · simp only [R0, c1bFlatReadout, c1bFlatRaw]; unfold trTheta trVec; split_ifs
      · exact analyticAt_const
      · exact analyticAt_const
      · exact c1bFlat_rayDir_analyticAt i z (trUnIdx q)

/-- Complete stage-`0` canonical flat readout verification on any tube `(δ, R)` and radii
`(rPt, rDir, ρ₀)` satisfying `FT14LightStageChartFit`. -/
private theorem c1b_stage0_canonical [C1bCtx]
    (Λ : ℂ) (a_in : OriginalInputRep) (C : GenerationStage 0)
    {δ R rPt rDir ρ₀ : ℝ} (hrPt : 0 < rPt) (hrDir : 1 < rDir) (hρ₀ : 0 < ρ₀)
    (hCh : C.chart = fun _ => k5Tube δ R) (hOv : C.overlap = supplementTubeOverlap δ R)
    (hPt : ∀ i j, ∀ z ∈ C.overlap i j, ∀ q, C.point i j z q = algebraMap ℂ _ (k5Transition i j z q))
    (hDen : ∀ x, C.density x = 1)
    (hGrFlat : ∀ x ∈ ball (0 : MPt) rPt, ∀ i q, residue 0 (C.graph i x q) = ft2FlatScalar i x q)
    (hFit : FT14LightStageChartFit C rPt rDir ρ₀) :
    let R0 := c1bFlatReadout Λ rPt rDir ρ₀
    let C' : GenerationStage 0 :=
      { C with cauchy := fun i z q => jetTrunc 0 (fun ε => finiteSourceState R0.lift ε i z q) }
    IsStrictCorrectedSourceStageV2 Λ a_in C' R0 ∧
    IsAnalyticSourceReadout C' R0 ∧
    IsSec5ReadoutMarked 0 R0 ∧
    (∀ i, ∀ w ∈ k5Tube δ R,
      ball (0 : ℂ) ρ₀ ⊆ R0.rayDomain i w ∧
      (∀ t ∈ ball (0 : ℂ) ρ₀,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R0.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
        R0.lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
        R0.lift.rayDir 0 i w t = (w 2, w 4) ∧
        (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R0.lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
        jetTrunc 0 (fun ε => metricPair (R0.lift.auxMetric ε (R0.lift.rayPoint ε i w t))
          (deriv (R0.lift.rayPoint ε i w) t) (deriv (R0.lift.rayPoint ε i w) t)) = 0 ∧
        ∀ m : Index, jetTrunc 0 (fun ε =>
          deriv (fun s => deriv (R0.lift.rayPoint ε i w) s m) t +
            christoffelAction (R0.lift.auxMetric ε) (R0.lift.rayPoint ε i w t)
              (deriv (R0.lift.rayPoint ε i w) t) (deriv (R0.lift.rayPoint ε i w) t) m) = 0) ∧
      ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
        IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (ft14LightStageOptPot R0.lift q.1 i q.2)
          (fun t => R0.lift.fundamental q.1 i t q.2)) ∧
    ∀ i j, ∀ z ∈ C'.overlap i j, R0.lift.hitTime 0 i j z = ft2HitTime i j z := by
  intro R0 C'
  have hJetZero := hJC.1.2.2.2.1
  have hNull : ∀ i z, metricPair FixedTangent.metric (ft2RayDir i z) (ft2RayDir i z) = 0 :=
    hJC.2.2.2.2.1
  let hdummyP : GenerationPresentation :=
    ⟨Equiv.refl _, fun _ w => w, fun _ w => w, fun _ _ => False,
      fun _ _ _ _ _ => 0, fun _ _ _ _ => 0⟩
  let hdummyIn : GenerationInput 0 :=
    ⟨Set.univ, {Fin.elim0}, fun _ => Λ, fun _ => a_in, fun _ _ => 1, fun _ _ => 1⟩
  have hbaseCorr := (hBase.1 hdummyP hdummyIn Fin.elim0).1.1
  obtain ⟨hSR, hOpt, hMult2⟩ := c1b_stage0_raw_sr_opt Λ a_in C hrPt hrDir hρ₀ hOv hPt hDen hGrFlat hFit
  have hSel2 := c1b_stage0_sel2 Λ C hρ₀ hCh hOv hFit
  have hAff2 := c1b_stage0_aff2 Λ C hρ₀ hCh hOv hFit
  have hCorr : IsCorrectedSourceStage Λ a_in C' R0 :=
    ⟨hSR, hOpt, hSel2.1.1, hAff2.1.1, hDen 0,
      fun _ _ b c => hbaseCorr.2.2.2.2.2.1 0 (mem_ball_self zero_lt_one) b c,
      hbaseCorr.2.2.2.2.2.2⟩
  refine ⟨⟨hCorr, hMult2, hSel2, hAff2⟩, c1b_stage0_analytic Λ C hOv, hBase.2.1, fun i w _ => ?_, fun _ _ _ _ => rfl⟩
  refine ⟨Subset.rfl, fun t _ => ?_, Filter.Eventually.of_forall fun q => ?_⟩
  · have hp : ∀ m : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => v.2.1 m) (0, w, t) := fun m =>
      c1b_comp ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt w)
        (c1b_comp analyticAt_fst analyticAt_snd rfl) rfl
    have ht_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => v.2.2) (0, w, t) :=
      c1b_comp analyticAt_snd analyticAt_snd rfl
    refine ⟨fun b => ?_, rfl, rfl, fun a' b' => ?_, ?_, fun m => ?_⟩
    · have hb_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ft2RayBase i v.2.1 b) (0, w, t) := by
        unfold ft2RayBase ft2Coord; split_ifs
        · exact (hp 0).fun_add ((hp 4).fun_mul (hp 3))
        · exact hp 1
        · exact (hp 3).fun_neg
        · exact analyticAt_const
      have hd_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ft2RayDir i v.2.1 b) (0, w, t) := by
        have e : (fun v : ℂ × P9Pt × ℂ => ft2RayDir i v.2.1 b) =
            fun v => ft2Sign i * ft2Coord i (v.2.1 2 * v.2.1 4) (-v.2.1 4) (-v.2.1 2) 1 b :=
          funext fun _ => by simp [ft2RayDir]
        rw [e]; refine analyticAt_const.fun_mul ?_; unfold ft2Coord; split_ifs
        · exact (hp 2).fun_mul (hp 4)
        · exact (hp 4).fun_neg
        · exact (hp 2).fun_neg
        · exact analyticAt_const
      show AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ft2RayBase i v.2.1 b + v.2.2 * ft2RayDir i v.2.1 b) (0, w, t)
      exact hb_an.fun_add (ht_an.fun_mul hd_an)
    · fin_cases a' <;> fin_cases b' <;> [exact analyticAt_const; exact ht_an;
        exact analyticAt_const; exact analyticAt_const]
    · simp only [R0, c1bFlatReadout, ft2Lift, c1bFlat_ray_deriv, hNull i w, hJetZero]
    · have hdd : deriv (fun s => deriv (ft2RayPoint i w) s m) t = 0 := by
        simp_rw [c1bFlat_ray_deriv]; exact deriv_const t _
      simp only [R0, c1bFlatReadout, ft2Lift, hdd, c1bFlat_christoffel_zero, Pi.zero_apply, add_zero, hJetZero]
  · refine ⟨isOpen_ball, mem_ball_self hρ₀,
        by ext a b; fin_cases a <;> fin_cases b <;> simp [R0, c1bFlatReadout, ft2Lift, ft2Fund],
      fun t _ j => ?_⟩
    have hκ0 : ft14LightStageOptPot R0.lift q.1 i q.2 t = 0 := by
      unfold ft14LightStageOptPot
      have hric : ∀ a b, generationRicci (R0.lift.auxMetric q.1) (R0.lift.rayPoint q.1 i q.2 t) a b = 0 :=
        fun a b => by change generationRicci (fun _ => FixedTangent.metric) _ a b = 0; exact hJC.2.2.2.2.2.2.2.2.2.2.1 _ a b
      simp [hric]
    rw [hκ0, zero_mul, neg_zero]
    fin_cases j
    · exact ⟨by simpa [R0, c1bFlatReadout, ft2Lift, ft2Fund] using hasDerivAt_const t (1 : ℂ),
        by simpa [R0, c1bFlatReadout, ft2Lift, ft2Fund] using hasDerivAt_const t (0 : ℂ)⟩
    · exact ⟨by simpa [R0, c1bFlatReadout, ft2Lift, ft2Fund] using hasDerivAt_id' t,
        by simpa [R0, c1bFlatReadout, ft2Lift, ft2Fund] using hasDerivAt_const t (1 : ℂ)⟩

/-! ### Part 3: Stage `N + 1` five-coordinate law, eikonal, metric congruence, and curvature transfer -/



private theorem c1b_flat_k5Jet1_mem_overlap {δ₀ R₀ rPt rDir : ℝ}
    (_hδ₀ : 0 < δ₀) (_hR₀ : 1 < R₀) (hrDir : 1 < rDir) (hrDirR : rDir < R₀)
    (h3rPt : (1 + rDir) * rPt ≤ δ₀)
    {x : MPt} (hx : x ∈ ball (0 : MPt) rPt) {σ τ : P1P1Chart} {p : ℂ × ℂ}
    (hp : p ∈ p1p1Overlap rDir σ τ) :
    k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ supplementTubeOverlap δ₀ R₀ σ.swap τ.swap := by
  have hx' : ‖x‖ < rPt := mem_ball_zero_iff.1 hx
  have hrPt0 : 0 < rPt := lt_of_le_of_lt (norm_nonneg _) hx'
  have hmem_tube : ∀ (i : K5Chart) (q : K5Dir), ‖q 0‖ < rDir → ‖q 1‖ < rDir →
      k5Jet1 (ft2FlatScalar i x) q ∈ k5Tube δ₀ R₀ := fun i q hq0 hq1 => by
    rw [c1b_flat_k5Jet1_eq]
    have hcomp : ∀ u : Index, ‖x u‖ < rPt := fun u => (norm_le_pi_norm x u).trans_lt hx'
    have hsum : ∀ (u v : Index) (c : ℂ), ‖c‖ < rDir → ‖x u + c * x v‖ < δ₀ := fun u v c hc => by
      calc ‖x u + c * x v‖ ≤ ‖x u‖ + ‖c‖ * ‖x v‖ := by
            simpa [norm_mul] using norm_add_le (x u) (c * x v)
        _ < rPt + rDir * rPt := by nlinarith [hcomp u, hcomp v, hc, norm_nonneg c, norm_nonneg (x v)]
        _ = (1 + rDir) * rPt := by ring
        _ ≤ δ₀ := h3rPt
    refine ⟨hsum _ _ (q 1) hq1, hsum _ _ (q 1) hq1, ?_, hq0.trans hrDirR, hq1.trans hrDirR⟩
    change ‖-(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1))‖ < δ₀
    rw [norm_neg]; exact hsum _ _ (q 0) hq0
  have hov : k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ k5Overlap σ.swap τ.swap := by
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · have hlt := hp.2.2 h1
      intro h0; rw [show k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] 4 = p.2 from rfl] at h0
      rw [h0, norm_zero] at hlt
      exact not_lt_of_ge (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ rDir)) hlt
    · have hlt := hp.1.2 h2
      intro h0; rw [show k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] 2 = p.1 from rfl] at h0
      rw [h0, norm_zero] at hlt
      exact not_lt_of_ge (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ rDir)) hlt
  have htr_eq : k5Transition σ.swap τ.swap (k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2]) =
      k5Jet1 (ft2FlatScalar τ.swap x) ![(p1p1Coord σ τ p).1, (p1p1Coord σ τ p).2] := by
    have hp1_ne : σ.1 ≠ τ.1 → p.1 ≠ 0 := fun h => hov.2 h
    have hp2_ne : σ.2 ≠ τ.2 → p.2 ≠ 0 := fun h => hov.1 h
    rw [c1b_flat_k5Jet1_eq, c1b_flat_k5Jet1_eq]
    rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩ <;>
      (try have h1 : p.1 ≠ 0 := hp1_ne (by decide)) <;>
      (try have h2 : p.2 ≠ 0 := hp2_ne (by decide)) <;>
      funext m <;> fin_cases m <;>
      simp [k5Transition, k5FlipPi, k5FlipKappa, p1p1Coord, p1FactorCoord, p1Hat, p1Other] <;>
      (try field_simp) <;>
      (try ring)
  have hq'0 : ‖(p1p1Coord σ τ p).1‖ < rDir := by
    unfold p1p1Coord p1FactorCoord; dsimp only
    by_cases h1 : σ.1 = τ.1
    · simp only [h1, ↓reduceIte]; exact hp.1.1
    · simp only [h1, ↓reduceIte, norm_inv]
      have hpos : 0 < ‖p.1‖ := norm_pos_iff.2 (hov.2 h1)
      have hlt := hp.1.2 h1
      refine lt_of_mul_lt_mul_left ?_ hpos.le
      rw [mul_inv_cancel₀ hpos.ne']
      have h2 := mul_lt_mul_of_pos_right hlt (by linarith : 0 < rDir)
      rwa [inv_mul_cancel₀ (by linarith : rDir ≠ 0)] at h2
  have hq'1 : ‖(p1p1Coord σ τ p).2‖ < rDir := by
    unfold p1p1Coord p1FactorCoord; dsimp only
    by_cases h2 : σ.2 = τ.2
    · simp only [h2, ↓reduceIte]; exact hp.2.1
    · simp only [h2, ↓reduceIte, norm_inv]
      have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 (hov.1 h2)
      have hlt := hp.2.2 h2
      refine lt_of_mul_lt_mul_left ?_ hpos.le
      rw [mul_inv_cancel₀ hpos.ne']
      have h3 := mul_lt_mul_of_pos_right hlt (by linarith : 0 < rDir)
      rwa [inv_mul_cancel₀ (by linarith : rDir ≠ 0)] at h3
  refine ⟨hmem_tube σ.swap ![p.1, p.2] hp.1.1 hp.2.1, hov, ?_⟩
  rw [htr_eq]
  exact hmem_tube τ.swap ![(p1p1Coord σ τ p).1, (p1p1Coord σ τ p).2] hq'0 hq'1

private theorem c1b_partial_snd_an {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] {f : E × F → G} {p₀ : E × F} (hf : AnalyticAt ℂ f p₀) (v : F) :
    AnalyticAt ℂ (fun p : E × F => fderiv ℂ (fun y => f (p.1, y)) p.2 v) p₀ := by
  have h1 : AnalyticAt ℂ (fun p : E × F => fderiv ℂ f p ((0 : E), v)) p₀ :=
    ((ContinuousLinearMap.apply ℂ G ((0 : E), v)).analyticAt _).comp hf.fderiv
  refine h1.congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  have hd : HasFDerivAt (fun y => f (p.1, y))
      ((fderiv ℂ f p).comp (ContinuousLinearMap.inr ℂ E F)) p.2 :=
    hp.differentiableAt.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  rw [hd.fderiv]; rfl

private theorem c1b_hasDerivAt_shift (x : MPt) (c : Index) :
    HasDerivAt (fun t : ℂ => (shift x c t : MPt)) (Pi.single c (1 : ℂ)) 0 := by
  have hsh : (fun t : ℂ => (shift x c t : MPt)) = fun t : ℂ => x + t • Pi.single c (1 : ℂ) := by
    funext t j; simp [shift, Pi.single_apply, eq_comm]
  rw [hsh]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single c (1 : ℂ) : MPt)) ((1 : ℂ) • (Pi.single c (1 : ℂ) : MPt)) 0 :=
    (hasDerivAt_id' (0 : ℂ)).smul_const (Pi.single c (1 : ℂ) : MPt)
  simpa only [one_smul] using h1.const_add x

private theorem c1b_hasDerivAt_comp_shift {f : MPt → ℂ} {x : MPt}
    (hf : DifferentiableAt ℂ f x) (c : Index) :
    HasDerivAt (fun t : ℂ => f (shift x c t)) (fderiv ℂ f x (Pi.single c 1)) 0 := by
  have hf' : HasFDerivAt f (fderiv ℂ f x) (shift x c 0) := by
    rw [shift_zero]; exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (0 : ℂ) (c1b_hasDerivAt_shift x c)

private theorem c1b_coordPartial_eq_fderiv {f : MPt → ℂ} {x : MPt}
    (hf : DifferentiableAt ℂ f x) (c : Index) :
    coordPartial c f x = fderiv ℂ f x (Pi.single c 1) :=
  (c1b_hasDerivAt_comp_shift hf c).deriv

private theorem c1b_coordPartial_snd_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × MPt → ℂ} {p₀ : E × MPt} (hf : AnalyticAt ℂ f p₀) (c : Index) :
    AnalyticAt ℂ (fun p : E × MPt => coordPartial c (fun y => f (p.1, y)) p.2) p₀ := by
  refine (c1b_partial_snd_an hf (Pi.single c 1)).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  have hd : DifferentiableAt ℂ (fun y => f (p.1, y)) p.2 :=
    (c1b_comp hp (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  exact (c1b_coordPartial_eq_fderiv hd c).symm

private theorem c1b_joint_ricci_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E → MetricField) (p₀ : E × MPt)
    (hg : ∀ a b : Index, AnalyticAt ℂ (fun p : E × MPt => g p.1 p.2 a b) p₀)
    (hdet : (g p₀.1 p₀.2).det ≠ 0) :
    ∀ a b : Index, AnalyticAt ℂ (fun p : E × MPt => generationRicci (g p.1) p.2 a b) p₀ := by
  have hinv_raw : ∀ a b : Index, AnalyticAt ℂ (fun p : E × MPt => (g p.1 p.2)⁻¹ a b) p₀ :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun p : E × MPt => g p.1 p.2) hg hdet
  have hinv : ∀ a b : Index,
      AnalyticAt ℂ (fun p : E × MPt => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1) p.2 a b) p₀ := fun a b => by
    unfold ActualMetricCovariantSlotCommutator.ordinaryMetricInverse; exact hinv_raw a b
  have hdg : ∀ (c a b : Index),
      AnalyticAt ℂ (fun p : E × MPt => coordPartial c (fun y => g p.1 y a b) p.2) p₀ :=
    fun c a b => c1b_coordPartial_snd_an (hg a b) c
  have hconn : ∀ (b c m : Index), AnalyticAt ℂ (fun p : E × MPt =>
      CoordinateFields.connection (g p.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1)) p.2 b c m) p₀ := by
    intro b c m
    have e : (fun p : E × MPt => CoordinateFields.connection (g p.1)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1)) p.2 b c m) =
        fun p => ∑ n : Index, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1) p.2 m n *
          ((coordPartial b (fun y => g p.1 y c n) p.2 + coordPartial c (fun y => g p.1 y b n) p.2 -
            coordPartial n (fun y => g p.1 y b c) p.2) / 2) := by
      funext p; unfold CoordinateFields.connection Matrix.mulVec dotProduct lowerConnection metricFirst; rfl
    rw [e]
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (hinv m n).fun_mul ((((hdg b c n).fun_add (hdg c b n)).fun_sub (hdg n b c)).fun_div analyticAt_const two_ne_zero)
  have hrc : ∀ (a b c m : Index), AnalyticAt ℂ (fun p : E × MPt =>
      CoordinateFields.raisedCurvature (g p.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1)) p.2 a b c m) p₀ := by
    intro a b c m
    have h1 := c1b_coordPartial_snd_an (hconn b c m) a
    have h2 := c1b_coordPartial_snd_an (hconn a c m) b
    have h3 : AnalyticAt ℂ (fun p : E × MPt => ∑ n : Index,
        (CoordinateFields.connection (g p.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1)) p.2 a n m *
          CoordinateFields.connection (g p.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1)) p.2 b c n -
         CoordinateFields.connection (g p.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1)) p.2 b n m *
          CoordinateFields.connection (g p.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1)) p.2 a c n)) p₀ :=
      Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hconn a n m).fun_mul (hconn b c n)).fun_sub ((hconn b n m).fun_mul (hconn a c n))
    exact (h1.fun_sub h2).fun_add h3
  intro b c
  have e : (fun p : E × MPt => generationRicci (g p.1) p.2 b c) =
      fun p => ∑ a : Index, ∑ d : Index,
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1) p.2 a d *
          ∑ m : Index, g p.1 p.2 d m *
            CoordinateFields.raisedCurvature (g p.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g p.1)) p.2 a b c m := by
    funext p; unfold generationRicci WaveMetricGeometry.ricci CoordinateFields.curvature; rfl
  rw [e]
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun d _ =>
      (hinv a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg d m).fun_mul (hrc a b c m))

private theorem c1b_k5Jet1_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E × K5Dir → ℂ} {p₀ : E × K5Dir} (hG : AnalyticAt ℂ G p₀) (m : Fin 5) :
    AnalyticAt ℂ (fun p : E × K5Dir => k5Jet1 (fun q => G (p.1, q)) p.2 m) p₀ := by
  have hd0 := c1b_partial_snd_an hG (Pi.single 0 1)
  have hd1 := c1b_partial_snd_an hG (Pi.single 1 1)
  have hq0 : AnalyticAt ℂ (fun p : E × K5Dir => p.2 0) p₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt _).comp analyticAt_snd
  have hq1 : AnalyticAt ℂ (fun p : E × K5Dir => p.2 1) p₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt _).comp analyticAt_snd
  fin_cases m
  · exact hG.fun_sub (hq0.fun_mul hd0)
  · exact hd0
  · exact hq0
  · exact hd1.neg
  · exact hq1

private theorem c1b_comp_congr [C1bCtx] {ι : Type} [Fintype ι] (M : ℕ)
    (F : ℂ × (ι → ℂ) → ℂ) (Y Z : ℂ → ι → ℂ) (y₀ : ι → ℂ) (hY0 : Y 0 = y₀)
    (hY : ∀ a, AnalyticAt ℂ (fun ε => Y ε a) 0) (hZ : ∀ a, AnalyticAt ℂ (fun ε => Z ε a) 0)
    (hF : AnalyticAt ℂ F (0, y₀))
    (heq : ∀ a, jetTrunc M (fun ε => Y ε a) = jetTrunc M (fun ε => Z ε a)) :
    jetTrunc M (fun ε => F (ε, Y ε)) = jetTrunc M (fun ε => F (ε, Z ε)) := by
  subst hY0
  exact hCC ι M F F Y Z (AnalyticAt.pi hY) (AnalyticAt.pi hZ) hF hF
    (Filter.Eventually.of_forall fun _ => rfl) (funext heq)

private theorem c1b_comp_congr_fg [C1bCtx] {ι : Type} [Fintype ι] (M : ℕ)
    (F G : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ) (y₀ : ι → ℂ) (hY0 : Y 0 = y₀)
    (hY : ∀ a, AnalyticAt ℂ (fun ε => Y ε a) 0)
    (hF : AnalyticAt ℂ F (0, y₀)) (hG : AnalyticAt ℂ G (0, y₀))
    (heq : ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => F (ε, y)) = jetTrunc M (fun ε => G (ε, y))) :
    jetTrunc M (fun ε => F (ε, Y ε)) = jetTrunc M (fun ε => G (ε, Y ε)) := by
  subst hY0
  exact hCC ι M F G Y Y (AnalyticAt.pi hY) (AnalyticAt.pi hY) hF hG heq rfl

private theorem c1b_residue_jetTrunc [C1bCtx] (M : ℕ) (f : ℂ → ℂ) :
    residue M (jetTrunc M f) = f 0 := by
  rw [← c1b_jetLift_zero M, c1b_jetLift_eq_sum, Finset.sum_range_succ']
  have hsum : ∑ k ∈ Finset.range M, jetCoeff M (jetTrunc M f) (k + 1) * (0 : ℂ) ^ (k + 1) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hsum, zero_add, pow_zero, mul_one, hJCT]; simp [ampTaylorCoeff]

private theorem c1b_fderiv_jetTrunc_congr [C1bCtx] {ι : Type} [Fintype ι] (M : ℕ)
    {F G : ℂ × (ι → ℂ) → ℂ} {y₀ : ι → ℂ}
    (hF : AnalyticAt ℂ F (0, y₀)) (hG : AnalyticAt ℂ G (0, y₀))
    (heq : ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => F (ε, y)) = jetTrunc M (fun ε => G (ε, y)))
    (v : ι → ℂ) :
    jetTrunc M (fun ε => fderiv ℂ (fun y => F (ε, y)) y₀ v) =
      jetTrunc M (fun ε => fderiv ℂ (fun y => G (ε, y)) y₀ v) := by
  let H : ℂ × (ι → ℂ) → ℂ := fun u => F u - G u
  have hH_an : AnalyticAt ℂ H (0, y₀) := hF.fun_sub hG
  have hH_z : ∀ᶠ y in 𝓝 y₀, jetTrunc M (fun ε => H (ε, y)) = 0 := by
    filter_upwards [heq, (continuousAt_const.prodMk continuousAt_id).eventually hF.eventually_analyticAt,
      (continuousAt_const.prodMk continuousAt_id).eventually hG.eventually_analyticAt] with y hy hFy hGy
    have hFy' : AnalyticAt ℂ (fun ε => F (ε, y)) 0 := hFy.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hGy' : AnalyticAt ℂ (fun ε => G (ε, y)) 0 := hGy.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    change jetTrunc M (fun ε => F (ε, y) - G (ε, y)) = 0
    rw [hJC.1.2.2.2.2.2.2.2.2.1 M hFy' hGy', hy, sub_self]
  have hf0 := (hJC.2.1.2.2.2.2.2.2.1 M H y₀ hH_an hH_z v).self_of_nhds
  have hev : (fun ε => fderiv ℂ H (ε, y₀) (0, v)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => fderiv ℂ (fun y => F (ε, y)) y₀ v - fderiv ℂ (fun y => G (ε, y)) y₀ v := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hF.eventually_analyticAt,
      (continuousAt_id.prodMk continuousAt_const).eventually hG.eventually_analyticAt] with ε hFε hGε
    have hdF : HasFDerivAt (fun y => F (ε, y)) ((fderiv ℂ F (ε, y₀)).comp (ContinuousLinearMap.inr ℂ ℂ (ι → ℂ))) y₀ :=
      hFε.differentiableAt.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right ε y₀)
    have hdG : HasFDerivAt (fun y => G (ε, y)) ((fderiv ℂ G (ε, y₀)).comp (ContinuousLinearMap.inr ℂ ℂ (ι → ℂ))) y₀ :=
      hGε.differentiableAt.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right ε y₀)
    have hdH : HasFDerivAt H (fderiv ℂ F (ε, y₀) - fderiv ℂ G (ε, y₀)) (ε, y₀) :=
      hFε.differentiableAt.hasFDerivAt.sub hGε.differentiableAt.hasFDerivAt
    rw [hdH.fderiv, hdF.fderiv, hdG.fderiv]; rfl
  rw [hJC.1.2.1 M hev] at hf0
  have hdF_an : AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => F (ε, y)) y₀ v) 0 :=
    c1b_comp (c1b_partial_snd_an hF v) (analyticAt_id.prod analyticAt_const) rfl
  have hdG_an : AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => G (ε, y)) y₀ v) 0 :=
    c1b_comp (c1b_partial_snd_an hG v) (analyticAt_id.prod analyticAt_const) rfl
  rw [hJC.1.2.2.2.2.2.2.2.2.1 M hdF_an hdG_an] at hf0
  exact sub_eq_zero.1 hf0

private theorem c1b_fiveCoordLaw [C1bCtx] {N : ℕ}
    (C_big C_sm : GenerationStage (N + 1)) (R_old : SourceStageReadout)
    {δ₀ R₀ rPt₀ rDir₀ rPt rDir : ℝ}
    (hδ₀ : 0 < δ₀) (hR₀ : 1 < R₀) (_hrPt : 0 < rPt) (hrPt_le : rPt ≤ rPt₀)
    (hrDir : 1 < rDir) (hrDirR₀ : rDir < R₀) (hrDir_le : rDir ≤ rDir₀)
    (h3rPt : (1 + rDir) * rPt ≤ δ₀)
    (hRold_rad : rPt₀ ≤ R_old.pointRadius ∧ rDir₀ ≤ R_old.directionRadius)
    (hOvBig : ∀ i j, supplementTubeOverlap δ₀ R₀ i j ⊆ C_big.overlap i j)
    (hSameGr : C_sm.graph = C_big.graph) (hSamePt : C_sm.point = C_big.point)
    (hSrcOld : IsSourceStageReadout C_big R_old)
    (hAnOld : IsAnalyticSourceReadout C_big R_old)
    (hGrFlat : ∀ x ∈ ball (0 : MPt) rPt₀, ∀ i q, residue (N + 1) (C_big.graph i x q) = ft2FlatScalar i x q)
    (hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_big.graph i u.1 u.2)
      (ball (0 : MPt) rPt₀ ×ˢ ball (0 : K5Dir) rDir₀))
    (hFinBig : IsFiniteContactStage C_big)
    (hPtFlat : ∀ i j, ∀ z ∈ C_big.overlap i j, (fun q => residue (N + 1) (C_big.point i j z q)) = k5Transition i j z) :
    FT4FiveCoordinateLaw C_sm C_sm.graph (ball (0 : MPt) rPt) rDir := by
  unfold FT4FiveCoordinateLaw
  rw [hSameGr, hSamePt]
  intro x hx σ τ p hp m
  let i := σ.swap; let j := τ.swap; let q : K5Dir := ![p.1, p.2]
  have hx0 : x ∈ ball (0 : MPt) rPt₀ := ball_subset_ball hrPt_le hx
  have hxR : x ∈ ball (0 : MPt) R_old.pointRadius := ball_subset_ball (hrPt_le.trans hRold_rad.1) hx
  have hq_norm : ‖q‖ < rDir := (pi_norm_lt_iff (by linarith)).2 fun s => by fin_cases s <;> [exact hp.1.1; exact hp.2.1]
  have hqR : ‖q‖ < R_old.directionRadius := hq_norm.trans_le (hrDir_le.trans hRold_rad.2)
  have hz0_ov : k5Jet1 (ft2FlatScalar i x) q ∈ C_big.overlap i j :=
    hOvBig i j (c1b_flat_k5Jet1_mem_overlap hδ₀ hR₀ hrDir hrDirR₀ h3rPt hx hp)
  have hG_an_i : AnalyticAt ℂ (fun v : ℂ × K5Dir => R_old.lift.graph v.1 i x v.2) (0, q) :=
    c1b_comp (hAnOld.1 i x hxR q hqR) (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have hGL_an_i : AnalyticAt ℂ (fun v : ℂ × K5Dir => ft4GraphLift C_big.graph v.1 i x v.2) (0, q) :=
    c1b_comp (c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball) (fun u : MPt × K5Dir => C_big.graph i u.1 u.2)
      (hGrHol i) 0 ⟨hx0, mem_ball_zero_iff.2 (hq_norm.trans_le hrDir_le)⟩)
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have hG_eq_GL_i : ∀ᶠ q' in 𝓝 q, jetTrunc (N + 1) (fun ε => ft4GraphLift C_big.graph ε i x q') =
      jetTrunc (N + 1) (fun ε => R_old.lift.graph ε i x q') := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq_norm)] with q' hq'
    exact (hJTL (N + 1) (C_big.graph i x q')).trans
      (hSrcOld.2.2.1.1 i x hxR q' ((mem_ball_zero_iff.1 hq').trans_le (hrDir_le.trans hRold_rad.2)))
  have hG0_i : (fun q' => R_old.lift.graph 0 i x q') =ᶠ[𝓝 q] fun q' => ft2FlatScalar i x q' := by
    filter_upwards [hG_eq_GL_i] with q' hq'
    have h0 := congrArg (residue (N + 1)) hq'
    rw [c1b_residue_jetTrunc, c1b_residue_jetTrunc] at h0
    exact h0.symm.trans ((c1b_jetLift_zero (N + 1) _).trans (hGrFlat x hx0 i q'))
  have hJet0_eq : k5Jet1 (R_old.lift.graph 0 i x) q = k5Jet1 (ft2FlatScalar i x) q := by
    have hfd := hG0_i.fderiv_eq (𝕜 := ℂ); have hv := hG0_i.self_of_nhds
    funext s; fin_cases s <;> simp [k5Jet1, hv, hfd]
  have hJetL0_eq : k5Jet1 (ft4GraphLift C_big.graph 0 i x) q = k5Jet1 (ft2FlatScalar i x) q := by
    have h0 : (fun q' => ft4GraphLift C_big.graph 0 i x q') =ᶠ[𝓝 q] fun q' => ft2FlatScalar i x q' :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq_norm)) fun q' _ =>
        (c1b_jetLift_zero (N + 1) _).trans (hGrFlat x hx0 i q')
    have hfd := h0.fderiv_eq (𝕜 := ℂ); have hv := h0.self_of_nhds
    funext s; fin_cases s <;> simp [k5Jet1, hv, hfd]
  have hJ_congr : ∀ s : Fin 5,
      jetTrunc (N + 1) (fun ε => k5Jet1 (ft4GraphLift C_big.graph ε i x) q s) =
      jetTrunc (N + 1) (fun ε => k5Jet1 (R_old.lift.graph ε i x) q s) := by
    have hfd0 := c1b_fderiv_jetTrunc_congr (N + 1) hGL_an_i hG_an_i hG_eq_GL_i (Pi.single 0 1)
    have hfd1 := c1b_fderiv_jetTrunc_congr (N + 1) hGL_an_i hG_an_i hG_eq_GL_i (Pi.single 1 1)
    intro s; fin_cases s
    · show jetTrunc (N + 1) (fun ε => ft4GraphLift C_big.graph ε i x q - q 0 * fderiv ℂ (fun q' => ft4GraphLift C_big.graph ε i x q') q (Pi.single 0 1)) =
        jetTrunc (N + 1) (fun ε => R_old.lift.graph ε i x q - q 0 * fderiv ℂ (fun q' => R_old.lift.graph ε i x q') q (Pi.single 0 1))
      have ha1 : AnalyticAt ℂ (fun ε => ft4GraphLift C_big.graph ε i x q) 0 := hGL_an_i.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have ha2 : AnalyticAt ℂ (fun ε => R_old.lift.graph ε i x q) 0 := hG_an_i.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hd1 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun q' => ft4GraphLift C_big.graph ε i x q') q (Pi.single 0 1)) 0 :=
        (c1b_partial_snd_an hGL_an_i (Pi.single 0 1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hd2 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun q' => R_old.lift.graph ε i x q') q (Pi.single 0 1)) 0 :=
        (c1b_partial_snd_an hG_an_i (Pi.single 0 1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) ha1 ((analyticAt_const (v := q 0)).fun_mul hd1),
          hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) ha2 ((analyticAt_const (v := q 0)).fun_mul hd2),
          hJC.1.2.2.2.2.2.2.1 (N + 1) (analyticAt_const (v := q 0)) hd1,
          hJC.1.2.2.2.2.2.2.1 (N + 1) (analyticAt_const (v := q 0)) hd2, hG_eq_GL_i.self_of_nhds, hfd0]
    · exact hfd0
    · rfl
    · show jetTrunc (N + 1) (fun ε => -fderiv ℂ (fun q' => ft4GraphLift C_big.graph ε i x q') q (Pi.single 1 1)) =
        jetTrunc (N + 1) (fun ε => -fderiv ℂ (fun q' => R_old.lift.graph ε i x q') q (Pi.single 1 1))
      have hd1 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun q' => ft4GraphLift C_big.graph ε i x q') q (Pi.single 1 1)) 0 :=
        (c1b_partial_snd_an hGL_an_i (Pi.single 1 1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hd2 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun q' => R_old.lift.graph ε i x q') q (Pi.single 1 1)) 0 :=
        (c1b_partial_snd_an hG_an_i (Pi.single 1 1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      rw [hJC.1.2.2.2.2.2.2.2.1 (N + 1) hd1, hJC.1.2.2.2.2.2.2.2.1 (N + 1) hd2, hfd1]
    · rfl
  let φ_old : ℂ → K5Chart → K5Chart → P9Pt → P9Pt :=
    fun ε a b w => match R_old.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ a b w
  have hφ_congr : ∀ s : Fin 5,
      jetTrunc (N + 1) (fun ε => ft4PolyTransition C_big.point ε i j (k5Jet1 (ft4GraphLift C_big.graph ε i x) q) s) =
      jetTrunc (N + 1) (fun ε => φ_old ε i j (k5Jet1 (R_old.lift.graph ε i x) q) s) := by
    intro s
    have hP_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => ft4PolyTransition C_big.point v.1 i j v.2 s) (0, k5Jet1 (ft2FlatScalar i x) q) :=
      c1b_polyLift_analyticAt (hFinBig.2.1 i j).1 (fun w => C_big.point i j w s) (hFinBig.2.2.2.2.1 i j s) 0 hz0_ov
    have hO_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => φ_old v.1 i j v.2 s) (0, k5Jet1 (ft2FlatScalar i x) q) :=
      (hSrcOld.2.2.2.2 i j _ hz0_ov s).1
    have hJL_an : ∀ r : Fin 5, AnalyticAt ℂ (fun ε => k5Jet1 (ft4GraphLift C_big.graph ε i x) q r) 0 :=
      fun r => (c1b_k5Jet1_an hGL_an_i r).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hJO_an : ∀ r : Fin 5, AnalyticAt ℂ (fun ε => k5Jet1 (R_old.lift.graph ε i x) q r) 0 :=
      fun r => (c1b_k5Jet1_an hG_an_i r).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hstep1 := c1b_comp_congr (N + 1) (fun v : ℂ × P9Pt => ft4PolyTransition C_big.point v.1 i j v.2 s)
      (fun ε => k5Jet1 (ft4GraphLift C_big.graph ε i x) q) (fun ε => k5Jet1 (R_old.lift.graph ε i x) q)
      (k5Jet1 (ft2FlatScalar i x) q) hJetL0_eq hJL_an hJO_an hP_an hJ_congr
    have hstep2 := c1b_comp_congr_fg (N + 1)
      (fun v : ℂ × P9Pt => ft4PolyTransition C_big.point v.1 i j v.2 s)
      (fun v : ℂ × P9Pt => φ_old v.1 i j v.2 s)
      (fun ε => k5Jet1 (R_old.lift.graph ε i x) q) (k5Jet1 (ft2FlatScalar i x) q) hJet0_eq hJO_an hP_an hO_an
      (Filter.eventually_of_mem ((hFinBig.2.1 i j).1.mem_nhds hz0_ov) fun w hw =>
        (hJTL (N + 1) (C_big.point i j w s)).trans (hSrcOld.2.2.2.2 i j w hw s).2)
    exact hstep1.trans hstep2
  -- Compute target flat direction q'₀ := ![(p1p1Coord σ τ p).1, (p1p1Coord σ τ p).2] ∈ ball 0 rDir
  let q_poly : ℂ → K5Dir := fun ε => k5DirProj (ft4PolyTransition C_big.point ε i j) (ft4GraphLift C_big.graph ε i x) q
  let q_old : ℂ → K5Dir := fun ε => k5DirProj (φ_old ε i j) (R_old.lift.graph ε i x) q
  have hq_congr : ∀ r : Fin 2, jetTrunc (N + 1) (fun ε => q_poly ε r) = jetTrunc (N + 1) (fun ε => q_old ε r) := fun r => by
    fin_cases r
    · exact hφ_congr 2
    · exact hφ_congr 4
  have hq_poly_0 : q_poly 0 = ![k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) 2,
      k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) 4] := by
    have h1 : ft4PolyTransition C_big.point 0 i j (k5Jet1 (ft4GraphLift C_big.graph 0 i x) q) =
        k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) := by
      rw [hJetL0_eq]; funext s
      exact (c1b_jetLift_zero (N + 1) _).trans (congrFun (hPtFlat i j _ hz0_ov) s)
    funext r; fin_cases r
    · exact congrFun h1 2
    · exact congrFun h1 4
  have hq_old_0 : q_old 0 = q_poly 0 := by
    funext r; have h0 := congrArg (residue (N + 1)) (hq_congr r)
    rw [c1b_residue_jetTrunc, c1b_residue_jetTrunc] at h0; exact h0.symm
  have hq'_lt : ‖q_poly 0‖ < rDir := by
    have hmem := c1b_flat_k5Jet1_mem_overlap hδ₀ hR₀ hrDir hrDirR₀ h3rPt hx hp
    have htr2 : k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) 2 = (p1p1Coord σ τ p).1 := by
      rw [c1b_k5Transition_2]; unfold p1p1Coord p1FactorCoord; dsimp only [i, j, Prod.swap]
      by_cases h : σ.1 = τ.1 <;> simp [h, k5Jet1, q]
    have htr4 : k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) 4 = (p1p1Coord σ τ p).2 := by
      rw [c1b_k5Transition_4]; unfold p1p1Coord p1FactorCoord; dsimp only [i, j, Prod.swap]
      by_cases h : σ.2 = τ.2 <;> simp [h, k5Jet1, q]
    have h2 : ‖(p1p1Coord σ τ p).1‖ < rDir := by
      unfold p1p1Coord p1FactorCoord; dsimp only
      by_cases h1 : σ.1 = τ.1
      · simp only [h1, ↓reduceIte]; exact hp.1.1
      · simp only [h1, ↓reduceIte, norm_inv]
        have hpos : 0 < ‖p.1‖ := norm_pos_iff.2 (hmem.2.1.2 h1)
        have hlt := hp.1.2 h1
        refine lt_of_mul_lt_mul_left ?_ hpos.le
        rw [mul_inv_cancel₀ hpos.ne']
        have h2' := mul_lt_mul_of_pos_right hlt (by linarith : 0 < rDir)
        rwa [inv_mul_cancel₀ (by linarith : rDir ≠ 0)] at h2'
    have h4 : ‖(p1p1Coord σ τ p).2‖ < rDir := by
      unfold p1p1Coord p1FactorCoord; dsimp only
      by_cases h2' : σ.2 = τ.2
      · simp only [h2', ↓reduceIte]; exact hp.2.1
      · simp only [h2', ↓reduceIte, norm_inv]
        have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 (hmem.2.1.1 h2')
        have hlt := hp.2.2 h2'
        refine lt_of_mul_lt_mul_left ?_ hpos.le
        rw [mul_inv_cancel₀ hpos.ne']
        have h3' := mul_lt_mul_of_pos_right hlt (by linarith : 0 < rDir)
        rwa [inv_mul_cancel₀ (by linarith : rDir ≠ 0)] at h3'
    rw [hq_poly_0, htr2, htr4]
    exact (pi_norm_lt_iff (by linarith)).2 fun r => by fin_cases r <;> assumption
  have hGL_an_j : AnalyticAt ℂ (fun v : ℂ × K5Dir => ft4GraphLift C_big.graph v.1 j x v.2) (0, q_poly 0) :=
    c1b_comp (c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball) (fun u : MPt × K5Dir => C_big.graph j u.1 u.2)
      (hGrHol j) 0 ⟨hx0, mem_ball_zero_iff.2 (hq'_lt.trans_le hrDir_le)⟩)
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have hG_an_j : AnalyticAt ℂ (fun v : ℂ × K5Dir => R_old.lift.graph v.1 j x v.2) (0, q_poly 0) :=
    c1b_comp (hAnOld.1 j x hxR (q_poly 0) (hq'_lt.trans_le (hrDir_le.trans hRold_rad.2)))
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have hG_eq_GL_j : ∀ᶠ q' in 𝓝 (q_poly 0), jetTrunc (N + 1) (fun ε => ft4GraphLift C_big.graph ε j x q') =
      jetTrunc (N + 1) (fun ε => R_old.lift.graph ε j x q') := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq'_lt)] with q' hq'
    exact (hJTL (N + 1) (C_big.graph j x q')).trans
      (hSrcOld.2.2.1.1 j x hxR q' ((mem_ball_zero_iff.1 hq').trans_le (hrDir_le.trans hRold_rad.2)))
  have hJ_eq_j : ∀ᶠ q' in 𝓝 (q_poly 0),
      jetTrunc (N + 1) (fun ε => k5Jet1 (ft4GraphLift C_big.graph ε j x) q' m) =
      jetTrunc (N + 1) (fun ε => k5Jet1 (R_old.lift.graph ε j x) q' m) := by
    filter_upwards [eventually_eventually_nhds.2 hG_eq_GL_j,
      (continuousAt_const.prodMk continuousAt_id).eventually hGL_an_j.eventually_analyticAt,
      (continuousAt_const.prodMk continuousAt_id).eventually hG_an_j.eventually_analyticAt] with q' hq' hL' hO'
    have hfd0 : jetTrunc (N + 1) (fun ε => fderiv ℂ (fun w => ft4GraphLift C_big.graph ε j x w) q' (Pi.single 0 1)) =
        jetTrunc (N + 1) (fun ε => fderiv ℂ (fun w => R_old.lift.graph ε j x w) q' (Pi.single 0 1)) :=
      c1b_fderiv_jetTrunc_congr (N + 1) hL' hO' hq' (Pi.single 0 1)
    have hfd1 : jetTrunc (N + 1) (fun ε => fderiv ℂ (fun w => ft4GraphLift C_big.graph ε j x w) q' (Pi.single 1 1)) =
        jetTrunc (N + 1) (fun ε => fderiv ℂ (fun w => R_old.lift.graph ε j x w) q' (Pi.single 1 1)) :=
      c1b_fderiv_jetTrunc_congr (N + 1) hL' hO' hq' (Pi.single 1 1)
    fin_cases m
    · show jetTrunc (N + 1) (fun ε => ft4GraphLift C_big.graph ε j x q' - q' 0 * fderiv ℂ (fun w => ft4GraphLift C_big.graph ε j x w) q' (Pi.single 0 1)) =
        jetTrunc (N + 1) (fun ε => R_old.lift.graph ε j x q' - q' 0 * fderiv ℂ (fun w => R_old.lift.graph ε j x w) q' (Pi.single 0 1))
      have ha1 : AnalyticAt ℂ (fun ε => ft4GraphLift C_big.graph ε j x q') 0 := hL'.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have ha2 : AnalyticAt ℂ (fun ε => R_old.lift.graph ε j x q') 0 := hO'.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hd1 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => ft4GraphLift C_big.graph ε j x w) q' (Pi.single 0 1)) 0 :=
        (c1b_partial_snd_an hL' (Pi.single 0 1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hd2 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => R_old.lift.graph ε j x w) q' (Pi.single 0 1)) 0 :=
        (c1b_partial_snd_an hO' (Pi.single 0 1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) ha1 ((analyticAt_const (v := q' 0)).fun_mul hd1),
          hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) ha2 ((analyticAt_const (v := q' 0)).fun_mul hd2),
          hJC.1.2.2.2.2.2.2.1 (N + 1) (analyticAt_const (v := q' 0)) hd1,
          hJC.1.2.2.2.2.2.2.1 (N + 1) (analyticAt_const (v := q' 0)) hd2, hq'.self_of_nhds, hfd0]
    · exact hfd0
    · rfl
    · show jetTrunc (N + 1) (fun ε => -fderiv ℂ (fun w => ft4GraphLift C_big.graph ε j x w) q' (Pi.single 1 1)) =
        jetTrunc (N + 1) (fun ε => -fderiv ℂ (fun w => R_old.lift.graph ε j x w) q' (Pi.single 1 1))
      have hd1 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => ft4GraphLift C_big.graph ε j x w) q' (Pi.single 1 1)) 0 :=
        (c1b_partial_snd_an hL' (Pi.single 1 1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have hd2 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun w => R_old.lift.graph ε j x w) q' (Pi.single 1 1)) 0 :=
        (c1b_partial_snd_an hO' (Pi.single 1 1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      rw [hJC.1.2.2.2.2.2.2.2.1 (N + 1) hd1, hJC.1.2.2.2.2.2.2.2.1 (N + 1) hd2, hfd1]
    · rfl
  have hqp_an : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => q_poly ε r) 0 := fun r => by
    have hJL_pi : AnalyticAt ℂ (fun ε => k5Jet1 (ft4GraphLift C_big.graph ε i x) q) 0 :=
      AnalyticAt.pi fun s => (c1b_k5Jet1_an hGL_an_i s).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    fin_cases r
    · exact c1b_comp (c1b_polyLift_analyticAt (hFinBig.2.1 i j).1 (fun w => C_big.point i j w 2) (hFinBig.2.2.2.2.1 i j 2) 0 hz0_ov)
        (analyticAt_id.prod hJL_pi) (Prod.ext rfl hJetL0_eq)
    · exact c1b_comp (c1b_polyLift_analyticAt (hFinBig.2.1 i j).1 (fun w => C_big.point i j w 4) (hFinBig.2.2.2.2.1 i j 4) 0 hz0_ov)
        (analyticAt_id.prod hJL_pi) (Prod.ext rfl hJetL0_eq)
  have hqo_an : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => q_old ε r) 0 := fun r => by
    have hJO_pi : AnalyticAt ℂ (fun ε => k5Jet1 (R_old.lift.graph ε i x) q) 0 :=
      AnalyticAt.pi fun s => (c1b_k5Jet1_an hG_an_i s).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    fin_cases r
    · exact c1b_comp (hSrcOld.2.2.2.2 i j _ hz0_ov 2).1 (analyticAt_id.prod hJO_pi) (Prod.ext rfl hJet0_eq)
    · exact c1b_comp (hSrcOld.2.2.2.2 i j _ hz0_ov 4).1 (analyticAt_id.prod hJO_pi) (Prod.ext rfl hJet0_eq)
  have hRHS1 := c1b_comp_congr (N + 1) (fun v : ℂ × K5Dir => k5Jet1 (ft4GraphLift C_big.graph v.1 j x) v.2 m)
    q_poly q_old (q_poly 0) rfl hqp_an hqo_an (c1b_k5Jet1_an hGL_an_j m) hq_congr
  have hRHS2 := c1b_comp_congr_fg (N + 1)
    (fun v : ℂ × K5Dir => k5Jet1 (ft4GraphLift C_big.graph v.1 j x) v.2 m)
    (fun v : ℂ × K5Dir => k5Jet1 (R_old.lift.graph v.1 j x) v.2 m)
    q_old (q_poly 0) hq_old_0 hqo_an (c1b_k5Jet1_an hGL_an_j m) (c1b_k5Jet1_an hG_an_j m) hJ_eq_j
  have hOldLaw := hSrcOld.2.2.1.2.2.1 i j x hxR q hqR (by rwa [hJet0_eq]) m
  exact (hφ_congr m).trans (hOldLaw.trans (hRHS1.trans hRHS2).symm)

private theorem c1b_dirDomain_eq_ball {r : ℝ} (hr : 0 < r) :
    finiteScalarDirectionDomain r = ball (0 : K5Dir) r := by
  ext q; simp only [finiteScalarDirectionDomain, Set.mem_ofPred_eq, mem_ball_zero_iff, pi_norm_lt_iff hr]
  exact ⟨fun ⟨h0, h1⟩ m => by fin_cases m <;> assumption, fun h => ⟨h 0, h 1⟩⟩

private theorem c1b_eik_graph_slice_an [C1bCtx] {N : ℕ}
    (C_big : GenerationStage (N + 1)) {rPt rDir : ℝ}
    (hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_big.graph i u.1 u.2)
      (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir))
    (i : K5Chart) {x : MPt} (hx : x ∈ ball (0 : MPt) rPt) {q : K5Dir} (hq : ‖q‖ < rDir) :
    AnalyticAt ℂ (fun v : ℂ × K5Dir => ft4GraphLift C_big.graph v.1 i x v.2) (0, q) :=
  c1b_comp (c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball)
    (fun u : MPt × K5Dir => C_big.graph i u.1 u.2) (hGrHol i) 0 ⟨hx, mem_ball_zero_iff.2 hq⟩)
    (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl

private theorem c1b_eik_W_eval [C1bCtx] {N : ℕ}
    (C_big : GenerationStage (N + 1)) {rPt rDir : ℝ}
    (hFinBig : IsFiniteContactStage C_big) (hrDir : 1 < rDir)
    (hPtFlat : ∀ i j, ∀ z ∈ C_big.overlap i j, (fun q => residue (N + 1) (C_big.point i j z q)) = k5Transition i j z)
    (hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_big.graph i u.1 u.2)
      (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir))
    (hGrFlat : ∀ x ∈ ball (0 : MPt) rPt, ∀ i q, residue (N + 1) (C_big.graph i x q) = ft2FlatScalar i x q)
    {x : MPt} (hx : x ∈ ball (0 : MPt) rPt) {σ τ : P1P1Chart} {p : ℂ × ℂ}
    (hp : p ∈ p1p1Overlap rDir σ τ)
    (hov : k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ C_big.overlap σ.swap τ.swap) :
    let Z := finiteScalarFamilyGraphPoint (C_big.graph σ.swap x) p
    let W := stagePointJetEval (N + 1) (C_big.point σ.swap τ.swap) Z
    stagePointJetBody (N + 1) Z = k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∧
    (∀ s : Fin 5, W s = jetTrunc (N + 1) (fun ε => ft4PolyTransition C_big.point ε σ.swap τ.swap
      (k5Jet1 (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2]) s)) ∧
    ‖(![jetLift (N + 1) (W 2) 0, jetLift (N + 1) (W 4) 0] : K5Dir)‖ < rDir := by
  intro Z W
  have hrDir0 : 0 < rDir := zero_lt_one.trans hrDir
  have hq_norm : ‖(![p.1, p.2] : K5Dir)‖ < rDir :=
    (pi_norm_lt_iff hrDir0).2 fun r => by fin_cases r <;> [exact hp.1.1; exact hp.2.1]
  have h0_ev : ft4GraphLift C_big.graph 0 σ.swap x =ᶠ[𝓝 (![p.1, p.2] : K5Dir)] ft2FlatScalar σ.swap x :=
    Filter.Eventually.of_forall fun q => (c1b_jetLift_zero (N + 1) _).trans (hGrFlat x hx σ.swap q)
  have hJL0 : k5Jet1 (ft4GraphLift C_big.graph 0 σ.swap x) ![p.1, p.2] = k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] := by
    have hfd := h0_ev.fderiv_eq (𝕜 := ℂ); have hv := h0_ev.self_of_nhds
    funext r; fin_cases r <;> simp [k5Jet1, hv, hfd]
  have hZbody : stagePointJetBody (N + 1) Z = k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] := by
    funext m
    change residue (N + 1) (jetTrunc (N + 1) (fun ε => k5Jet1 (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2] m)) = _
    rw [c1b_residue_jetTrunc]; exact congrFun hJL0 m
  have hGL_an := c1b_eik_graph_slice_an C_big hGrHol σ.swap hx hq_norm
  have hZ0 : (fun r => jetLift (N + 1) (Z r) 0) = k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] := by
    funext r; rw [c1b_jetLift_zero]; exact congrFun hZbody r
  have hZ_an : ∀ r : Fin 5, AnalyticAt ℂ (fun ε => jetLift (N + 1) (Z r) ε) 0 := fun r => by
    rw [show (fun ε => jetLift (N + 1) (Z r) ε) = fun ε => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (Z r) l * ε ^ l from
      funext fun ε => c1b_jetLift_eq_sum (N + 1) (Z r) ε]
    exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (analyticAt_id.pow l)
  have hJ_an : ∀ r : Fin 5, AnalyticAt ℂ (fun ε => k5Jet1 (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2] r) 0 :=
    fun r => (c1b_k5Jet1_an hGL_an r).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hW_eq : ∀ s : Fin 5, W s = jetTrunc (N + 1) (fun ε => ft4PolyTransition C_big.point ε σ.swap τ.swap
      (k5Jet1 (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2]) s) := fun s =>
    c1b_comp_congr (N + 1) (fun v : ℂ × P9Pt => ft4PolyTransition C_big.point v.1 σ.swap τ.swap v.2 s)
      (fun ε r => jetLift (N + 1) (Z r) ε) (fun ε => k5Jet1 (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2])
      (k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2]) hZ0 hZ_an hJ_an
      (c1b_polyLift_analyticAt (hFinBig.2.1 σ.swap τ.swap).1 (fun w => C_big.point σ.swap τ.swap w s)
        (hFinBig.2.2.2.2.1 σ.swap τ.swap s) 0 hov)
      (fun r => hJTL (N + 1) (Z r))
  refine ⟨hZbody, hW_eq, ?_⟩
  have hW0 : ∀ s : Fin 5, jetLift (N + 1) (W s) 0 = k5Transition σ.swap τ.swap (k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2]) s := fun s => by
    rw [c1b_jetLift_zero, hW_eq s, c1b_residue_jetTrunc]
    unfold ft4PolyTransition
    rw [c1b_jetLift_zero, hJL0]
    exact congrFun (hPtFlat σ.swap τ.swap _ hov) s
  rw [hW0 2, hW0 4]
  have htr2 : k5Transition σ.swap τ.swap (k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2]) 2 = (p1p1Coord σ τ p).1 := by
    rw [c1b_k5Transition_2]; unfold p1p1Coord p1FactorCoord; dsimp only [Prod.swap]; by_cases h : σ.1 = τ.1 <;> simp [h, k5Jet1]
  have htr4 : k5Transition σ.swap τ.swap (k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2]) 4 = (p1p1Coord σ τ p).2 := by
    rw [c1b_k5Transition_4]; unfold p1p1Coord p1FactorCoord; dsimp only [Prod.swap]; by_cases h : σ.2 = τ.2 <;> simp [h, k5Jet1]
  rw [htr2, htr4]
  refine (pi_norm_lt_iff hrDir0).2 fun r => ?_; fin_cases r
  · change ‖(p1p1Coord σ τ p).1‖ < rDir
    unfold p1p1Coord p1FactorCoord; dsimp only
    by_cases h1 : σ.1 = τ.1
    · simp [h1, hp.1.1]
    · simp only [h1, ↓reduceIte, norm_inv]
      have hlt := hp.1.2 h1
      have hpos : 0 < ‖p.1‖ := lt_of_le_of_lt (inv_nonneg.2 hrDir0.le) hlt
      refine lt_of_mul_lt_mul_left ?_ hpos.le
      rw [mul_inv_cancel₀ hpos.ne']
      have h1' := mul_lt_mul_of_pos_right hlt hrDir0
      rwa [inv_mul_cancel₀ hrDir0.ne'] at h1'
  · change ‖(p1p1Coord σ τ p).2‖ < rDir
    unfold p1p1Coord p1FactorCoord; dsimp only
    by_cases h2' : σ.2 = τ.2
    · simp [h2', hp.2.1]
    · simp only [h2', ↓reduceIte, norm_inv]
      have hlt := hp.2.2 h2'
      have hpos : 0 < ‖p.2‖ := lt_of_le_of_lt (inv_nonneg.2 hrDir0.le) hlt
      refine lt_of_mul_lt_mul_left ?_ hpos.le
      rw [mul_inv_cancel₀ hpos.ne']
      have h1' := mul_lt_mul_of_pos_right hlt hrDir0
      rwa [inv_mul_cancel₀ hrDir0.ne'] at h1'

private theorem c1b_eik_norm_family [C1bCtx] {N : ℕ}
    (C_big : GenerationStage (N + 1)) {rPt rDir : ℝ}
    (hFinBig : IsFiniteContactStage C_big) (hrDir : 1 < rDir)
    (hPtFlat : ∀ i j, ∀ z ∈ C_big.overlap i j, (fun q => residue (N + 1) (C_big.point i j z q)) = k5Transition i j z)
    (hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_big.graph i u.1 u.2)
      (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir))
    (hGrFlat : ∀ x ∈ ball (0 : MPt) rPt, ∀ i q, residue (N + 1) (C_big.graph i x q) = ft2FlatScalar i x q)
    (hGrFour : ∀ x ∈ ball (0 : MPt) rPt, ∀ a₁ b₁ : Bool,
      C_big.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))
    (hLaw : FT4FiveCoordinateLaw C_big C_big.graph (ball (0 : MPt) rPt) rDir)
    (hOvIn : ∀ x ∈ ball (0 : MPt) rPt, ∀ σ τ : P1P1Chart, ∀ p ∈ p1p1Overlap rDir σ τ,
      k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ C_big.overlap σ.swap τ.swap)
    {x : MPt} (hx : x ∈ ball (0 : MPt) rPt) :
    IsNormalizedFiniteScalarFamilyOn C_big (fun i => C_big.graph i x) x rDir := by
  have hrDir0 : 0 < rDir := zero_lt_one.trans hrDir
  refine ⟨fun i l => by
      rw [c1b_dirDomain_eq_ball hrDir0]
      exact (hGrHol i l).comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
        fun q hq => ⟨hx, hq⟩,
    fun σ τ p hp => ?_, ?_⟩
  · have hov := hOvIn x hx σ τ p hp
    obtain ⟨hZbody, hW_eq, hq0_lt⟩ := c1b_eik_W_eval C_big hFinBig hrDir hPtFlat hGrHol hGrFlat hx hp hov
    refine ⟨by rw [hZbody]; exact hov, ?_⟩
    have hL := hLaw x hx σ τ p hp
    let Z := finiteScalarFamilyGraphPoint (C_big.graph σ.swap x) p
    let W := stagePointJetEval (N + 1) (C_big.point σ.swap τ.swap) Z
    have hGj_an := c1b_eik_graph_slice_an C_big hGrHol τ.swap hx hq0_lt
    have hW_an : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => (![jetLift (N + 1) (W 2) ε, jetLift (N + 1) (W 4) ε] : K5Dir) r) 0 := fun r => by
      fin_cases r
      · change AnalyticAt ℂ (fun ε => jetLift (N + 1) (W 2) ε) 0
        rw [show (fun ε => jetLift (N + 1) (W 2) ε) = fun ε => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (W 2) l * ε ^ l from
          funext fun ε => c1b_jetLift_eq_sum (N + 1) (W 2) ε]
        exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (analyticAt_id.pow l)
      · change AnalyticAt ℂ (fun ε => jetLift (N + 1) (W 4) ε) 0
        rw [show (fun ε => jetLift (N + 1) (W 4) ε) = fun ε => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (W 4) l * ε ^ l from
          funext fun ε => c1b_jetLift_eq_sum (N + 1) (W 4) ε]
        exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.fun_mul (analyticAt_id.pow l)
    have hq_norm : ‖(![p.1, p.2] : K5Dir)‖ < rDir :=
      (pi_norm_lt_iff hrDir0).2 fun r => by fin_cases r <;> [exact hp.1.1; exact hp.2.1]
    have hGLi_an := c1b_eik_graph_slice_an C_big hGrHol σ.swap hx hq_norm
    have hJL_pi : AnalyticAt ℂ (fun ε => k5Jet1 (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2]) 0 :=
      AnalyticAt.pi fun s => (c1b_k5Jet1_an hGLi_an s).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hJL0 : k5Jet1 (ft4GraphLift C_big.graph 0 σ.swap x) ![p.1, p.2] = k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] := by
      have he : (fun q => ft4GraphLift C_big.graph 0 σ.swap x q) =ᶠ[𝓝 (![p.1, p.2] : K5Dir)] ft2FlatScalar σ.swap x :=
        Filter.Eventually.of_forall fun q => (c1b_jetLift_zero (N + 1) _).trans (hGrFlat x hx σ.swap q)
      funext r; fin_cases r <;> simp [k5Jet1, he.self_of_nhds, he.fderiv_eq (𝕜 := ℂ)]
    have hImg_an : ∀ s : Fin 5, AnalyticAt ℂ (fun ε => ft4PolyTransition C_big.point ε σ.swap τ.swap
        (k5Jet1 (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2]) s) 0 := fun s =>
      c1b_comp (c1b_polyLift_analyticAt (hFinBig.2.1 σ.swap τ.swap).1 (fun w => C_big.point σ.swap τ.swap w s)
        (hFinBig.2.2.2.2.1 σ.swap τ.swap s) 0 hov)
        (analyticAt_id.prod hJL_pi) (Prod.ext rfl hJL0)
    have hkp_an : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => k5DirProj (ft4PolyTransition C_big.point ε σ.swap τ.swap)
        (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2] r) 0 := fun r => by
      fin_cases r <;> [exact hImg_an 2; exact hImg_an 4]
    have hEv := c1b_comp_congr (N + 1) (fun v : ℂ × K5Dir => ft4GraphLift C_big.graph v.1 τ.swap x v.2)
      (fun ε => ![jetLift (N + 1) (W 2) ε, jetLift (N + 1) (W 4) ε])
      (fun ε => k5DirProj (ft4PolyTransition C_big.point ε σ.swap τ.swap) (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2])
      ![jetLift (N + 1) (W 2) 0, jetLift (N + 1) (W 4) 0] rfl hW_an hkp_an hGj_an
      (fun r => by fin_cases r <;> [exact (hJTL (N + 1) (W 2)).trans (hW_eq 2); exact (hJTL (N + 1) (W 4)).trans (hW_eq 4)])
    have hU_eq : ∀ ε, ft4GraphLift C_big.graph ε τ.swap x
        (k5DirProj (ft4PolyTransition C_big.point ε σ.swap τ.swap) (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2]) =
        k5Jet1 (ft4GraphLift C_big.graph ε τ.swap x)
          (k5DirProj (ft4PolyTransition C_big.point ε σ.swap τ.swap) (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2]) 0 +
        k5Jet1 (ft4GraphLift C_big.graph ε τ.swap x)
          (k5DirProj (ft4PolyTransition C_big.point ε σ.swap τ.swap) (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2]) 2 *
        k5Jet1 (ft4GraphLift C_big.graph ε τ.swap x)
          (k5DirProj (ft4PolyTransition C_big.point ε σ.swap τ.swap) (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2]) 1 := by
      intro ε; simp only [k5Jet1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hT_an : ∀ s : Fin 5, AnalyticAt ℂ (fun ε => k5Jet1 (ft4GraphLift C_big.graph ε τ.swap x)
        (k5DirProj (ft4PolyTransition C_big.point ε σ.swap τ.swap) (ft4GraphLift C_big.graph ε σ.swap x) ![p.1, p.2]) s) 0 := by
      have hkp0 : k5DirProj (ft4PolyTransition C_big.point 0 σ.swap τ.swap)
          (ft4GraphLift C_big.graph 0 σ.swap x) ![p.1, p.2] = ![jetLift (N + 1) (W 2) 0, jetLift (N + 1) (W 4) 0] := by
        funext r; fin_cases r
        · have := congrArg (residue (N + 1)) ((hJTL (N + 1) (W 2)).trans (hW_eq 2))
          rw [c1b_residue_jetTrunc, c1b_residue_jetTrunc] at this; exact this.symm
        · have := congrArg (residue (N + 1)) ((hJTL (N + 1) (W 4)).trans (hW_eq 4))
          rw [c1b_residue_jetTrunc, c1b_residue_jetTrunc] at this; exact this.symm
      exact fun s => (c1b_k5Jet1_an hGj_an s).comp_of_eq (analyticAt_id.prod (AnalyticAt.pi hkp_an)) (Prod.ext rfl hkp0)
    change jetTrunc (N + 1) (fun ε => ft4GraphLift C_big.graph ε τ.swap x ![jetLift (N + 1) (W 2) ε, jetLift (N + 1) (W 4) ε]) = W 0 + W 2 * W 1
    rw [hEv, show (fun ε => ft4GraphLift C_big.graph ε τ.swap x (k5DirProj _ _ _)) = fun ε => _ from funext hU_eq,
        hJC.1.2.2.2.2.2.1 (N + 1) (hT_an 0) ((hT_an 2).fun_mul (hT_an 1)),
        hJC.1.2.2.2.2.2.2.1 (N + 1) (hT_an 2) (hT_an 1),
        ← hL 0, ← hL 2, ← hL 1, show W 0 = _ from hW_eq 0, show W 2 = _ from hW_eq 2, show W 1 = _ from hW_eq 1]
  · funext o; rcases o with ⟨a₁, b₁⟩
    have h00 := hGrFour x hx false false
    have h10 := hGrFour x hx true false
    have h01 := hGrFour x hx false true
    have h11 := hGrFour x hx true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h00 h10 h01 h11
    unfold finiteScalarFourEvaluation
    rw [h00, h10, h01, h11]
    fin_cases a₁ <;> fin_cases b₁ <;>
      (simp [ft2FlatScalar, p1Hat, p1Other, ← map_sub, ← map_add]; try (congr 1; ring))

private theorem c1b_eik_zero [C1bCtx] {N : ℕ} {P : GenerationPresentation}
    (C_big : GenerationStage (N + 1)) {rPt rDir η_m : ℝ}
    (hP : IsGenerationPresentation P) (hFinBig : IsFiniteContactStage C_big)
    (hrPt : 0 < rPt) (hrDir : 1 < rDir) (hη_m : 0 < η_m)
    (hPtFlat : ∀ i j, ∀ z ∈ C_big.overlap i j, (fun q => residue (N + 1) (C_big.point i j z q)) = k5Transition i j z)
    (hLogs : ∀ i j, P.independent i j → ∀ m < N + 1, ∀ y ∈ C_big.overlap j i, AnalyticAt ℂ (C_big.logCoeff i j (m + 1)) y)
    (hPtInd : ∀ i j, P.independent i j → ∀ z ∈ C_big.overlap i j, ∀ q,
      C_big.point i j z q = generationPointFromLog (N + 1) (C_big.logCoeff i j) i j z q)
    (hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_big.graph i u.1 u.2)
      (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir))
    (hGrFlat : ∀ x ∈ ball (0 : MPt) rPt, ∀ i q, residue (N + 1) (C_big.graph i x q) = ft2FlatScalar i x q)
    (hGrFour : ∀ x ∈ ball (0 : MPt) rPt, ∀ a₁ b₁ : Bool,
      C_big.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))
    (hLaw : FT4FiveCoordinateLaw C_big C_big.graph (ball (0 : MPt) rPt) rDir)
    (hOvIn : ∀ x ∈ ball (0 : MPt) rPt, ∀ σ τ : P1P1Chart, ∀ p ∈ p1p1Overlap rDir σ τ,
      k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ C_big.overlap σ.swap τ.swap)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ
      (fun w : ℂ × MPt => trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) w.1 w.2 a b)
      (ball (0 : ℂ) η_m ×ˢ ball (0 : MPt) rPt))
    (hAuxDet : ∀ w ∈ ball (0 : ℂ) η_m ×ˢ ball (0 : MPt) rPt,
      (trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) w.1 w.2).det ≠ 0) :
    ∀ i, ∀ y ∈ ball (0 : MPt) rPt, ∀ q ∈ ball (0 : K5Dir) rDir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun u : MPt × K5Dir => ft4GraphLift C_big.graph ε i u.1 u.2)
        (trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) ε y)⁻¹ y q) = 0 := by
  have hrDir0 : 0 < rDir := zero_lt_one.trans hrDir
  have hHolDir : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_big.graph i u.1 u.2)
      (ball (0 : MPt) rPt ×ˢ finiteScalarDirectionDomain rDir) := by
    intro i; rw [c1b_dirDomain_eq_ball hrDir0]; exact hGrHol i
  have hFits : ∀ x ∈ ball (0 : MPt) rPt, ∀ σ τ p, p ∈ p1p1Overlap rDir σ τ →
      let A := finiteTrialScalarOfLower (fun i => C_big.graph i x)
      jetTruncVec (N + 1) (fun e => finiteTrialScalarImage C_big A σ.swap τ.swap (e, trialDirection p)) =
        jetTruncVec (N + 1) (fun e => finiteTrialScalarTarget C_big A σ.swap τ.swap (e, trialDirection p)) := by
    intro x hx σ τ p hp A; funext m
    exact hLaw x hx σ τ p hp m
  have hNorm : ∀ x ∈ ball (0 : MPt) rPt, IsNormalizedFiniteScalarFamilyOn C_big (fun i => C_big.graph i x) x rDir :=
    fun x hx => c1b_eik_norm_family C_big hFinBig hrDir hPtFlat hGrHol hGrFlat hGrFour hLaw hOvIn hx
  obtain ⟨d_p, hd_p_pos, _, hnull_p⟩ := hNS P hP.2.2.1 C_big hFinBig rDir rPt hrDir hrPt
    hPtFlat hLogs (fun i j hij z hz => funext fun q => hPtInd i j hij z hz q) hHolDir hNorm hFits
  let fN : ℂ → MPt → K5Dir → ℂ := fun e => ft4GraphLift C_big.graph e (false, false)
  have hG_an : ∀ a₁ b₁ : Index, AnalyticOnNhd ℂ
      (fun w : ℂ × MPt => (trialMetricOfGraph fN w.1 w.2)⁻¹ a₁ b₁)
      (ball (0 : ℂ) η_m ×ˢ ball (0 : MPt) rPt) := fun a₁ b₁ w hw =>
    AnalyticMatrixInverse.analyticAt_inverse_component (fun u : ℂ × MPt => trialMetricOfGraph fN u.1 u.2)
      (fun c d => hAuxAn c d w hw) (hAuxDet w hw) a₁ b₁
  intro i y hy q hq
  let Eik : ℂ × MPt → ℂ := fun w => ft14LightStageEik
    (fun u : MPt × K5Dir => ft4GraphLift C_big.graph w.1 i u.1 u.2)
    (trialMetricOfGraph fN w.1 w.2)⁻¹ w.2 q
  have hEik_an : AnalyticOnNhd ℂ Eik (ball (0 : ℂ) η_m ×ˢ ball (0 : MPt) rPt) := by
    have hf_an_w : AnalyticOnNhd ℂ (fun w : ℂ × MPt => ft4GraphLift C_big.graph w.1 i w.2 q)
        (ball (0 : ℂ) η_m ×ˢ ball (0 : MPt) rPt) := fun w hw =>
      c1b_comp (c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball)
        (fun u : MPt × K5Dir => C_big.graph i u.1 u.2) (hGrHol i) w.1 ⟨hw.2, hq⟩)
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl
    have hfd_an : ∀ a₁ : Index, AnalyticOnNhd ℂ
        (fun w : ℂ × MPt => fderiv ℂ (fun y' : MPt => ft4GraphLift C_big.graph w.1 i y' q) w.2 (Pi.single a₁ 1))
        (ball (0 : ℂ) η_m ×ˢ ball (0 : MPt) rPt) :=
      fun a₁ w hw => c1b_partial_snd_an (hf_an_w w hw) (Pi.single a₁ 1)
    intro w hw
    exact Finset.analyticAt_fun_sum _ fun a₁ _ => (hfd_an a₁ w hw).fun_mul
      (Finset.analyticAt_fun_sum _ fun b₁ _ => (hG_an a₁ b₁ w hw).fun_mul (hfd_an b₁ w hw))
  have hcoeff_an := (hAmpD MPt (ball (0 : MPt) rPt) η_m Eik isOpen_ball hη_m hEik_an).1
  have hq_norm : ‖q‖ < rDir := mem_ball_zero_iff.1 hq
  have hp_dom : (q 0, q 1) ∈ p1p1ChartDomain rDir :=
    ⟨⟨(norm_le_pi_norm q 0).trans_lt hq_norm, False.elim⟩,
     ⟨(norm_le_pi_norm q 1).trans_lt hq_norm, False.elim⟩⟩
  have hq_eta : (![q 0, q 1] : K5Dir) = q := by funext l; fin_cases l <;> rfl
  have heik_eq_null : ∀ y' ∈ ball (0 : MPt) rPt,
      jetTrunc (N + 1) (fun ε => Eik (ε, y')) =
        nativeSkyQuadratic (N + 1)
          (fun σ z => jetLift (N + 1) (C_big.graph σ.swap z.2.1 z.2.2) z.1)
          (fun e x => (trialMetricOfGraph fN e x)⁻¹) y' i.swap (q 0, q 1) := by
    intro y' hy'; congr 1; funext ε
    have hdiff_u : DifferentiableAt ℂ (fun u : MPt × K5Dir => ft4GraphLift C_big.graph ε i u.1 u.2) (y', q) :=
      (c1b_comp (c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball)
        (fun u : MPt × K5Dir => C_big.graph i u.1 u.2) (hGrHol i) ε ⟨hy', hq⟩)
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hfd_a : ∀ a₁ : Index, fderiv ℂ (fun x' : MPt => ft4GraphLift C_big.graph ε i x' q) y' (Pi.single a₁ 1) =
        fderiv ℂ (fun u : MPt × K5Dir => ft4GraphLift C_big.graph ε i u.1 u.2) (y', q) (Pi.single a₁ 1, 0) := by
      intro a₁
      have hc := hdiff_u.hasFDerivAt.comp y' (hasFDerivAt_prodMk_left (𝕜 := ℂ) y' q)
      exact congrArg (fun L => L (Pi.single a₁ 1)) hc.fderiv
    unfold Eik ft14LightStageEik trialSkyEnergy trialSkyCovector Matrix.mulVec
    simp only [dotProduct, hq_eta, Prod.swap_swap]; simp_rw [hfd_a]; rfl
  apply (hJCB (N + 1)).2.2.2.2.2
  intro l hl
  have hzero_c : jetCoeff (N + 1) (0 : JetAlgebra (N + 1)) l = 0 := by
    rw [← map_zero (algebraMap ℂ (JetAlgebra (N + 1))), (hJCB (N + 1)).2.2.2.1]; split_ifs <;> rfl
  rw [hJCT, hzero_c]; simp only [hl, ↓reduceIte]
  have hzero_ball : (fun y' : MPt => ampTaylorCoeff (fun ε => Eik (ε, y')) l) =ᶠ[𝓝 (0 : MPt)] fun _ => (0 : ℂ) := by
    filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds ⟨mem_ball_self hd_p_pos, mem_ball_self hrPt⟩] with y' hy'
    have h0 := congrArg (fun a => jetCoeff (N + 1) a l)
      ((heik_eq_null y' hy'.2).trans (hnull_p y' hy'.1 i.swap (q 0, q 1) hp_dom))
    rw [hJCT, hzero_c] at h0; simpa only [hl, ↓reduceIte] using h0
  exact c1b_eqOn_ball_of_eventuallyEq hrPt (hcoeff_an l) analyticOnNhd_const hzero_ball y hy

private def c1bInvSpin : Fin 4 → Index := ![(0, 0), (1, 0), (0, 1), (1, 1)]

private theorem c1b_trialMetric_zero_eq {f : ℂ → MPt → K5Dir → ℂ} {rPt : ℝ} {x : MPt}
    (hx : x ∈ ball (0 : MPt) rPt)
    (hflat : ∀ y ∈ ball (0 : MPt) rPt, ∀ q : K5Dir, f 0 y q = ft2FlatScalar (false, false) y q)
    (hdet : (trialNineDirectionSystem f (0, x)).det ≠ 0) :
    trialMetricOfGraph f 0 x = FixedTangent.metric := by
  let u_flat : Fin 10 → ℂ := ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0]
  have hfd : ∀ (u₁ u₂ : ℂ) (a : Index), fderiv ℂ (fun y => f 0 y ![u₁, u₂]) x (Pi.single a 1) =
      ft2FlatScalar (false, false) (Pi.single a 1) ![u₁, u₂] := fun u₁ u₂ a => by
    have hev : (fun y => f 0 y ![u₁, u₂]) =ᶠ[𝓝 x] fun y => ft2FlatScalar (false, false) y ![u₁, u₂] :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hflat y hy ![u₁, u₂]
    rw [hev.fderiv_eq (𝕜 := ℂ), c1b_fderiv_flat]; simp [ft2ScalarCLM, ft2FlatScalar]
  have hcov : ∀ j : Fin 9, nineSpinEntries (nineGraphCovectors (f 0) x j) =
      fun k => (nineFlatCovectors j k : ℂ) := fun j => by
    funext k; fin_cases j <;> fin_cases k <;>
      simp [nineSpinEntries, nineGraphCovectors, nineFlatCovectors, nineDirectionGrid, hfd,
        ft2FlatScalar, p1Hat, p1Other]
  have hmul : (trialNineDirectionSystem f (0, x)).mulVec u_flat = nineTraceRhs := by
    unfold trialNineDirectionSystem
    have hsys : nineDirectionSystem (fun j => nineSpinEntries (nineGraphCovectors (f 0) x j)) =
        nineDirectionSystem (fun j k => (nineFlatCovectors j k : ℂ)) := by
      congr 1; funext j; exact hcov j
    rw [hsys]
    have hrhs : ∀ k : Fin 10, nineTraceRhs k = ![(0 : ℂ), 0, 0, 0, 0, 0, 0, 0, 0, 4] k := fun k =>
      Fin.lastCases (by simp [nineTraceRhs]; rfl)
        (fun j => by
          have h0 : nineTraceRhs j.castSucc = 0 := by simp [nineTraceRhs]
          rw [h0]; fin_cases j <;> rfl) k
    funext r; rw [hrhs r]
    (fin_cases r <;>
      simp [nineDirectionSystem, nineQuadRow, nineFlatCovectors, nineDirectionGrid, u_flat,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ])
    norm_num
  have hu : trialNineDirectionCoefficients f (0, x) = u_flat := by
    unfold trialNineDirectionCoefficients
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  have hunp : trialUnpack u_flat = FixedTangent.metric := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [trialUnpack, trialMetricSpinIndex, u_flat, FixedTangent.metric, epsilonLower]
  unfold trialMetricOfGraph
  rw [hu, hunp, Matrix.inv_eq_right_inv metric_mul_self]

private theorem c1b_trialMetric_nine_pointwise {f : ℂ → MPt → K5Dir → ℂ} {ε : ℂ} {x : MPt}
    (hdetS : (trialNineDirectionSystem f (ε, x)).det ≠ 0)
    (hdetU : (trialUnpack (trialNineDirectionCoefficients f (ε, x))).det ≠ 0) :
    (trialMetricOfGraph f ε x).det ≠ 0 ∧
    (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (trialMetricOfGraph f ε x)⁻¹ a b) = 4 ∧
    (∀ (u v : ℂ), u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
      let ell : MPt := fun b => fderiv ℂ (fun y => f ε y ![u, v]) x (Pi.single b 1)
      dotProduct ell ((trialMetricOfGraph f ε x)⁻¹.mulVec ell) = 0) := by
  let U := trialUnpack (trialNineDirectionCoefficients f (ε, x))
  have hinv_eq : (trialMetricOfGraph f ε x)⁻¹ = U := by
    unfold trialMetricOfGraph
    exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetU))
  have hmul : (trialNineDirectionSystem f (ε, x)).mulVec (trialNineDirectionCoefficients f (ε, x)) = nineTraceRhs := by
    unfold trialNineDirectionCoefficients
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetS), Matrix.one_mulVec]
  refine ⟨by unfold trialMetricOfGraph; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hdetU,
    ?_, ?_⟩
  · rw [hinv_eq]
    have h9 := congrFun hmul (9 : Fin 10)
    have hrow9 : trialNineDirectionSystem f (ε, x) (9 : Fin 10) = ![(0 : ℂ), 0, 0, 2, 0, -2, 0, 0, 0, 0] := rfl
    have hrhs9 : nineTraceRhs (9 : Fin 10) = 4 := by
      change nineTraceRhs (Fin.last 9) = 4; unfold nineTraceRhs; exact Fin.lastCases_last
    rw [Matrix.mulVec, hrow9, hrhs9] at h9
    simp [dotProduct, Fin.sum_univ_succ] at h9
    have htr : (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * U a b) =
        2 * (trialNineDirectionCoefficients f (ε, x) 3 - trialNineDirectionCoefficients f (ε, x) 5) := by
      simp [U, trialUnpack, trialMetricSpinIndex, Fintype.sum_prod_type, Fin.sum_univ_two,
        FixedTangent.metric, epsilonLower]; ring
    rw [htr]; linear_combination h9
  · intro u v hu hv; rw [hinv_eq]
    have hgrid : ∃ j : Fin 9, nineDirectionGrid (K := ℂ) j = (u, v) := by
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact ⟨8, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨5, rfl⟩
    obtain ⟨j, hj⟩ := hgrid
    have hj_eq := congrFun hmul j.castSucc
    have hrow : (trialNineDirectionSystem f (ε, x)).mulVec (trialNineDirectionCoefficients f (ε, x)) j.castSucc =
        dotProduct (nineGraphCovectors (f ε) x j) (U.mulVec (nineGraphCovectors (f ε) x j)) := by
      have hr : trialNineDirectionSystem f (ε, x) j.castSucc =
          nineQuadRow (nineSpinEntries (nineGraphCovectors (f ε) x j)) := by
        fin_cases j <;> rfl
      rw [Matrix.mulVec, hr]
      simp [dotProduct, Matrix.mulVec, nineQuadRow, nineSpinEntries, U, trialUnpack,
        trialMetricSpinIndex, Fintype.sum_prod_type, Fin.sum_univ_succ]
      ring
    have hcov_eq : nineGraphCovectors (f ε) x j = fun b => fderiv ℂ (fun y => f ε y ![u, v]) x (Pi.single b 1) := by
      unfold nineGraphCovectors; rw [hj]
    rw [hrow, hcov_eq] at hj_eq
    have hrhs0 : nineTraceRhs j.castSucc = 0 := by simp [nineTraceRhs]
    exact hj_eq.trans hrhs0

private theorem c1b_sum_invSpin {α : Type*} [AddCommMonoid α] (f : Index → α) :
    ∑ k : Fin 4, f (c1bInvSpin k) = ∑ a : Index, f a := by
  simp [Fin.sum_univ_four, Fintype.sum_prod_type, Fin.sum_univ_two, c1bInvSpin]
  ac_rfl

private theorem c1b_nineDirectionGrid_norm_le (j : Fin 9) :
    ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 := by
  fin_cases j <;>
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => by fin_cases s <;> simp [nineDirectionGrid]

private theorem c1b_metric_congr_sym_tr [C1bCtx] {N : ℕ}
    (C_big : GenerationStage (N + 1)) (R_old : SourceStageReadout)
    {rPt₀ rPt' η₀ η' : ℝ} {x : MPt}
    (hη₀ : 0 < η₀) (hη' : 0 < η')
    (hx : x ∈ ball (0 : MPt) rPt') (hx0 : x ∈ ball (0 : MPt) rPt₀) (hxR : x ∈ ball (0 : MPt) R_old.pointRadius)
    (hSrcOld : IsSourceStageReadout C_big R_old)
    (hOldSym : ∀ a b : Index, ∀ w ∈ ball (0 : ℂ) η₀ ×ˢ ball (0 : MPt) rPt₀,
      R_old.lift.rawMetric w.1 w.2 a b = R_old.lift.rawMetric w.1 w.2 b a)
    (hDetNew : ∀ ε ∈ ball (0 : ℂ) η', ∀ y ∈ ball (0 : MPt) rPt',
      R_old.lift.density ε y ≠ 0 ∧
      (trialNineDirectionSystem (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, y)).det ≠ 0 ∧
      (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, y))).det ≠ 0)
    (hAn_auxNi : ∀ a b, AnalyticAt ℂ (fun ε => (trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) ε x)⁻¹ a b) 0)
    (hAn_d : AnalyticAt ℂ (fun ε => R_old.lift.density ε x) 0)
    (hAn_gN : ∀ a b, AnalyticAt ℂ (fun ε => ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) R_old.lift.density ε x a b) 0)
    (hAn_auxO : ∀ a b, AnalyticAt ℂ (fun ε => R_old.lift.auxMetric ε x a b) 0)
    (hdetO0 : (R_old.lift.auxMetric 0 x).det ≠ 0)
    (hAn_auxOi : ∀ a b, AnalyticAt ℂ (fun ε => (R_old.lift.auxMetric ε x)⁻¹ a b) 0)
    (hAn_gO : ∀ a b, AnalyticAt ℂ (fun ε => R_old.lift.rawMetric ε x a b) 0) :
    let fN := fun e => ft4GraphLift C_big.graph e (false, false)
    let aux_new := trialMetricOfGraph fN
    let g_new := ft5RawOfAux fN R_old.lift.density
    let σ : JetAlgebra (N + 1) := jetTrunc (N + 1) (fun ε => R_old.lift.density ε x)
    let H : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) :=
      Matrix.of fun r c => jetTrunc (N + 1) (fun ε => (aux_new ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin c))
    let K : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) :=
      Matrix.of fun r c => jetTrunc (N + 1) (fun ε => (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin c))
    let gM : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) :=
      Matrix.of fun r c => jetTrunc (N + 1) (fun ε => g_new ε x (c1bInvSpin r) (c1bInvSpin c))
    let hM : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) :=
      Matrix.of fun r c => jetTrunc (N + 1) (fun ε => R_old.lift.rawMetric ε x (c1bInvSpin r) (c1bInvSpin c))
    H.IsSymm ∧ K.IsSymm ∧ 2 * (H 0 3 - H 1 2) = 4 ∧ 2 * (K 0 3 - K 1 2) = 4 ∧
      H * (σ ^ 2 • gM) = 1 ∧ K * (σ ^ 2 • hM) = 1 := by
  intro fN aux_new g_new σ H K gM hM
  have hAn_d2 : AnalyticAt ℂ (fun ε => R_old.lift.density ε x ^ 2) 0 :=
    (hAn_d.fun_mul hAn_d).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
  have hσ2 : jetTrunc (N + 1) (fun ε => R_old.lift.density ε x ^ 2) = σ ^ 2 := by
    have e : (fun ε => R_old.lift.density ε x ^ 2) = fun ε => R_old.lift.density ε x * R_old.lift.density ε x :=
      funext fun _ => sq _
    rw [e, c1b_jt_mul (N + 1) hAn_d hAn_d, sq]
  have hH_sym : H.IsSymm := by
    ext r c; simp only [Matrix.transpose_apply, H, Matrix.of_apply]
    refine c1b_jt_congr (N + 1) (Filter.Eventually.of_forall fun ε => ?_)
    have hsym : (aux_new ε x).transpose = aux_new ε x := by
      ext a b; exact hJC.2.2.1 fN ε x b a
    have hinv_sym : ((aux_new ε x)⁻¹).transpose = (aux_new ε x)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hsym]
    exact congrFun (congrFun hinv_sym (c1bInvSpin r)) (c1bInvSpin c)
  have hAuxN_inv_mul : H * (σ ^ 2 • gM) = 1 := by
    have hG_an : ∀ r c, AnalyticAt ℂ (fun ε => R_old.lift.density ε x ^ 2 * g_new ε x (c1bInvSpin r) (c1bInvSpin c)) 0 :=
      fun r c => hAn_d2.fun_mul (hAn_gN _ _)
    ext r c
    have hsum : (H * (σ ^ 2 • gM)) r c = jetTrunc (N + 1) (fun ε =>
        ∑ k : Fin 4, (aux_new ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin k) *
          (R_old.lift.density ε x ^ 2 * g_new ε x (c1bInvSpin k) (c1bInvSpin c))) := by
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, H, gM, Matrix.of_apply]
      rw [c1b_jt_sum (N + 1) Finset.univ _ fun k _ => (hAn_auxNi _ _).fun_mul (hG_an k c)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [c1b_jt_mul (N + 1) (hAn_auxNi _ _) (hG_an k c), c1b_jt_mul (N + 1) hAn_d2 (hAn_gN _ _), hσ2]
    rw [hsum]
    have hev : (fun ε => ∑ k : Fin 4, (aux_new ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin k) *
          (R_old.lift.density ε x ^ 2 * g_new ε x (c1bInvSpin k) (c1bInvSpin c))) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => if r = c then (1 : ℂ) else 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη')] with ε hε
      have hdne := (hDetNew ε hε x hx).1
      have hdetε : (aux_new ε x).det ≠ 0 := by
        show (trialUnpack (trialNineDirectionCoefficients fN (ε, x)))⁻¹.det ≠ 0
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero (hDetNew ε hε x hx).2.2
      have hprod := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetε)) (c1bInvSpin r)) (c1bInvSpin c)
      have hsum_idx : (∑ k : Fin 4, (aux_new ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin k) *
            (R_old.lift.density ε x ^ 2 * g_new ε x (c1bInvSpin k) (c1bInvSpin c))) =
          ∑ a : Index, (aux_new ε x)⁻¹ (c1bInvSpin r) a * aux_new ε x a (c1bInvSpin c) := by
        have hstep : ∀ k : Fin 4, R_old.lift.density ε x ^ 2 * g_new ε x (c1bInvSpin k) (c1bInvSpin c) =
            aux_new ε x (c1bInvSpin k) (c1bInvSpin c) := fun k => by
          change R_old.lift.density ε x ^ 2 * ((R_old.lift.density ε x ^ 2)⁻¹ * aux_new ε x _ _) = _
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hdne), one_mul]
        simp_rw [hstep]
        exact c1b_sum_invSpin (fun a => (aux_new ε x)⁻¹ (c1bInvSpin r) a * aux_new ε x a (c1bInvSpin c))
      rw [hsum_idx]; change ((aux_new ε x)⁻¹ * aux_new ε x) (c1bInvSpin r) (c1bInvSpin c) = _
      rw [hprod]; by_cases hrc : r = c
      · subst hrc; simp
      · have hne : c1bInvSpin r ≠ c1bInvSpin c := by fin_cases r <;> fin_cases c <;> simp [c1bInvSpin] at hrc ⊢
        simp [hrc, hne]
    rw [c1b_jt_congr (N + 1) hev]; by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte, Matrix.one_apply_eq]; exact hJC.1.2.2.2.2.1 (N + 1)
    · simp only [hrc, ↓reduceIte]; rw [Matrix.one_apply_ne hrc]; exact hJC.1.2.2.2.1 (N + 1)
  have hM_eq : σ ^ 2 • hM = Matrix.of fun r c => jetTrunc (N + 1) (fun ε => R_old.lift.auxMetric ε x (c1bInvSpin r) (c1bInvSpin c)) := by
    ext r c; simp only [Matrix.smul_apply, smul_eq_mul, hM, Matrix.of_apply]
    rw [(hSrcOld.2.2.1.2.2.2.1 x hxR).2 (c1bInvSpin r) (c1bInvSpin c),
        c1b_jt_mul (N + 1) hAn_d2 (hAn_gO _ _), hσ2]
  have hdet_an : AnalyticAt ℂ (fun ε => (R_old.lift.auxMetric ε x).det) 0 :=
    AnalyticMatrixInverse.analyticAt_det (fun ε => R_old.lift.auxMetric ε x) hAn_auxO
  have hAuxO_inv_mul : K * (σ ^ 2 • hM) = 1 := by
    rw [hM_eq]; ext r c
    have hsum : (K * Matrix.of fun r' c' => jetTrunc (N + 1) (fun ε => R_old.lift.auxMetric ε x (c1bInvSpin r') (c1bInvSpin c'))) r c =
        jetTrunc (N + 1) (fun ε => ∑ k : Fin 4, (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin k) *
          R_old.lift.auxMetric ε x (c1bInvSpin k) (c1bInvSpin c)) := by
      simp only [Matrix.mul_apply, K, Matrix.of_apply]
      rw [c1b_jt_sum (N + 1) Finset.univ _ fun k _ => (hAn_auxOi _ _).fun_mul (hAn_auxO _ _)]
      refine Finset.sum_congr rfl fun k _ => (c1b_jt_mul (N + 1) (hAn_auxOi _ _) (hAn_auxO _ _)).symm
    rw [hsum]
    have hev : (fun ε => ∑ k : Fin 4, (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin k) *
          R_old.lift.auxMetric ε x (c1bInvSpin k) (c1bInvSpin c)) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => if r = c then (1 : ℂ) else 0 := by
      filter_upwards [hdet_an.continuousAt.eventually_ne hdetO0] with ε hdetε
      have hprod := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetε)) (c1bInvSpin r)) (c1bInvSpin c)
      have hsum_idx : (∑ k : Fin 4, (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin k) *
            R_old.lift.auxMetric ε x (c1bInvSpin k) (c1bInvSpin c)) =
          ((R_old.lift.auxMetric ε x)⁻¹ * R_old.lift.auxMetric ε x) (c1bInvSpin r) (c1bInvSpin c) :=
        c1b_sum_invSpin (fun a => (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r) a * R_old.lift.auxMetric ε x a (c1bInvSpin c))
      rw [hsum_idx, hprod]; by_cases hrc : r = c
      · subst hrc; simp
      · have hne : c1bInvSpin r ≠ c1bInvSpin c := by fin_cases r <;> fin_cases c <;> simp [c1bInvSpin] at hrc ⊢
        simp [hrc, hne]
    rw [c1b_jt_congr (N + 1) hev]; by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte, Matrix.one_apply_eq]; exact hJC.1.2.2.2.2.1 (N + 1)
    · simp only [hrc, ↓reduceIte]; rw [Matrix.one_apply_ne hrc]; exact hJC.1.2.2.2.1 (N + 1)
  have hAuxO_mul_inv : (σ ^ 2 • hM) * K = 1 := by
    rw [hM_eq]; ext r c
    have hsum : ((Matrix.of fun r' c' => jetTrunc (N + 1) (fun ε => R_old.lift.auxMetric ε x (c1bInvSpin r') (c1bInvSpin c'))) * K) r c =
        jetTrunc (N + 1) (fun ε => ∑ k : Fin 4, R_old.lift.auxMetric ε x (c1bInvSpin r) (c1bInvSpin k) *
          (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin k) (c1bInvSpin c)) := by
      simp only [Matrix.mul_apply, K, Matrix.of_apply]
      rw [c1b_jt_sum (N + 1) Finset.univ _ fun k _ => (hAn_auxO _ _).fun_mul (hAn_auxOi _ _)]
      refine Finset.sum_congr rfl fun k _ => (c1b_jt_mul (N + 1) (hAn_auxO _ _) (hAn_auxOi _ _)).symm
    rw [hsum]
    have hev : (fun ε => ∑ k : Fin 4, R_old.lift.auxMetric ε x (c1bInvSpin r) (c1bInvSpin k) *
          (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin k) (c1bInvSpin c)) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => if r = c then (1 : ℂ) else 0 := by
      filter_upwards [hdet_an.continuousAt.eventually_ne hdetO0] with ε hdetε
      have hprod := congrFun (congrFun (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetε)) (c1bInvSpin r)) (c1bInvSpin c)
      have hsum_idx : (∑ k : Fin 4, R_old.lift.auxMetric ε x (c1bInvSpin r) (c1bInvSpin k) *
            (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin k) (c1bInvSpin c)) =
          (R_old.lift.auxMetric ε x * (R_old.lift.auxMetric ε x)⁻¹) (c1bInvSpin r) (c1bInvSpin c) :=
        c1b_sum_invSpin (fun a => R_old.lift.auxMetric ε x (c1bInvSpin r) a * (R_old.lift.auxMetric ε x)⁻¹ a (c1bInvSpin c))
      rw [hsum_idx, hprod]; by_cases hrc : r = c
      · subst hrc; simp
      · have hne : c1bInvSpin r ≠ c1bInvSpin c := by fin_cases r <;> fin_cases c <;> simp [c1bInvSpin] at hrc ⊢
        simp [hrc, hne]
    rw [c1b_jt_congr (N + 1) hev]; by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte, Matrix.one_apply_eq]; exact hJC.1.2.2.2.2.1 (N + 1)
    · simp only [hrc, ↓reduceIte]; rw [Matrix.one_apply_ne hrc]; exact hJC.1.2.2.2.1 (N + 1)
  have hK_sym : K.IsSymm := by
    have hA_sym : (σ ^ 2 • hM).IsSymm := by
      ext r c; simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hM, Matrix.of_apply]
      congr 1; refine c1b_jt_congr (N + 1) ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη₀)] with ε hε
      exact hOldSym (c1bInvSpin c) (c1bInvSpin r) (ε, x) ⟨hε, hx0⟩
    calc K.transpose = K.transpose * 1 := (Matrix.mul_one _).symm
      _ = K.transpose * ((σ ^ 2 • hM) * K) := by rw [hAuxO_mul_inv]
      _ = (K.transpose * (σ ^ 2 • hM).transpose) * K := by rw [hA_sym.eq, Matrix.mul_assoc]
      _ = ((σ ^ 2 • hM) * K).transpose * K := by rw [Matrix.transpose_mul]
      _ = K := by rw [hAuxO_mul_inv, Matrix.transpose_one, Matrix.one_mul]
  have hH_tr : 2 * (H 0 3 - H 1 2) = 4 := by
    have hev : (fun ε => 2 * ((aux_new ε x)⁻¹ (0, 0) (1, 1) - (aux_new ε x)⁻¹ (1, 0) (0, 1))) =ᶠ[𝓝 (0 : ℂ)] fun _ => (4 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη')] with ε hε
      have h9 := (c1b_trialMetric_nine_pointwise (hDetNew ε hε x hx).2.1 (hDetNew ε hε x hx).2.2).2.1
      have hsym : ∀ a b, (aux_new ε x)⁻¹ a b = (aux_new ε x)⁻¹ b a := fun a b => by
        have h1 : (aux_new ε x).transpose = aux_new ε x := by ext u w; exact hJC.2.2.1 fN ε x w u
        have h2 : ((aux_new ε x)⁻¹).transpose = (aux_new ε x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, h1]
        exact congrFun (congrFun h2 b) a
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower] at h9
      have hs1 : (aux_new ε x)⁻¹ (1, 1) (0, 0) = (aux_new ε x)⁻¹ (0, 0) (1, 1) := hsym (1, 1) (0, 0)
      have hs2 : (aux_new ε x)⁻¹ (0, 1) (1, 0) = (aux_new ε x)⁻¹ (1, 0) (0, 1) := hsym (0, 1) (1, 0)
      rw [hs1, hs2] at h9; linear_combination h9
    have h4 : jetTrunc (N + 1) (fun _ : ℂ => (4 : ℂ)) = 4 := (hJC.1.2.2.1 (N + 1) 4).trans (map_ofNat _ 4)
    have h2 : jetTrunc (N + 1) (fun _ : ℂ => (2 : ℂ)) = 2 := (hJC.1.2.2.1 (N + 1) 2).trans (map_ofNat _ 2)
    calc 2 * (H 0 3 - H 1 2)
        = jetTrunc (N + 1) (fun _ : ℂ => (2 : ℂ)) * (jetTrunc (N + 1) (fun ε => (aux_new ε x)⁻¹ (0, 0) (1, 1)) -
            jetTrunc (N + 1) (fun ε => (aux_new ε x)⁻¹ (1, 0) (0, 1))) := by rw [h2]; rfl
      _ = jetTrunc (N + 1) (fun ε => 2 * ((aux_new ε x)⁻¹ (0, 0) (1, 1) - (aux_new ε x)⁻¹ (1, 0) (0, 1))) := by
            rw [← hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (hAn_auxNi _ _) (hAn_auxNi _ _),
                ← c1b_jt_mul (N + 1) analyticAt_const ((hAn_auxNi _ _).fun_sub (hAn_auxNi _ _))]
      _ = 4 := (c1b_jt_congr (N + 1) hev).trans h4
  have hK_tr : 2 * (K 0 3 - K 1 2) = 4 := by
    have htr := (hSrcOld.2.2.1.2.1 x hxR).2.1
    have h4 : jetTrunc (N + 1) (fun _ : ℂ => (4 : ℂ)) = 4 := (hJC.1.2.2.1 (N + 1) 4).trans (map_ofNat _ 4)
    rw [h4] at htr
    rw [c1b_jt_sum (N + 1) Finset.univ (fun a ε => ∑ b : Index, FixedTangent.metric a b * (R_old.lift.auxMetric ε x)⁻¹ a b)
      fun a _ => Finset.analyticAt_fun_sum _ fun b _ => analyticAt_const.fun_mul (hAn_auxOi a b)] at htr
    have hterm : ∀ a : Index, jetTrunc (N + 1) (fun ε => ∑ b : Index, FixedTangent.metric a b * (R_old.lift.auxMetric ε x)⁻¹ a b) =
        ∑ b : Index, algebraMap ℂ (JetAlgebra (N + 1)) (FixedTangent.metric a b) * jetTrunc (N + 1) (fun ε => (R_old.lift.auxMetric ε x)⁻¹ a b) :=
      fun a => by
        rw [c1b_jt_sum (N + 1) Finset.univ (fun b ε => FixedTangent.metric a b * (R_old.lift.auxMetric ε x)⁻¹ a b)
          fun b _ => analyticAt_const.fun_mul (hAn_auxOi a b)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [c1b_jt_mul (N + 1) analyticAt_const (hAn_auxOi a b), hJC.1.2.2.1 (N + 1)]
    simp_rw [hterm] at htr
    have hKsym30 : K 3 0 = K 0 3 := congrFun (congrFun hK_sym.eq 0) 3
    have hKsym21 : K 2 1 = K 1 2 := congrFun (congrFun hK_sym.eq 1) 2
    have htr' : ∑ a : Index, ∑ b : Index, algebraMap ℂ (JetAlgebra (N + 1)) (FixedTangent.metric a b) *
        jetTrunc (N + 1) (fun ε => (R_old.lift.auxMetric ε x)⁻¹ a b) =
        (K 0 3 + K 3 0) - (K 1 2 + K 2 1) := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower, K, c1bInvSpin]
      ring
    rw [htr', hKsym30, hKsym21] at htr; linear_combination htr
  exact ⟨hH_sym, hK_sym, hH_tr, hK_tr, hAuxN_inv_mul, hAuxO_inv_mul⟩

private theorem c1b_metric_congr_null [C1bCtx] {N : ℕ}
    (C_big : GenerationStage (N + 1)) (R_old : SourceStageReadout)
    {rPt₀ rPt' rDir₀ η' : ℝ} {x : MPt}
    (hrDir₀ : 1 < rDir₀) (hη' : 0 < η')
    (hRold_rad : rPt₀ ≤ R_old.pointRadius ∧ rDir₀ ≤ R_old.directionRadius)
    (hx : x ∈ ball (0 : MPt) rPt') (hx0 : x ∈ ball (0 : MPt) rPt₀) (hxR : x ∈ ball (0 : MPt) R_old.pointRadius)
    (hSrcOld : IsSourceStageReadout C_big R_old)
    (hAnOld : IsAnalyticSourceReadout C_big R_old)
    (hGrHol : JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_big.graph (false, false) u.1 u.2)
      (ball (0 : MPt) rPt₀ ×ˢ ball (0 : K5Dir) rDir₀))
    (hDetNew : ∀ ε ∈ ball (0 : ℂ) η', ∀ y ∈ ball (0 : MPt) rPt',
      R_old.lift.density ε y ≠ 0 ∧
      (trialNineDirectionSystem (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, y)).det ≠ 0 ∧
      (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, y))).det ≠ 0)
    (hAn_auxNi : ∀ a b, AnalyticAt ℂ (fun ε => (trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) ε x)⁻¹ a b) 0)
    (hAn_auxOi : ∀ a b, AnalyticAt ℂ (fun ε => (R_old.lift.auxMetric ε x)⁻¹ a b) 0) :
    let fN := fun e => ft4GraphLift C_big.graph e (false, false)
    let aux_new := trialMetricOfGraph fN
    let v : Fin 9 → Fin 4 → JetAlgebra (N + 1) := fun j k =>
      jetTrunc (N + 1) (fun ε => nineSpinEntries (nineGraphCovectors (fN ε) x j) k)
    let H : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) :=
      Matrix.of fun r c => jetTrunc (N + 1) (fun ε => (aux_new ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin c))
    let K : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) :=
      Matrix.of fun r c => jetTrunc (N + 1) (fun ε => (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin c))
    (∀ j : Fin 9, dotProduct (v j) (H.mulVec (v j)) = 0) ∧
    (∀ j : Fin 9, dotProduct (v j) (K.mulVec (v j)) = 0) := by
  intro fN aux_new v H K
  have hgrid_mem : ∀ j : Fin 9,
      (nineDirectionGrid (K := ℂ) j).1 ∈ ({-1, 0, 1} : Set ℂ) ∧
      (nineDirectionGrid (K := ℂ) j).2 ∈ ({-1, 0, 1} : Set ℂ) := fun j => by
    fin_cases j <;> simp [nineDirectionGrid]
  have hfn_at : ∀ j : Fin 9,
      AnalyticAt ℂ (fun p : ℂ × MPt => fN p.1 p.2 ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (0, x) := fun j =>
    c1b_comp (c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball)
      (fun w : MPt × K5Dir => C_big.graph (false, false) w.1 w.2) hGrHol 0
      ⟨hx0, mem_ball_zero_iff.2 ((c1b_nineDirectionGrid_norm_le j).trans_lt hrDir₀)⟩)
      (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl
  have hcov_an : ∀ (j : Fin 9) (k : Fin 4), AnalyticAt ℂ (fun ε => nineSpinEntries (nineGraphCovectors (fN ε) x j) k) 0 := fun j k => by
    have h1 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => fN ε y ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) x (Pi.single (c1bInvSpin k) 1)) 0 :=
      c1b_comp (c1b_partial_snd_an (hfn_at j) (Pi.single (c1bInvSpin k) 1)) (analyticAt_id.prod analyticAt_const) rfl
    fin_cases k <;> exact h1
  have hH_null : ∀ j : Fin 9, dotProduct (v j) (H.mulVec (v j)) = 0 := by
    intro j
    have hsum : dotProduct (v j) (H.mulVec (v j)) = jetTrunc (N + 1) (fun ε =>
        dotProduct (nineGraphCovectors (fN ε) x j) ((aux_new ε x)⁻¹.mulVec (nineGraphCovectors (fN ε) x j))) := by
      have h1 : (fun ε => dotProduct (nineGraphCovectors (fN ε) x j) ((aux_new ε x)⁻¹.mulVec (nineGraphCovectors (fN ε) x j))) =
          fun ε => ∑ r : Fin 4, nineSpinEntries (nineGraphCovectors (fN ε) x j) r *
            ∑ c : Fin 4, (aux_new ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin c) * nineSpinEntries (nineGraphCovectors (fN ε) x j) c := by
        funext ε; unfold dotProduct Matrix.mulVec
        rw [← c1b_sum_invSpin (fun a => nineGraphCovectors (fN ε) x j a * dotProduct ((aux_new ε x)⁻¹ a) (nineGraphCovectors (fN ε) x j))]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hs : dotProduct ((aux_new ε x)⁻¹ (c1bInvSpin r)) (nineGraphCovectors (fN ε) x j) =
            ∑ c : Fin 4, (aux_new ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin c) * nineSpinEntries (nineGraphCovectors (fN ε) x j) c :=
          (c1b_sum_invSpin (fun b => (aux_new ε x)⁻¹ (c1bInvSpin r) b * nineGraphCovectors (fN ε) x j b)).symm
        rw [hs]; fin_cases r <;> rfl
      rw [h1, c1b_jt_sum (N + 1) Finset.univ _ fun r _ => (hcov_an j r).fun_mul
        (Finset.analyticAt_fun_sum _ fun c _ => (hAn_auxNi _ _).fun_mul (hcov_an j c))]
      simp only [dotProduct, Matrix.mulVec, H, v, Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [c1b_jt_mul (N + 1) (hcov_an j r)
            (Finset.analyticAt_fun_sum _ fun c _ => (hAn_auxNi _ _).fun_mul (hcov_an j c)),
          c1b_jt_sum (N + 1) Finset.univ _ fun c _ => (hAn_auxNi _ _).fun_mul (hcov_an j c)]
      congr 1; refine Finset.sum_congr rfl fun c _ => (c1b_jt_mul (N + 1) (hAn_auxNi _ _) (hcov_an j c)).symm
    rw [hsum]
    refine (c1b_jt_congr (N + 1) ?_).trans (hJC.1.2.2.2.1 (N + 1))
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη')] with ε hε
    exact (c1b_trialMetric_nine_pointwise (hDetNew ε hε x hx).2.1 (hDetNew ε hε x hx).2.2).2.2 _ _
      (hgrid_mem j).1 (hgrid_mem j).2
  have hK_null : ∀ j : Fin 9, dotProduct (v j) (K.mulVec (v j)) = 0 := by
    intro j
    let u := nineDirectionGrid (K := ℂ) j
    have hu_lt : ‖(![u.1, u.2] : K5Dir)‖ < rDir₀ := (c1b_nineDirectionGrid_norm_le j).trans_lt hrDir₀
    have harg_fo : AnalyticAt ℂ (fun p : ℂ × MPt => (p.1, p.2, (![u.1, u.2] : K5Dir))) (0, x) :=
      analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
    have hfo := c1b_comp (hAnOld.1 (false, false) x hxR ![u.1, u.2] (hu_lt.trans_le hRold_rad.2)) harg_fo rfl
    have hcov_eq : ∀ k : Fin 4, v j k =
        jetTrunc (N + 1) (fun ε => nineSpinEntries (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j) k) := fun k => by
      have h1 : jetTrunc (N + 1) (fun ε => fderiv ℂ (fun y => fN ε y ![u.1, u.2]) x (Pi.single (c1bInvSpin k) 1)) =
          jetTrunc (N + 1) (fun ε => fderiv ℂ (fun y => R_old.lift.graph ε (false, false) y ![u.1, u.2]) x (Pi.single (c1bInvSpin k) 1)) := by
        refine c1b_fderiv_jetTrunc_congr (N + 1) (hfn_at j) hfo ?_ (Pi.single (c1bInvSpin k) 1)
        filter_upwards [isOpen_ball.mem_nhds hx0] with y hy
        exact (hJTL (N + 1) (C_big.graph (false, false) y ![u.1, u.2])).trans
          (hSrcOld.2.2.1.1 (false, false) y (ball_subset_ball hRold_rad.1 hy) ![u.1, u.2] (hu_lt.trans_le hRold_rad.2))
      fin_cases k <;> exact h1
    have hcovO_an : ∀ k : Fin 4, AnalyticAt ℂ (fun ε => nineSpinEntries (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j) k) 0 := fun k => by
      have h1 : AnalyticAt ℂ (fun ε => fderiv ℂ (fun y => R_old.lift.graph ε (false, false) y ![u.1, u.2]) x (Pi.single (c1bInvSpin k) 1)) 0 :=
        c1b_comp (c1b_partial_snd_an hfo (Pi.single (c1bInvSpin k) 1)) (analyticAt_id.prod analyticAt_const) rfl
      fin_cases k <;> exact h1
    have hsum : dotProduct (v j) (K.mulVec (v j)) = jetTrunc (N + 1) (fun ε =>
        dotProduct (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j)
          ((R_old.lift.auxMetric ε x)⁻¹.mulVec (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j))) := by
      have h1 : (fun ε => dotProduct (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j)
            ((R_old.lift.auxMetric ε x)⁻¹.mulVec (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j))) =
          fun ε => ∑ r : Fin 4, nineSpinEntries (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j) r *
            ∑ c : Fin 4, (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin c) *
              nineSpinEntries (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j) c := by
        funext ε; unfold dotProduct Matrix.mulVec
        rw [← c1b_sum_invSpin (fun a => nineGraphCovectors (R_old.lift.graph ε (false, false)) x j a *
          dotProduct ((R_old.lift.auxMetric ε x)⁻¹ a) (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j))]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hs : dotProduct ((R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r)) (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j) =
            ∑ c : Fin 4, (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin c) *
              nineSpinEntries (nineGraphCovectors (R_old.lift.graph ε (false, false)) x j) c :=
          (c1b_sum_invSpin (fun b => (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r) b *
            nineGraphCovectors (R_old.lift.graph ε (false, false)) x j b)).symm
        rw [hs]; fin_cases r <;> rfl
      rw [h1, c1b_jt_sum (N + 1) Finset.univ _ fun r _ => (hcovO_an r).fun_mul
        (Finset.analyticAt_fun_sum _ fun c _ => (hAn_auxOi _ _).fun_mul (hcovO_an c))]
      simp only [dotProduct, Matrix.mulVec, K, Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hcov_eq r, c1b_jt_mul (N + 1) (hcovO_an r)
            (Finset.analyticAt_fun_sum _ fun c _ => (hAn_auxOi _ _).fun_mul (hcovO_an c)),
          c1b_jt_sum (N + 1) Finset.univ _ fun c _ => (hAn_auxOi _ _).fun_mul (hcovO_an c)]
      congr 1; refine Finset.sum_congr rfl fun c _ => by
        rw [hcov_eq c, c1b_jt_mul (N + 1) (hAn_auxOi _ _) (hcovO_an c)]
    rw [hsum]
    exact (hSrcOld.2.2.1.2.1 x hxR).2.2 u.1 u.2 (hgrid_mem j).1 (hgrid_mem j).2
  exact ⟨hH_null, hK_null⟩

private theorem c1b_metric_congr [C1bCtx] {N : ℕ}
    (C_big : GenerationStage (N + 1)) (R_old : SourceStageReadout)
    {rPt₀ rPt' rDir₀ η₀ η' : ℝ}
    (hrPt' : 0 < rPt') (hrPt_le : rPt' ≤ rPt₀) (hrDir₀ : 1 < rDir₀)
    (hη₀ : 0 < η₀) (hη' : 0 < η') (_hη'_le : η' ≤ η₀)
    (hRold_rad : rPt₀ ≤ R_old.pointRadius ∧ rDir₀ ≤ R_old.directionRadius)
    (hSrcOld : IsSourceStageReadout C_big R_old)
    (hAnOld : IsAnalyticSourceReadout C_big R_old)
    (hMarkOld : IsSec5ReadoutMarked (N + 1) R_old)
    (hGrHol : JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_big.graph (false, false) u.1 u.2)
      (ball (0 : MPt) rPt₀ ×ˢ ball (0 : K5Dir) rDir₀))
    (hGrFlat : ∀ x ∈ ball (0 : MPt) rPt₀, ∀ q : K5Dir,
      residue (N + 1) (C_big.graph (false, false) x q) = ft2FlatScalar (false, false) x q)
    (hRawOldAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun w : ℂ × MPt => R_old.lift.rawMetric w.1 w.2 a b)
      (ball (0 : ℂ) η₀ ×ˢ ball (0 : MPt) rPt₀))
    (hDenOldAn : AnalyticOnNhd ℂ (fun w : ℂ × MPt => R_old.lift.density w.1 w.2)
      (ball (0 : ℂ) η₀ ×ˢ ball (0 : MPt) rPt₀))
    (hDenFlat : ∀ x ∈ ball (0 : MPt) rPt₀, R_old.lift.density 0 x = 1)
    (hAuxNewAn : ∀ a b : Index, AnalyticOnNhd ℂ
      (fun w : ℂ × MPt => trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) w.1 w.2 a b)
      (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt'))
    (hDetNew : ∀ ε ∈ ball (0 : ℂ) η', ∀ x ∈ ball (0 : MPt) rPt',
      R_old.lift.density ε x ≠ 0 ∧
      (trialNineDirectionSystem (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, x)).det ≠ 0 ∧
      (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, x))).det ≠ 0) :
    let fN := fun e => ft4GraphLift C_big.graph e (false, false)
    let aux_new := trialMetricOfGraph fN
    let g_new := ft5RawOfAux fN R_old.lift.density
    ∀ x ∈ ball (0 : MPt) rPt',
      (∀ a b : Index, jetTrunc (N + 1) (fun ε => aux_new ε x a b) =
        jetTrunc (N + 1) (fun ε => R_old.lift.auxMetric ε x a b)) ∧
      (∀ a b : Index, jetTrunc (N + 1) (fun ε => g_new ε x a b) =
        jetTrunc (N + 1) (fun ε => R_old.lift.rawMetric ε x a b)) ∧
      R_old.lift.rawMetric 0 x = FixedTangent.metric := by
  intro fN aux_new g_new x hx
  have hx0 : x ∈ ball (0 : MPt) rPt₀ := ball_subset_ball hrPt_le hx
  have hxR : x ∈ ball (0 : MPt) R_old.pointRadius := ball_subset_ball (hrPt_le.trans hRold_rad.1) hx
  have hOldSym : ∀ a b : Index, ∀ w ∈ ball (0 : ℂ) η₀ ×ˢ ball (0 : MPt) rPt₀,
      R_old.lift.rawMetric w.1 w.2 a b = R_old.lift.rawMetric w.1 w.2 b a := by
    intro a b
    have hpre : IsPreconnected (ball (0 : ℂ) η₀ ×ˢ ball (0 : MPt) rPt₀) :=
      (convex_ball (0 : ℂ) η₀).isPreconnected.prod (convex_ball (0 : MPt) rPt₀).isPreconnected
    have h0mem : ((0 : ℂ), (0 : MPt)) ∈ ball (0 : ℂ) η₀ ×ˢ ball (0 : MPt) rPt₀ :=
      ⟨mem_ball_self hη₀, mem_ball_self (lt_of_lt_of_le hrPt' hrPt_le)⟩
    exact (hRawOldAn a b).eqOn_of_preconnected_of_eventuallyEq (hRawOldAn b a) hpre h0mem
      (hMarkOld.1.mono fun q hq => hq a b)
  have hslice_x : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
  have hAn_auxN : ∀ a b, AnalyticAt ℂ (fun ε => aux_new ε x a b) 0 := fun a b => by
    have h := c1b_comp (hAuxNewAn a b (0, x) ⟨mem_ball_self hη', hx⟩) hslice_x rfl
    exact h
  have hdetN0 : (aux_new 0 x).det ≠ 0 := by
    have h := (hDetNew 0 (mem_ball_self hη') x hx).2.2
    show (trialUnpack (trialNineDirectionCoefficients fN (0, x)))⁻¹.det ≠ 0
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero h
  have hAn_auxNi : ∀ a b, AnalyticAt ℂ (fun ε => (aux_new ε x)⁻¹ a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun ε : ℂ => aux_new ε x) hAn_auxN hdetN0
  have hAn_d : AnalyticAt ℂ (fun ε => R_old.lift.density ε x) 0 := by
    have h := c1b_comp (hDenOldAn (0, x) ⟨mem_ball_self hη₀, hx0⟩) hslice_x rfl
    exact h
  have hAn_d2 : AnalyticAt ℂ (fun ε => R_old.lift.density ε x ^ 2) 0 :=
    (hAn_d.fun_mul hAn_d).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
  have hd0 : R_old.lift.density 0 x = 1 := hDenFlat x hx0
  have hAn_gN : ∀ a b, AnalyticAt ℂ (fun ε => g_new ε x a b) 0 := fun a b =>
    (hAn_d2.inv (by rw [hd0]; norm_num)).fun_mul (hAn_auxN a b)
  have hAn_auxO : ∀ a b, AnalyticAt ℂ (fun ε => R_old.lift.auxMetric ε x a b) 0 := fun a b => by
    have h := c1b_comp (hAnOld.2.2.1 x hxR a b) hslice_x rfl
    exact h
  have hdetO0 : (R_old.lift.auxMetric 0 x).det ≠ 0 := (hSrcOld.2.2.1.2.1 x hxR).1
  have hAn_auxOi : ∀ a b, AnalyticAt ℂ (fun ε => (R_old.lift.auxMetric ε x)⁻¹ a b) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun ε : ℂ => R_old.lift.auxMetric ε x) hAn_auxO hdetO0
  have hAn_gO : ∀ a b, AnalyticAt ℂ (fun ε => R_old.lift.rawMetric ε x a b) 0 := fun a b => by
    have h := c1b_comp (hRawOldAn a b (0, x) ⟨mem_ball_self hη₀, hx0⟩) hslice_x rfl
    exact h
  let v : Fin 9 → Fin 4 → JetAlgebra (N + 1) := fun j k =>
    jetTrunc (N + 1) (fun ε => nineSpinEntries (nineGraphCovectors (fN ε) x j) k)
  let σ : JetAlgebra (N + 1) := jetTrunc (N + 1) (fun ε => R_old.lift.density ε x)
  let H : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) :=
    Matrix.of fun r c => jetTrunc (N + 1) (fun ε => (aux_new ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin c))
  let K : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) :=
    Matrix.of fun r c => jetTrunc (N + 1) (fun ε => (R_old.lift.auxMetric ε x)⁻¹ (c1bInvSpin r) (c1bInvSpin c))
  let gM : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) :=
    Matrix.of fun r c => jetTrunc (N + 1) (fun ε => g_new ε x (c1bInvSpin r) (c1bInvSpin c))
  let hM : Matrix (Fin 4) (Fin 4) (JetAlgebra (N + 1)) :=
    Matrix.of fun r c => jetTrunc (N + 1) (fun ε => R_old.lift.rawMetric ε x (c1bInvSpin r) (c1bInvSpin c))
  have hv_det : (nineDirectionSystem (fun j k => residue (N + 1) (v j k))).det ≠ 0 := by
    have h := (hDetNew 0 (mem_ball_self hη') x hx).2.1
    have heq : (fun j k => residue (N + 1) (v j k)) = fun j => nineSpinEntries (nineGraphCovectors (fN 0) x j) := by
      funext j k; exact c1b_residue_jetTrunc (N + 1) _
    rwa [heq]
  have hσ_res : residue (N + 1) σ ≠ 0 := by rw [c1b_residue_jetTrunc, hd0]; exact one_ne_zero
  obtain ⟨hH_sym, hK_sym, hH_tr, hK_tr, hAuxN_inv_mul, hAuxO_inv_mul⟩ :=
    c1b_metric_congr_sym_tr C_big R_old hη₀ hη' hx hx0 hxR hSrcOld hOldSym hDetNew
      hAn_auxNi hAn_d hAn_gN hAn_auxO hdetO0 hAn_auxOi hAn_gO
  obtain ⟨hH_null, hK_null⟩ :=
    c1b_metric_congr_null C_big R_old hrDir₀ hη' hRold_rad hx hx0 hxR hSrcOld hAnOld hGrHol hDetNew
      hAn_auxNi hAn_auxOi
  obtain ⟨_, hgh⟩ := hNine v hv_det σ hσ_res H K gM hM hH_sym hK_sym hH_tr hK_tr hH_null hK_null hAuxN_inv_mul hAuxO_inv_mul
  have hg_eq : ∀ a b : Index, jetTrunc (N + 1) (fun ε => g_new ε x a b) =
      jetTrunc (N + 1) (fun ε => R_old.lift.rawMetric ε x a b) := fun a b => by
    have h1 := congrFun (congrFun hgh (trialMetricSpinIndex a)) (trialMetricSpinIndex b)
    have hspin : ∀ u : Index, c1bInvSpin (trialMetricSpinIndex u) = u := fun ⟨u1, u2⟩ => by
      fin_cases u1 <;> fin_cases u2 <;> rfl
    simpa only [gM, hM, Matrix.of_apply, hspin] using h1
  have haux_eq : ∀ a b : Index, jetTrunc (N + 1) (fun ε => aux_new ε x a b) =
      jetTrunc (N + 1) (fun ε => R_old.lift.auxMetric ε x a b) := fun a b => by
    have hN : jetTrunc (N + 1) (fun ε => aux_new ε x a b) =
        jetTrunc (N + 1) (fun ε => R_old.lift.density ε x ^ 2 * g_new ε x a b) := by
      refine c1b_jt_congr (N + 1) ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη')] with ε hε
      change aux_new ε x a b = R_old.lift.density ε x ^ 2 * ((R_old.lift.density ε x ^ 2)⁻¹ * aux_new ε x a b)
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (hDetNew ε hε x hx).1), one_mul]
    rw [hN, (hSrcOld.2.2.1.2.2.2.1 x hxR).2 a b,
        c1b_jt_mul (N + 1) hAn_d2 (hAn_gN a b),
        c1b_jt_mul (N + 1) hAn_d2 (hAn_gO a b), hg_eq a b]
  have hgN0 : g_new 0 x = FixedTangent.metric := by
    unfold g_new ft5RawOfAux
    rw [hd0, one_pow, inv_one, one_smul]
    exact c1b_trialMetric_zero_eq hx0 (fun y hy q => (c1b_jetLift_zero (N + 1) _).trans (hGrFlat y hy q))
      (hDetNew 0 (mem_ball_self hη') x hx).2.1
  have hgO0 : R_old.lift.rawMetric 0 x = FixedTangent.metric := by
    ext a b
    have h1 := congrArg (residue (N + 1)) (hg_eq a b)
    rw [c1b_residue_jetTrunc, c1b_residue_jetTrunc, hgN0] at h1
    exact h1.symm
  exact ⟨haux_eq, hg_eq, hgO0⟩

private theorem c1b_curv_and_records [C1bCtx] {N : ℕ} (Λ : ℂ) (a_in : OriginalInputRep)
    (C_big : GenerationStage (N + 1)) (R_old : SourceStageReadout)
    {rPt' η₀ η' : ℝ}
    (hrPt' : 0 < rPt') (hη₀ : 0 < η₀) (hη' : 0 < η')
    (hRold_pt : rPt' ≤ R_old.pointRadius)
    (hCorrOld : IsCorrectedSourceStage Λ a_in C_big R_old)
    (hMarkOld : IsSec5ReadoutMarked (N + 1) R_old)
    (hRawOldAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun w : ℂ × MPt => R_old.lift.rawMetric w.1 w.2 a b)
      (ball (0 : ℂ) η₀ ×ˢ ball (0 : MPt) rPt'))
    (g_new : ℂ → MetricField)
    (hRawNewAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun w : ℂ × MPt => g_new w.1 w.2 a b)
      (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt'))
    (hRawNewSym : ∀ ε x a b, g_new ε x a b = g_new ε x b a)
    (hCong : ∀ x ∈ ball (0 : MPt) rPt',
      (∀ a b : Index, jetTrunc (N + 1) (fun ε => g_new ε x a b) =
        jetTrunc (N + 1) (fun ε => R_old.lift.rawMetric ε x a b)) ∧
      R_old.lift.rawMetric 0 x = FixedTangent.metric) :
    (∀ x ∈ ball (0 : MPt) rPt', ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (g_new ε) x b c) =
        jetTrunc (N + 1) (fun ε => (ε * Λ) * g_new ε x b c)) ∧
    (∀ r a₁ j : ℕ,
      jetTrunc (N + 1) (fun ε => residuePlusComp r (germPlusRecord (ε * Λ) (g_new ε) r) a₁ j) =
        parameter (N + 1) * algebraMap ℂ _ (residuePlusComp r (generationPlus a_in r) a₁ j) ∧
      jetTrunc (N + 1) (fun ε => residueMinusComp r (germMinusRecord (ε * Λ) (g_new ε) r) a₁ j) =
        parameter (N + 1) * algebraMap ℂ _ (residueMinusComp r (generationMinus a_in r) a₁ j)) ∧
    ((∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index, g_new q.1 q.2 a₁ b₁ = g_new q.1 q.2 b₁ a₁) ∧
      ∀ a₁ b₁ : Index, jetTrunc (N + 1) (fun ε => g_new ε 0 a₁ b₁) = metricOver (JetAlgebra (N + 1)) a₁ b₁) := by
  have hOldAn0 : ∀ x ∈ ball (0 : MPt) rPt', ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => R_old.lift.rawMetric p.1 p.2 a b) (0, x) :=
    fun x hx a b => hRawOldAn a b (0, x) ⟨mem_ball_self hη₀, hx⟩
  have hNewAn0 : ∀ x ∈ ball (0 : MPt) rPt', ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g_new p.1 p.2 a b) (0, x) :=
    fun x hx a b => hRawNewAn a b (0, x) ⟨mem_ball_self hη', hx⟩
  have hShift := hLC.1 isOpen_ball hOldAn0 hNewAn0 (fun x hx => (hCong x hx).2) (fun x hx => (hCong x hx).1)
  refine ⟨fun x hx b c => ?_, fun r a₁ j => ?_, ⟨Filter.Eventually.of_forall fun q a₁ b₁ => hRawNewSym q.1 q.2 a₁ b₁,
    fun a₁ b₁ => ((hCong 0 (mem_ball_self hrPt')).1 a₁ b₁).trans (hMarkOld.2 a₁ b₁)⟩⟩
  · have hεΛ : AnalyticAt ℂ (fun ε => ε * Λ) 0 := analyticAt_id.fun_mul analyticAt_const
    have hO : AnalyticAt ℂ (fun ε => R_old.lift.rawMetric ε x b c) 0 :=
      (hOldAn0 x hx b c).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hN : AnalyticAt ℂ (fun ε => g_new ε x b c) 0 :=
      (hNewAn0 x hx b c).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    rw [(hShift.2.2.1 x hx b c).1, hCorrOld.2.2.2.2.2.1 x (ball_subset_ball hRold_pt hx) b c,
        hJC.1.2.2.2.2.2.2.1 (N + 1) hεΛ hO,
        hJC.1.2.2.2.2.2.2.1 (N + 1) hεΛ hN,
        (hCong x hx).1 b c]
  · have hdiff_an : ∀ a b, AnalyticAt ℂ (fun y : MPt => ampTaylorCoeff (fun ε => g_new ε y a b - R_old.lift.rawMetric ε y a b) (N + 2)) 0 :=
      fun a b => hShift.1 0 (mem_ball_self hrPt') a b
    let h_poly : D5Tensor := fun a b => appendixCSpatialHomogeneous (r + 2) (taylor _ (hdiff_an a b))
    have hpoly_ev : ∀ a b x, MvPolynomial.eval x (h_poly a b) =
        ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => g_new ε (t • x) a b - R_old.lift.rawMetric ε (t • x) a b) (N + 2)) (r + 2) :=
      fun a b x => hRad _ (hdiff_an a b) (r + 2) x
    have hRec := hLC.2.2.2.2.2.1 isOpen_ball (mem_ball_self hrPt') hOldAn0 hNewAn0
      (fun x hx => (hCong x hx).2) (fun x hx => (hCong x hx).1)
      (fun ε => ε * Λ) (fun ε => ε * Λ) r h_poly hpoly_ev a₁ j
    exact ⟨hRec.1.1.trans (hCorrOld.2.2.2.2.2.2 r a₁ j).1, hRec.2.1.trans (hCorrOld.2.2.2.2.2.2 r a₁ j).2⟩


/-! ### Part 4: Joint `(ε, w, t)` ray & 5D optical fundamental ODE, null-geodesic law, and stage `N + 1` canonical readout -/

private def c1bOptInit : Fin 5 → ℂ := ![1, 0, 0, 1, 0]

private def c1bOptField (L : RawSourceOpticalLift) (i : K5Chart) (q : ℂ × P9Pt)
    (u : Fin 5 → ℂ) : Fin 5 → ℂ :=
  let κ := ft14LightStageOptPot L q.1 i q.2 (u 4)
  ![u 4 * κ * (u 0 + u 4 * u 2),
    u 4 * κ * (u 1 + u 4 * u 3),
    -(κ * (u 0 + u 4 * u 2)),
    -(κ * (u 1 + u 4 * u 3)),
    1]

private def c1bOptFund (L : RawSourceOpticalLift) (ρ₀ : ℝ) (ε : ℂ) (i : K5Chart)
    (t : ℂ) (w : P9Pt) : P57Matrix ℂ :=
  let u := ft11Sel (c1bOptField L i (ε, w)) c1bOptInit ρ₀ t
  !![u 0 + t * u 2, u 1 + t * u 3; u 2, u 3]

private theorem c1b_optField_zero_norm : ‖(![0, 0, 0, 0, 1] : Fin 5 → ℂ)‖ = 1 := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun m => by fin_cases m <;> simp
  · have h := norm_le_pi_norm (![0, 0, 0, 0, 1] : Fin 5 → ℂ) 4
    simpa using h

private theorem c1b_rayBuildHyp [C1bCtx] {N : ℕ} (C : GenerationStage (N + 1))
    (auxMetric : ℂ → MetricField) {rPt rDir ρ₀ η : ℝ}
    (hrDir : 1 < rDir) (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C.graph i u.1 u.2)
      (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir))
    (hGrFlat : ∀ i, ∀ y ∈ ball (0 : MPt) rPt, ∀ q : K5Dir,
      residue (N + 1) (C.graph i y q) = ft2FlatScalar i y q)
    (hEik : ∀ i, ∀ y ∈ ball (0 : MPt) rPt, ∀ q ∈ ball (0 : K5Dir) rDir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun u : MPt × K5Dir => ft4GraphLift C.graph ε i u.1 u.2) (auxMetric ε y)⁻¹ y q) = 0)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun q : ℂ × MPt => auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt))
    (hAuxDet : ∀ q ∈ ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt, (auxMetric q.1 q.2).det ≠ 0)
    (hAuxSym : ∀ q ∈ ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt, (auxMetric q.1 q.2)ᵀ = auxMetric q.1 q.2)
    (hAuxFlat : ∀ y ∈ ball (0 : MPt) rPt, auxMetric 0 y = FixedTangent.metric)
    (i : K5Chart) (z : P9Pt) (hz2 : ‖z 2‖ < rDir) (hz4 : ‖z 4‖ < rDir)
    (hfit : ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖ < rPt) :
    FT14RayBuildHyp (N + 1) i auxMetric (fun e => ft4GraphLift C.graph e i) z (2 * ρ₀) := by
  let B : ℝ := ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖
  have hB0 : 0 ≤ B := add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
  let r : ℝ := (B + rPt) / 2
  let r0 : ℝ := (r + rPt) / 2
  have hBr : B < r := by dsimp only [r, B]; linarith
  have hrr0 : r < r0 := by dsimp only [r0, r, B]; linarith
  have hr0_lt : r0 < rPt := by dsimp only [r0, r, B]; linarith
  have hq_lt : ‖(![z 2, z 4] : K5Dir)‖ < rDir :=
    (pi_norm_lt_iff (by linarith)).2 fun m => by fin_cases m <;> assumption
  let sθ : ℝ := rDir - ‖(![z 2, z 4] : K5Dir)‖
  have hsθ : 0 < sθ := by linarith
  have hsθ_sub : ball (![z 2, z 4] : K5Dir) sθ ⊆ ball (0 : K5Dir) rDir := fun q hq => by
    rw [mem_ball_zero_iff]
    have h1 : ‖q - ![z 2, z 4]‖ < sθ := by simpa only [mem_ball, dist_eq_norm] using hq
    calc ‖q‖ = ‖(q - ![z 2, z 4]) + ![z 2, z 4]‖ := by congr 1; abel
      _ ≤ ‖q - ![z 2, z 4]‖ + ‖(![z 2, z 4] : K5Dir)‖ := norm_add_le _ _
      _ < rDir := by linarith
  refine ⟨0, η, r0, r, sθ, hη, hrr0, by linarith, hsθ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (c1b_polyLift_diffOn (isOpen_ball.prod isOpen_ball) (fun u : MPt × K5Dir => C.graph i u.1 u.2) (hGrHol i)).mono
      (Set.prod_mono (Set.subset_univ _) (Set.prod_mono (ball_subset_ball hr0_lt.le) hsθ_sub))
  · exact fun a b => (hAuxAn a b).differentiableOn.mono (Set.prod_mono subset_rfl (ball_subset_ball hr0_lt.le))
  · exact fun q hq => hAuxDet q ⟨hq.1, ball_subset_ball hr0_lt.le hq.2⟩
  · exact fun q hq => hAuxSym q ⟨hq.1, ball_subset_ball hr0_lt.le hq.2⟩
  · exact fun y hy => hAuxFlat y (ball_subset_ball hr0_lt.le hy)
  · intro y hy q; show jetLift (N + 1) (C.graph i y q) 0 = ft2FlatScalar i y q
    rw [c1b_jetLift_zero, hGrFlat i y (ball_subset_ball hr0_lt.le hy) q]
  · rw [hTZ.2.2.2.1, sub_zero]; exact hBr
  · intro y hy q hq
    rw [hJC.1.2.2.2.1 (N + 1)]
    exact hEik i y (ball_subset_ball hr0_lt.le hy) q (hsθ_sub hq)

private theorem c1b_rayStartHyp [C1bCtx] {N : ℕ} (C : GenerationStage (N + 1))
    (L : RawSourceOpticalLift) (auxMetric : ℂ → MetricField) {rPt rDir ρ₀ η : ℝ}
    (hrDir : 1 < rDir) (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (hLgraph : L.graph = ft4GraphLift C.graph) (hLaux : L.auxMetric = auxMetric)
    (hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C.graph i u.1 u.2)
      (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir))
    (hGrFlat : ∀ i, ∀ y ∈ ball (0 : MPt) rPt, ∀ q : K5Dir,
      residue (N + 1) (C.graph i y q) = ft2FlatScalar i y q)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun q : ℂ × MPt => auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt))
    (hAuxDet : ∀ q ∈ ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt, (auxMetric q.1 q.2).det ≠ 0)
    (hAuxFlat : ∀ y ∈ ball (0 : MPt) rPt, auxMetric 0 y = FixedTangent.metric)
    (i : K5Chart) (z : P9Pt) (hz2 : ‖z 2‖ < rDir) (hz4 : ‖z 4‖ < rDir)
    (hfit : ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖ < rPt) :
    FT14RayStartHyp L i (fun _ => 2 * ρ₀) z := by
  let B : ℝ := ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖
  have hB0 : 0 ≤ B := add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
  let r : ℝ := (B + rPt) / 2
  let r0 : ℝ := (r + rPt) / 2
  have hBr : B < r := by dsimp only [r, B]; linarith
  have hrr0 : r < r0 := by dsimp only [r0, r, B]; linarith
  have hr0_lt : r0 < rPt := by dsimp only [r0, r, B]; linarith
  have hrPt0 : 0 < rPt := by linarith
  have hq_lt : ‖(![z 2, z 4] : K5Dir)‖ < rDir :=
    (pi_norm_lt_iff (by linarith)).2 fun m => by fin_cases m <;> assumption
  let R0 : ℝ := min η (rDir - ‖(![z 2, z 4] : K5Dir)‖)
  have hR0 : 0 < R0 := lt_min hη (by linarith)
  have hR0_le : R0 ≤ η := min_le_left _ _
  have hvel0 : ft11RayField L i (0, z) 0 = ft2RayDir i z := by
    unfold ft11RayField ft9RayFieldOf; dsimp only; rw [hLaux, hLgraph, hAuxFlat 0 (mem_ball_self hrPt0)]
    have hxq : (fun y' => ft4GraphLift C.graph 0 i y' ![z 2, z 4]) =ᶠ[𝓝 (0 : MPt)]
        fun y' => ft2FlatScalar i y' ![z 2, z 4] := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrPt0)] with y' hy'
      show jetLift (N + 1) (C.graph i y' ![z 2, z 4]) 0 = _
      rw [c1b_jetLift_zero, hGrFlat i y' hy']
    have hfd : (fun j : Index => fderiv ℂ (fun y' => ft4GraphLift C.graph 0 i y' ![z 2, z 4]) 0 (Pi.single j 1)) =
        fun j : Index => ft2FlatScalar i (Pi.single j 1) ![z 2, z 4] := by
      funext j; rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hxq, c1b_fderiv_flat]; simp [ft2ScalarCLM, ft2FlatScalar]
    rw [hfd]; exact c1b_vel_eq_ft2RayDir i z
  refine ⟨0, FixedTangent.metric, R0, r0, r, 2 * ρ₀, 2 * ρ₀, hR0, hrr0, by linarith,
    ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  · rw [hLgraph]
    have hdir_diff : Differentiable ℂ (fun p : (ℂ × P9Pt) × MPt => (![p.1.2 2, p.1.2 4] : K5Dir)) :=
      differentiable_pi.2 fun m => by
        fin_cases m
        · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).comp
            ((ContinuousLinearMap.snd ℂ ℂ P9Pt).comp (ContinuousLinearMap.fst ℂ (ℂ × P9Pt) MPt))).differentiable
        · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).comp
            ((ContinuousLinearMap.snd ℂ ℂ P9Pt).comp (ContinuousLinearMap.fst ℂ (ℂ × P9Pt) MPt))).differentiable
    have hmap : DifferentiableOn ℂ (fun p : (ℂ × P9Pt) × MPt => ((p.1.1, (p.2, (![p.1.2 2, p.1.2 4] : K5Dir))) : ℂ × MPt × K5Dir))
        ((ball (0 : ℂ) R0 ×ˢ ball z R0) ×ˢ ball (0 : MPt) r0) :=
      ((((ContinuousLinearMap.fst ℂ ℂ P9Pt).comp (ContinuousLinearMap.fst ℂ (ℂ × P9Pt) MPt)).differentiable).prodMk ((ContinuousLinearMap.snd ℂ (ℂ × P9Pt) MPt).differentiable.prodMk hdir_diff)).differentiableOn
    have hmaps : Set.MapsTo (fun p : (ℂ × P9Pt) × MPt => ((p.1.1, (p.2, (![p.1.2 2, p.1.2 4] : K5Dir))) : ℂ × MPt × K5Dir))
        ((ball (0 : ℂ) R0 ×ˢ ball z R0) ×ˢ ball (0 : MPt) r0)
        (Set.univ ×ˢ (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir)) := fun p hp => by
      refine Set.mk_mem_prod (Set.mem_univ _) (Set.mk_mem_prod (ball_subset_ball hr0_lt.le hp.2) ?_)
      rw [mem_ball_zero_iff]
      have hw : ‖p.1.2 - z‖ < R0 := by simpa only [mem_ball, dist_eq_norm] using hp.1.2
      have hdiff_le : ‖(![p.1.2 2, p.1.2 4] : K5Dir) - ![z 2, z 4]‖ ≤ ‖p.1.2 - z‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => by
          fin_cases m <;> [exact norm_le_pi_norm (p.1.2 - z) 2; exact norm_le_pi_norm (p.1.2 - z) 4]
      have hR0_dir : R0 ≤ rDir - ‖(![z 2, z 4] : K5Dir)‖ := min_le_right _ _
      calc ‖(![p.1.2 2, p.1.2 4] : K5Dir)‖ = ‖((![p.1.2 2, p.1.2 4] : K5Dir) - ![z 2, z 4]) + ![z 2, z 4]‖ := by congr 1; abel
        _ ≤ ‖(![p.1.2 2, p.1.2 4] : K5Dir) - ![z 2, z 4]‖ + ‖(![z 2, z 4] : K5Dir)‖ := norm_add_le _ _
        _ < rDir := by linarith
    exact (c1b_polyLift_diffOn (isOpen_ball.prod isOpen_ball) (fun u : MPt × K5Dir => C.graph i u.1 u.2) (hGrHol i)).comp hmap hmaps
  · exact fun a b => by rw [hLaux]; exact (hAuxAn a b).differentiableOn.mono (Set.prod_mono (ball_subset_ball hR0_le) (ball_subset_ball hr0_lt.le))
  · exact fun q hq => by rw [hLaux]; exact hAuxDet q ⟨ball_subset_ball hR0_le hq.1, ball_subset_ball hr0_lt.le hq.2⟩
  · exact fun y hy => by rw [hLaux]; exact hAuxFlat y (ball_subset_ball hr0_lt.le hy)
  · intro y hy q; rw [hLgraph]; show jetLift (N + 1) (C.graph i y q) 0 = ft2FlatScalar i y q
    rw [c1b_jetLift_zero, hGrFlat i y (ball_subset_ball hr0_lt.le hy) q]
  · rw [hTZ.2.2.2.1, hvel0, sub_zero]; exact hBr

/-- Joint `(ε, w, t)` analyticity of `ft14AbstractRayFn` on `(ball 0 R₁ ×ˢ ball w₀ R₁) ×ˢ ball 0 (2 * ρ₀)`
with uniform spatial containment `X q t ∈ ball 0 rPt` and flat-limit formula `X (0, w₀) t = ft2RayPoint i w₀ t`. -/
private theorem c1b_ray_joint_an [C1bCtx] {N : ℕ} (C : GenerationStage (N + 1))
    (L0 : RawSourceOpticalLift) (auxMetric : ℂ → MetricField) {rPt rDir ρ₀ η : ℝ}
    (hrDir : 1 < rDir) (hρ₀ : 0 < ρ₀) (hη : 0 < η)
    (hLgraph : L0.graph = ft4GraphLift C.graph) (hLaux : L0.auxMetric = auxMetric)
    (hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C.graph i u.1 u.2)
      (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir))
    (hGrFlat : ∀ i, ∀ y ∈ ball (0 : MPt) rPt, ∀ q : K5Dir,
      residue (N + 1) (C.graph i y q) = ft2FlatScalar i y q)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun q : ℂ × MPt => auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt))
    (hAuxDet : ∀ q ∈ ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt, (auxMetric q.1 q.2).det ≠ 0)
    (hAuxFlat : ∀ y ∈ ball (0 : MPt) rPt, auxMetric 0 y = FixedTangent.metric)
    (i : K5Chart) (w₀ : P9Pt) (hw2 : ‖w₀ 2‖ < rDir) (hw4 : ‖w₀ 4‖ < rDir)
    (hfit : ‖ft2RayBase i w₀‖ + (2 * ρ₀) * ‖ft2RayDir i w₀‖ < rPt) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ η ∧
      ∃ X : ℂ × P9Pt → ℂ → MPt,
        AnalyticOnNhd ℂ (fun p : (ℂ × P9Pt) × ℂ => X p.1 p.2)
          ((ball (0 : ℂ) R₁ ×ˢ ball w₀ R₁) ×ˢ ball (0 : ℂ) (2 * ρ₀)) ∧
        (∀ q ∈ ball (0 : ℂ) R₁ ×ˢ ball w₀ R₁, ∀ t ∈ ball (0 : ℂ) (2 * ρ₀),
          X q t ∈ ball (0 : MPt) rPt ∧
          ft14AbstractRayFn L0 (fun _ _ => ρ₀) q.1 i q.2 t = X q t) ∧
        (∀ t ∈ ball (0 : ℂ) (2 * ρ₀), X (0, w₀) t = ft2RayPoint i w₀ t) := by
  let B : ℝ := ‖ft2RayBase i w₀‖ + (2 * ρ₀) * ‖ft2RayDir i w₀‖
  have hB0 : 0 ≤ B := add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
  let r : ℝ := (B + rPt) / 2
  let r0 : ℝ := (r + rPt) / 2
  have hBr : B < r := by dsimp only [r, B]; linarith
  have hrr0 : r < r0 := by dsimp only [r0, r, B]; linarith
  have hr0_lt : r0 < rPt := by dsimp only [r0, r, B]; linarith
  have hrPt0 : 0 < rPt := by linarith
  have hbase_mem : ft14FlatBase i w₀ ∈ ball (0 : MPt) rPt := by
    rw [hTZ.2.2.2.1, mem_ball_zero_iff]
    have hnn : 0 ≤ (2 * ρ₀) * ‖ft2RayDir i w₀‖ := mul_nonneg (by positivity) (norm_nonneg _)
    linarith
  have hq_lt : ‖(![w₀ 2, w₀ 4] : K5Dir)‖ < rDir :=
    (pi_norm_lt_iff (by linarith)).2 fun m => by fin_cases m <;> assumption
  have hG_an0 : AnalyticAt ℂ (fun p : ℂ × MPt × K5Dir => L0.graph p.1 i p.2.1 p.2.2) (0, ft14FlatBase i w₀, ![w₀ 2, w₀ 4]) := by
    rw [hLgraph]
    exact c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball) (fun u : MPt × K5Dir => C.graph i u.1 u.2)
      (hGrHol i) 0 ⟨hbase_mem, mem_ball_zero_iff.2 hq_lt⟩
  have hG_fl0 : ∀ᶠ x in 𝓝 (ft14FlatBase i w₀), ∀ q : K5Dir, L0.graph 0 i x q = ft2FlatScalar i x q := by
    filter_upwards [isOpen_ball.mem_nhds hbase_mem] with x hx q
    rw [hLgraph]; show jetLift (N + 1) (C.graph i x q) 0 = _
    rw [c1b_jetLift_zero, hGrFlat i x hx q]
  obtain ⟨hinit0, hinit_an, _, _⟩ := hTZ.1 (fun e => L0.graph e i) i w₀ hG_an0 hG_fl0
  obtain ⟨R_init, hR_init, hinit_ev⟩ := Metric.eventually_nhds_iff_ball.mp hinit_an.eventually_analyticAt
  let R0 : ℝ := min R_init (min η (rDir - ‖(![w₀ 2, w₀ 4] : K5Dir)‖))
  have hR0 : 0 < R0 := lt_min hR_init (lt_min hη (by linarith))
  have hR0_init : R0 ≤ R_init := min_le_left _ _
  have hR0_η : R0 ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hR0_dir : R0 ≤ rDir - ‖(![w₀ 2, w₀ 4] : K5Dir)‖ := (min_le_right _ _).trans (min_le_right _ _)
  have hx0_diff : DifferentiableOn ℂ (fun q : ℂ × P9Pt => ft14InitPoint (L0.graph q.1 i) i q.2)
      (ball (0 : ℂ) R0 ×ˢ ball w₀ R0) := fun q hq => by
    have hq_in : q ∈ ball ((0 : ℂ), w₀) R_init := by
      rw [mem_ball, dist_eq_norm, Prod.norm_def]
      exact max_lt ((by simpa only [mem_ball, dist_eq_norm] using hq.1 : ‖q.1 - 0‖ < R0).trans_le hR0_init)
        ((by simpa only [mem_ball, dist_eq_norm] using hq.2 : ‖q.2 - w₀‖ < R0).trans_le hR0_init)
    exact (hinit_ev q hq_in).differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ (fun p : (ℂ × P9Pt) × MPt => L0.graph p.1.1 i p.2 ![p.1.2 2, p.1.2 4])
      ((ball (0 : ℂ) R0 ×ˢ ball w₀ R0) ×ˢ ball (0 : MPt) r0) := by
    rw [hLgraph]
    have hdir_diff : Differentiable ℂ (fun p : (ℂ × P9Pt) × MPt => (![p.1.2 2, p.1.2 4] : K5Dir)) :=
      differentiable_pi.2 fun m => by
        fin_cases m
        · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).comp
            ((ContinuousLinearMap.snd ℂ ℂ P9Pt).comp (ContinuousLinearMap.fst ℂ (ℂ × P9Pt) MPt))).differentiable
        · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).comp
            ((ContinuousLinearMap.snd ℂ ℂ P9Pt).comp (ContinuousLinearMap.fst ℂ (ℂ × P9Pt) MPt))).differentiable
    have hmap : DifferentiableOn ℂ (fun p : (ℂ × P9Pt) × MPt => ((p.1.1, (p.2, (![p.1.2 2, p.1.2 4] : K5Dir))) : ℂ × MPt × K5Dir))
        ((ball (0 : ℂ) R0 ×ˢ ball w₀ R0) ×ˢ ball (0 : MPt) r0) :=
      ((((ContinuousLinearMap.fst ℂ ℂ P9Pt).comp (ContinuousLinearMap.fst ℂ (ℂ × P9Pt) MPt)).differentiable).prodMk ((ContinuousLinearMap.snd ℂ (ℂ × P9Pt) MPt).differentiable.prodMk hdir_diff)).differentiableOn
    have hmaps : Set.MapsTo (fun p : (ℂ × P9Pt) × MPt => ((p.1.1, (p.2, (![p.1.2 2, p.1.2 4] : K5Dir))) : ℂ × MPt × K5Dir))
        ((ball (0 : ℂ) R0 ×ˢ ball w₀ R0) ×ˢ ball (0 : MPt) r0)
        (Set.univ ×ˢ (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir)) := fun p hp => by
      refine Set.mk_mem_prod (Set.mem_univ _) (Set.mk_mem_prod (ball_subset_ball hr0_lt.le hp.2) ?_)
      rw [mem_ball_zero_iff]
      have hw : ‖p.1.2 - w₀‖ < R0 := by simpa only [mem_ball, dist_eq_norm] using hp.1.2
      have hdiff_le : ‖(![p.1.2 2, p.1.2 4] : K5Dir) - ![w₀ 2, w₀ 4]‖ ≤ ‖p.1.2 - w₀‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => by
          fin_cases m <;> [exact norm_le_pi_norm (p.1.2 - w₀) 2; exact norm_le_pi_norm (p.1.2 - w₀) 4]
      calc ‖(![p.1.2 2, p.1.2 4] : K5Dir)‖ = ‖((![p.1.2 2, p.1.2 4] : K5Dir) - ![w₀ 2, w₀ 4]) + ![w₀ 2, w₀ 4]‖ := by congr 1; abel
        _ ≤ ‖(![p.1.2 2, p.1.2 4] : K5Dir) - ![w₀ 2, w₀ 4]‖ + ‖(![w₀ 2, w₀ 4] : K5Dir)‖ := norm_add_le _ _
        _ < rDir := by linarith
    exact (c1b_polyLift_diffOn (isOpen_ball.prod isOpen_ball) (fun u : MPt × K5Dir => C.graph i u.1 u.2) (hGrHol i)).comp hmap hmaps
  have hRF_diff : DifferentiableOn ℂ (fun q : (ℂ × P9Pt) × MPt => ft11RayField L0 i q.1 q.2)
      ((ball (0 : ℂ) R0 ×ˢ ball w₀ R0) ×ˢ ball (0 : MPt) r0) :=
    hCore.2.2.2.2.2 L0 i w₀ 0 hG_diff
      (fun a b => by rw [hLaux]; exact (hAuxAn a b).differentiableOn.mono (Set.prod_mono (ball_subset_ball hR0_η) (ball_subset_ball hr0_lt.le)))
      (fun q hq => by rw [hLaux]; exact hAuxDet q ⟨ball_subset_ball hR0_η hq.1, ball_subset_ball hr0_lt.le hq.2⟩)
  have hRF_zero : ∀ w : P9Pt, ∀ y ∈ ball (0 : MPt) r0, ft11RayField L0 i (0, w) y = ft2RayDir i w := fun w y hy => by
    unfold ft11RayField ft9RayFieldOf; dsimp only
    rw [hLaux, hAuxFlat y (ball_subset_ball hr0_lt.le hy), hLgraph]
    have hxq : (fun y' => ft4GraphLift C.graph 0 i y' ![w 2, w 4]) =ᶠ[𝓝 y] fun y' => ft2FlatScalar i y' ![w 2, w 4] := by
      filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball hr0_lt.le hy)] with y' hy'
      show jetLift (N + 1) (C.graph i y' ![w 2, w 4]) 0 = _
      rw [c1b_jetLift_zero, hGrFlat i y' hy']
    have hfd : (fun j : Index => fderiv ℂ (fun y' => ft4GraphLift C.graph 0 i y' ![w 2, w 4]) y (Pi.single j 1)) =
        fun j : Index => ft2FlatScalar i (Pi.single j 1) ![w 2, w 4] := by
      funext j; rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hxq, c1b_fderiv_flat]; simp [ft2ScalarCLM, ft2FlatScalar]
    rw [hfd]; exact c1b_vel_eq_ft2RayDir i w
  have hRF_const0 : ∀ w ∈ ball w₀ R0, ∀ y ∈ ball (0 : MPt) r0, ft11RayField L0 i (0, w) y = ft11RayField L0 i (0, w) 0 :=
    fun w _ y hy => (hRF_zero w y hy).trans (hRF_zero w 0 (mem_ball_self (by linarith))).symm
  have hbound : ‖ft14InitPoint (L0.graph 0 i) i w₀ - 0‖ + (2 * ρ₀) * ‖ft11RayField L0 i (0, w₀) 0‖ < r := by
    rw [hinit0, hTZ.2.2.2.1, sub_zero, hRF_zero w₀ 0 (mem_ball_self (by linarith))]; exact hBr
  obtain ⟨R₁, hR₁, hR₁_le, X, hX_an, hX_spec⟩ :=
    hCore.2.2.1 (ft11RayField L0 i) (fun q => ft14InitPoint (L0.graph q.1 i) i q.2) (fun _ => 2 * ρ₀) 0 w₀
      hR0 hrr0 (by positivity) hRF_diff hRF_const0 hx0_diff hbound (fun _ _ => le_rfl)
  refine ⟨R₁, hR₁, hR₁_le.trans hR0_η, X, hX_an, fun q hq t ht => ?_, fun t ht => ?_⟩
  · have hs := (hX_spec q hq).2 t ht
    exact ⟨ball_subset_ball (hrr0.le.trans hr0_lt.le) hs.2.1, (hs.2.2 ht)⟩
  · have hq0 : ((0 : ℂ), w₀) ∈ ball (0 : ℂ) R₁ ×ˢ ball w₀ R₁ := ⟨mem_ball_self hR₁, mem_ball_self hR₁⟩
    have hG_diff0 : DifferentiableOn ℂ (ft11RayField L0 i (0, w₀)) (ball (0 : MPt) r0) :=
      c1b_diffOn_snd hRF_diff ⟨mem_ball_self hR0, mem_ball_self hR0⟩
    refine hCore.1 (ft11RayField L0 i (0, w₀)) isOpen_ball hG_diff0 (X (0, w₀)) (ft2RayPoint i w₀)
      (fun s hs => ⟨((hX_spec _ hq0).2 s hs).1, ball_subset_ball hrr0.le ((hX_spec _ hq0).2 s hs).2.1⟩)
      (fun s hs => ?_) ?_ t ht
    · have hmem : ft2RayPoint i w₀ s ∈ ball (0 : MPt) r0 := by
        rw [mem_ball_zero_iff]
        calc ‖ft2RayBase i w₀ + s • ft2RayDir i w₀‖
            ≤ ‖ft2RayBase i w₀‖ + ‖s‖ * ‖ft2RayDir i w₀‖ := by rw [← norm_smul]; exact norm_add_le _ _
          _ ≤ ‖ft2RayBase i w₀‖ + (2 * ρ₀) * ‖ft2RayDir i w₀‖ := by
                have hsn : ‖s‖ ≤ 2 * ρ₀ := (mem_ball_zero_iff.mp hs).le
                nlinarith [norm_nonneg (ft2RayDir i w₀)]
          _ < r0 := hBr.trans hrr0
      rw [hRF_zero w₀ _ hmem]
      have hray_d : HasDerivAt (ft2RayPoint i w₀) (ft2RayDir i w₀) s := by
        have h := ((hasDerivAt_id' s).smul_const (ft2RayDir i w₀)).const_add (ft2RayBase i w₀)
        rwa [one_smul] at h
      exact ⟨hray_d, hmem⟩
    · rw [(hX_spec _ hq0).1, hinit0, hTZ.2.2.2.1]; simp [ft2RayPoint]

private theorem c1b_optPot_joint_an [C1bCtx]
    (L1 : RawSourceOpticalLift) {rPt ρ₀ R₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hR₁ : 0 < R₁)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun q : ℂ × MPt => L1.auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) R₁ ×ˢ ball (0 : MPt) rPt))
    (hAuxDet : ∀ q ∈ ball (0 : ℂ) R₁ ×ˢ ball (0 : MPt) rPt, (L1.auxMetric q.1 q.2).det ≠ 0)
    (hAuxFlat : ∀ y ∈ ball (0 : MPt) rPt, L1.auxMetric 0 y = FixedTangent.metric)
    (i : K5Chart) (w₀ : P9Pt) (X : ℂ × P9Pt → ℂ → MPt)
    (hX_an : AnalyticOnNhd ℂ (fun p : (ℂ × P9Pt) × ℂ => X p.1 p.2)
      ((ball (0 : ℂ) R₁ ×ˢ ball w₀ R₁) ×ˢ ball (0 : ℂ) (2 * ρ₀)))
    (hX_spec : ∀ q ∈ ball (0 : ℂ) R₁ ×ˢ ball w₀ R₁, ∀ t ∈ ball (0 : ℂ) (2 * ρ₀),
      X q t ∈ ball (0 : MPt) rPt ∧ L1.rayPoint q.1 i q.2 t = X q t) :
    AnalyticOnNhd ℂ (fun p : (ℂ × P9Pt) × ℂ => ft14LightStageOptPot L1 p.1.1 i p.1.2 p.2)
      ((ball (0 : ℂ) R₁ ×ˢ ball w₀ R₁) ×ˢ ball (0 : ℂ) (3 * ρ₀ / 2)) ∧
    ∀ w ∈ ball w₀ R₁, ∀ s ∈ ball (0 : ℂ) (3 * ρ₀ / 2), ft14LightStageOptPot L1 0 i w s = 0 := by
  have h32_lt : 3 * ρ₀ / 2 < 2 * ρ₀ := by linarith
  refine ⟨fun p ⟨⟨hp1, hp2⟩, hps⟩ => ?_, fun w hw s hs => ?_⟩
  · have hps2 : p.2 ∈ ball (0 : ℂ) (2 * ρ₀) := ball_subset_ball h32_lt.le hps
    have hX_at : AnalyticAt ℂ (fun p' : (ℂ × P9Pt) × ℂ => X p'.1 p'.2) p := hX_an p ⟨⟨hp1, hp2⟩, hps2⟩
    have hric_an : ∀ a b : Index, AnalyticAt ℂ (fun p' : (ℂ × P9Pt) × ℂ => generationRicci (L1.auxMetric p'.1.1) (X p'.1 p'.2) a b) p := by
      have hric0 := c1b_joint_ricci_an L1.auxMetric (p.1.1, X p.1 p.2)
        (fun a b => hAuxAn a b (p.1.1, X p.1 p.2) ⟨hp1, (hX_spec p.1 ⟨hp1, hp2⟩ p.2 hps2).1⟩)
        (hAuxDet (p.1.1, X p.1 p.2) ⟨hp1, (hX_spec p.1 ⟨hp1, hp2⟩ p.2 hps2).1⟩)
      have harg : AnalyticAt ℂ (fun p' : (ℂ × P9Pt) × ℂ => (p'.1.1, X p'.1 p'.2)) p :=
        (analyticAt_fst.comp analyticAt_fst).prod hX_at
      exact fun a b => by
        have h := c1b_comp (hric0 a b) harg rfl
        exact h
    have hvel_an : ∀ a : Index, AnalyticAt ℂ (fun p' : (ℂ × P9Pt) × ℂ => deriv (X p'.1) p'.2 a) p := fun a => by
      have hXa : AnalyticAt ℂ (fun p' : (ℂ × P9Pt) × ℂ => X p'.1 p'.2 a) p := by
        have h := c1b_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).analyticAt (X p.1 p.2)) hX_at rfl
        exact h
      refine (hJC.2.1.2.1 hXa).congr ?_
      filter_upwards [hX_at.eventually_analyticAt] with p' hp'
      have hslice : AnalyticAt ℂ (fun t : ℂ => (p'.1, t)) p'.2 := analyticAt_const.prod analyticAt_id
      have hd : DifferentiableAt ℂ (X p'.1) p'.2 := (c1b_comp hp' hslice rfl).differentiableAt
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt p'.2 hd.hasDerivAt).deriv
    have hprod_an : AnalyticAt ℂ (fun p' : (ℂ × P9Pt) × ℂ =>
        (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
          generationRicci (L1.auxMetric p'.1.1) (X p'.1 p'.2) a b * deriv (X p'.1) p'.2 a * deriv (X p'.1) p'.2 b) p :=
      analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ => ((hric_an a b).fun_mul (hvel_an a)).fun_mul (hvel_an b))
    refine hprod_an.congr ?_
    filter_upwards [((isOpen_ball.prod isOpen_ball).prod isOpen_ball).mem_nhds ⟨⟨hp1, hp2⟩, hps2⟩] with p' ⟨hp'1, hp'2⟩
    have heq_t : L1.rayPoint p'.1.1 i p'.1.2 =ᶠ[𝓝 p'.2] X p'.1 := by
      filter_upwards [isOpen_ball.mem_nhds hp'2] with s hs
      exact (hX_spec p'.1 hp'1 s hs).2
    have hpt : L1.rayPoint p'.1.1 i p'.1.2 p'.2 = X p'.1 p'.2 := (hX_spec p'.1 hp'1 p'.2 hp'2).2
    have hdv : deriv (L1.rayPoint p'.1.1 i p'.1.2) p'.2 = deriv (X p'.1) p'.2 := heq_t.deriv_eq
    unfold ft14LightStageOptPot; rw [hpt, hdv]
  · have hs2 : s ∈ ball (0 : ℂ) (2 * ρ₀) := ball_subset_ball h32_lt.le hs
    have hx_in : L1.rayPoint 0 i w s ∈ ball (0 : MPt) rPt := by
      have h := hX_spec (0, w) ⟨mem_ball_self hR₁, hw⟩ s hs2
      rw [h.2]; exact h.1
    have hric0 : ∀ a b : Index, generationRicci (L1.auxMetric 0) (L1.rayPoint 0 i w s) a b = 0 := fun a b =>
      c1b_ricci_zero_of_flat (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_in) hAuxFlat) a b
    unfold ft14LightStageOptPot; simp [hric0]

/-- Joint `(ε, w, t)` analyticity and uniform-in-`(ε, w)` `IsOpticalFundamentalOn (ball 0 ρ₀)` of
`c1bOptFund` via the 5D autonomous variation-of-constants ODE solved by `hCore.2.2.1`. -/
private theorem c1b_optFund_joint_an [C1bCtx]
    (L1 : RawSourceOpticalLift) {rPt ρ₀ R₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hR₁ : 0 < R₁)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun q : ℂ × MPt => L1.auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) R₁ ×ˢ ball (0 : MPt) rPt))
    (hAuxDet : ∀ q ∈ ball (0 : ℂ) R₁ ×ˢ ball (0 : MPt) rPt, (L1.auxMetric q.1 q.2).det ≠ 0)
    (hAuxFlat : ∀ y ∈ ball (0 : MPt) rPt, L1.auxMetric 0 y = FixedTangent.metric)
    (i : K5Chart) (w₀ : P9Pt) (X : ℂ × P9Pt → ℂ → MPt)
    (hX_an : AnalyticOnNhd ℂ (fun p : (ℂ × P9Pt) × ℂ => X p.1 p.2)
      ((ball (0 : ℂ) R₁ ×ˢ ball w₀ R₁) ×ˢ ball (0 : ℂ) (2 * ρ₀)))
    (hX_spec : ∀ q ∈ ball (0 : ℂ) R₁ ×ˢ ball w₀ R₁, ∀ t ∈ ball (0 : ℂ) (2 * ρ₀),
      X q t ∈ ball (0 : MPt) rPt ∧ L1.rayPoint q.1 i q.2 t = X q t) :
    ∃ R₂ : ℝ, 0 < R₂ ∧ R₂ ≤ R₁ ∧
      (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a' b' : Fin 2,
        AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => c1bOptFund L1 ρ₀ v.1 i v.2.2 v.2.1 a' b') (0, w₀, t)) ∧
      ∀ q ∈ ball (0 : ℂ) R₂ ×ˢ ball w₀ R₂,
        IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (ft14LightStageOptPot L1 q.1 i q.2)
          (fun t => c1bOptFund L1 ρ₀ q.1 i t q.2) := by
  let W : Set ((ℂ × P9Pt) × ℂ) := (ball (0 : ℂ) R₁ ×ˢ ball w₀ R₁) ×ˢ ball (0 : ℂ) (3 * ρ₀ / 2)
  have h32_lt : 3 * ρ₀ / 2 < 2 * ρ₀ := by linarith
  obtain ⟨hκ_an, hκ_zero⟩ := c1b_optPot_joint_an L1 hρ₀ hR₁ hAuxAn hAuxDet hAuxFlat i w₀ X hX_an hX_spec
  have hF_diff : DifferentiableOn ℂ (fun q : (ℂ × P9Pt) × (Fin 5 → ℂ) => c1bOptField L1 i q.1 q.2)
      ((ball (0 : ℂ) R₁ ×ˢ ball w₀ R₁) ×ˢ ball c1bOptInit (3 * ρ₀ / 2)) := by
    intro q ⟨hq1, hq2⟩
    have hu4 : q.2 4 ∈ ball (0 : ℂ) (3 * ρ₀ / 2) := by
      rw [mem_ball_zero_iff]
      have h1 : ‖q.2 - c1bOptInit‖ < 3 * ρ₀ / 2 := by simpa only [mem_ball, dist_eq_norm] using hq2
      have h2 := norm_le_pi_norm (q.2 - c1bOptInit) 4
      have h0 : c1bOptInit 4 = 0 := rfl
      have h3 := h2.trans_lt h1
      rw [Pi.sub_apply, h0, sub_zero] at h3; exact h3
    have hproj : ∀ k : Fin 5, AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 5 → ℂ) => p.2 k) q := fun k =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt _).comp analyticAt_snd
    have hκ_c : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 5 → ℂ) => ft14LightStageOptPot L1 p.1.1 i p.1.2 (p.2 4)) q := by
      have harg : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 5 → ℂ) => (p.1, p.2 4)) q := analyticAt_fst.prod (hproj 4)
      have h := c1b_comp (hκ_an (q.1, q.2 4) ⟨hq1, hu4⟩) harg rfl
      exact h
    have hF_an : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × (Fin 5 → ℂ) => c1bOptField L1 i p.1 p.2) q :=
      AnalyticAt.pi fun m => by
        fin_cases m
        · exact ((hproj 4).fun_mul hκ_c).fun_mul ((hproj 0).fun_add ((hproj 4).fun_mul (hproj 2)))
        · exact ((hproj 4).fun_mul hκ_c).fun_mul ((hproj 1).fun_add ((hproj 4).fun_mul (hproj 3)))
        · exact (hκ_c.fun_mul ((hproj 0).fun_add ((hproj 4).fun_mul (hproj 2)))).neg
        · exact (hκ_c.fun_mul ((hproj 1).fun_add ((hproj 4).fun_mul (hproj 3)))).neg
        · exact analyticAt_const
    exact hF_an.differentiableAt.differentiableWithinAt
  have hF_zero : ∀ w ∈ ball w₀ R₁, ∀ u ∈ ball c1bOptInit (3 * ρ₀ / 2),
      c1bOptField L1 i (0, w) u = ![0, 0, 0, 0, 1] := fun w hw u hu => by
    have hu4 : u 4 ∈ ball (0 : ℂ) (3 * ρ₀ / 2) := by
      rw [mem_ball_zero_iff]
      have h1 : ‖u - c1bOptInit‖ < 3 * ρ₀ / 2 := by simpa only [mem_ball, dist_eq_norm] using hu
      have h2 := norm_le_pi_norm (u - c1bOptInit) 4
      have h0 : c1bOptInit 4 = 0 := rfl
      have h3 := h2.trans_lt h1
      rw [Pi.sub_apply, h0, sub_zero] at h3; exact h3
    unfold c1bOptField; rw [hκ_zero w hw (u 4) hu4]; ext m; fin_cases m <;> simp
  have hF_const0 : ∀ w ∈ ball w₀ R₁, ∀ u ∈ ball c1bOptInit (3 * ρ₀ / 2),
      c1bOptField L1 i (0, w) u = c1bOptField L1 i (0, w) c1bOptInit := fun w hw u hu =>
    (hF_zero w hw u hu).trans (hF_zero w hw c1bOptInit (mem_ball_self (by linarith))).symm
  have hbd : ‖c1bOptInit - c1bOptInit‖ + ρ₀ * ‖c1bOptField L1 i (0, w₀) c1bOptInit‖ < 5 * ρ₀ / 4 := by
    rw [sub_self, norm_zero, zero_add, hF_zero w₀ (mem_ball_self hR₁) c1bOptInit (mem_ball_self (by linarith)),
        c1b_optField_zero_norm, mul_one]; linarith
  obtain ⟨R₂, hR₂, hR₂_le, U, hU_an, hU_spec⟩ :=
    hCore.2.2.1 (c1bOptField L1 i) (fun _ => c1bOptInit) (fun _ => ρ₀) c1bOptInit w₀
      hR₁ (by linarith : 5 * ρ₀ / 4 < 3 * ρ₀ / 2) hρ₀ hF_diff hF_const0 (differentiableOn_const (c := c1bOptInit)) hbd (fun _ _ => le_rfl)
  refine ⟨R₂, hR₂, hR₂_le, fun t ht a' b' => ?_, fun q hq => ?_⟩
  · have hU_at : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => U (v.1, v.2.1) v.2.2) (0, w₀, t) := by
      have harg : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ((v.1, v.2.1), v.2.2)) (0, w₀, t) :=
        (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
      have h := c1b_comp (hU_an ((0, w₀), t) ⟨⟨mem_ball_self hR₂, mem_ball_self hR₂⟩, ht⟩) harg rfl
      exact h
    have hUk : ∀ k : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => U (v.1, v.2.1) v.2.2 k) (0, w₀, t) := fun k =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt _).comp hU_at
    have ht_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => v.2.2) (0, w₀, t) := analyticAt_snd.comp analyticAt_snd
    have hF_an : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
        (!![U (v.1, v.2.1) v.2.2 0 + v.2.2 * U (v.1, v.2.1) v.2.2 2,
            U (v.1, v.2.1) v.2.2 1 + v.2.2 * U (v.1, v.2.1) v.2.2 3;
            U (v.1, v.2.1) v.2.2 2, U (v.1, v.2.1) v.2.2 3] : P57Matrix ℂ) a' b') (0, w₀, t) := by
      fin_cases a' <;> fin_cases b'
      · exact (hUk 0).fun_add (ht_an.fun_mul (hUk 2))
      · exact (hUk 1).fun_add (ht_an.fun_mul (hUk 3))
      · exact hUk 2
      · exact hUk 3
    refine hF_an.congr ?_
    filter_upwards [(isOpen_ball.prod (isOpen_ball.prod isOpen_ball)).mem_nhds ⟨mem_ball_self hR₂, mem_ball_self hR₂, ht⟩]
      with v ⟨hv1, hv2, hvt⟩
    have heq : ft11Sel (c1bOptField L1 i (v.1, v.2.1)) c1bOptInit ρ₀ v.2.2 = U (v.1, v.2.1) v.2.2 :=
      ((hU_spec (v.1, v.2.1) ⟨hv1, hv2⟩).2 v.2.2 hvt).2.2 hvt
    unfold c1bOptFund; rw [heq]
  · obtain ⟨hU0, hU_ball⟩ := hU_spec q hq
    have hU4_eq : ∀ t ∈ ball (0 : ℂ) ρ₀, U q t 4 = t := by
      have hconst : ∀ t ∈ ball (0 : ℂ) ρ₀, U q t 4 - t = U q 0 4 - 0 :=
        hJC.2.1.2.2.2.2.1 hρ₀
          (fun s hs => (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).hasFDerivAt.comp_hasDerivAt s
            (hU_ball s hs).1).fun_sub (hasDerivAt_id' s)).differentiableAt)
          (fun s hs => by
            have hd : HasDerivAt (fun x => U q x 4 - x) (c1bOptField L1 i q (U q s) 4 - 1) s :=
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).hasFDerivAt.comp_hasDerivAt s
                (hU_ball s hs).1).fun_sub (hasDerivAt_id' s)
            rw [hd.deriv]; simp [c1bOptField])
      intro t ht; have h := hconst t ht; rw [hU0] at h
      have h0 : c1bOptInit 4 = 0 := rfl
      rw [h0, sub_self] at h; exact sub_eq_zero.mp h
    have hF_eq : ∀ t ∈ ball (0 : ℂ) ρ₀,
        c1bOptFund L1 ρ₀ q.1 i t q.2 = !![U q t 0 + t * U q t 2, U q t 1 + t * U q t 3; U q t 2, U q t 3] := fun t ht => by
      unfold c1bOptFund; rw [(hU_ball t ht).2.2 ht]
    refine ⟨isOpen_ball, mem_ball_self hρ₀, ?_, fun t ht j => ?_⟩
    · dsimp only; rw [hF_eq 0 (mem_ball_self hρ₀), hU0]
      ext a b; fin_cases a <;> fin_cases b <;> simp [c1bOptInit]
    · have hUk_d : ∀ k : Fin 5, HasDerivAt (fun s => U q s k) (c1bOptField L1 i q (U q t) k) t := fun k =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).hasFDerivAt.comp_hasDerivAt t (hU_ball t ht).1
      have hev0 : (fun s => c1bOptFund L1 ρ₀ q.1 i s q.2 0 j) =ᶠ[𝓝 t]
          fun s => (!![U q s 0 + s * U q s 2, U q s 1 + s * U q s 3; U q s 2, U q s 3] : P57Matrix ℂ) 0 j :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs => by dsimp only; rw [hF_eq s hs]
      have hev1 : (fun s => c1bOptFund L1 ρ₀ q.1 i s q.2 1 j) =ᶠ[𝓝 t]
          fun s => (!![U q s 0 + s * U q s 2, U q s 1 + s * U q s 3; U q s 2, U q s 3] : P57Matrix ℂ) 1 j :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs => by dsimp only; rw [hF_eq s hs]
      dsimp only; rw [hF_eq t ht]; fin_cases j
      · constructor
        · refine (((hUk_d 0).add ((hasDerivAt_id t).mul (hUk_d 2))).congr_of_eventuallyEq hev0).congr_deriv ?_
          simp [c1bOptField, hU4_eq t ht]; ring
        · refine ((hUk_d 2).congr_of_eventuallyEq hev1).congr_deriv ?_
          simp [c1bOptField, hU4_eq t ht]
      · constructor
        · refine (((hUk_d 1).add ((hasDerivAt_id t).mul (hUk_d 3))).congr_of_eventuallyEq hev0).congr_deriv ?_
          simp [c1bOptField, hU4_eq t ht]; ring
        · refine ((hUk_d 3).congr_of_eventuallyEq hev1).congr_deriv ?_
          simp [c1bOptField, hU4_eq t ht]

private theorem c1b_aux_geodesic_pt {ρ₀ : ℝ} {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀)
    (auxM : MetricField) (g_e : MPt → ℂ) (x_e : ℂ → MPt)
    (hAuxSym : ∀ y a b, auxM y a b = auxM y b a)
    (hdet : (auxM (x_e t)).det ≠ 0)
    (hx_s_an : AnalyticAt ℂ x_e t)
    (hg_y_an : AnalyticAt ℂ g_e (x_e t))
    (hAux_y_an : ∀ a b : Index, AnalyticAt ℂ (fun y => auxM y a b) (x_e t))
    (hvel : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ v : MPt, metricPair (auxM (x_e s)) (deriv x_e s) v = fderiv ℂ g_e (x_e s) v)
    (m : Index) :
    let Eik_e : MPt → ℂ := fun y =>
      ∑ a : Index, fderiv ℂ g_e y (Pi.single a 1) * ∑ b : Index, (auxM y)⁻¹ a b * fderiv ℂ g_e y (Pi.single b 1)
    deriv (fun s => deriv x_e s m) t + christoffelAction auxM (x_e t) (deriv x_e t) (deriv x_e t) m =
      (1 / 2 : ℂ) * ∑ n : Index, (auxM (x_e t))⁻¹ m n * coordPartial n Eik_e (x_e t) := by
  intro Eik_e
  have hdx_s_an : ∀ b : Index, AnalyticAt ℂ (fun s => deriv x_e s b) t := fun b => by
    have h1 : AnalyticAt ℂ (fun s => deriv (fun u => x_e u b) s) t :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).analyticAt _).comp hx_s_an |>.deriv
    refine h1.congr ?_
    filter_upwards [hx_s_an.eventually_analyticAt] with s hs
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).hasFDerivAt.comp_hasDerivAt s hs.differentiableAt.hasDerivAt).deriv
  have hAuxInv_y_an : ∀ a b : Index, AnalyticAt ℂ (fun y => (auxM y)⁻¹ a b) (x_e t) :=
    AnalyticMatrixInverse.analyticAt_inverse_component (auxM) hAux_y_an hdet
  have hℓ_y_an : ∀ a : Index, AnalyticAt ℂ (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) := fun a =>
    c1b_comp ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1)).analyticAt _) hg_y_an.fderiv rfl
  have hU_y_an : ∀ a : Index, AnalyticAt ℂ (fun y => ((auxM y)⁻¹.mulVec (fun b => fderiv ℂ g_e y (Pi.single b 1))) a) (x_e t) :=
    fun a => Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAuxInv_y_an a b).fun_mul (hℓ_y_an b)
  have hU_at_x : ∀ a : Index, ((auxM (x_e t))⁻¹.mulVec (fun b => fderiv ℂ g_e (x_e t) (Pi.single b 1))) a = deriv x_e t a := by
    have hmul : (auxM (x_e t)).mulVec (deriv x_e t) = fun b => fderiv ℂ g_e (x_e t) (Pi.single b 1) := by
      funext b
      have h1 := hvel t ht (Pi.single b 1)
      rw [← h1]; unfold metricPair Matrix.mulVec dotProduct
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun a _ => by rw [hAuxSym (x_e t) b a, mul_comm]
    intro a
    have h2 := congrFun (by rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec] :
      (auxM (x_e t))⁻¹.mulVec (fun b => fderiv ℂ g_e (x_e t) (Pi.single b 1)) = deriv x_e t) a
    exact h2
  -- Step 1: Differentiate ∑ b, aux_{n b}(x s) x'_b(s) = ℓ_n(x s) at s = t
  have hDiff_n : ∀ n : Index,
      ∑ b : Index, auxM (x_e t) n b * deriv (fun s => deriv x_e s b) t +
        ∑ a : Index, ∑ b : Index, coordPartial a (fun y => auxM y n b) (x_e t) * deriv x_e t a * deriv x_e t b =
      ∑ a : Index, coordPartial a (fun y => fderiv ℂ g_e y (Pi.single n 1)) (x_e t) * deriv x_e t a := by
    intro n
    have heq_s : (fun s => ∑ b : Index, auxM (x_e s) n b * deriv x_e s b) =ᶠ[𝓝 t]
        fun s => fderiv ℂ g_e (x_e s) (Pi.single n 1) := by
      filter_upwards [isOpen_ball.mem_nhds ht] with s hs
      have h1 := hvel s hs (Pi.single n 1)
      rw [← h1]; unfold metricPair Matrix.mulVec dotProduct
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun b _ => by rw [hAuxSym (x_e s) n b, mul_comm]
    have hL_d : HasDerivAt (fun s => ∑ b : Index, auxM (x_e s) n b * deriv x_e s b)
        (∑ b : Index, ((∑ a : Index, coordPartial a (fun y => auxM y n b) (x_e t) * deriv x_e t a) * deriv x_e t b +
          auxM (x_e t) n b * deriv (fun s => deriv x_e s b) t)) t := by
      refine HasDerivAt.fun_sum fun b _ => ?_
      have hg_d : HasDerivAt (fun s => auxM (x_e s) n b)
          (∑ a : Index, coordPartial a (fun y => auxM y n b) (x_e t) * deriv x_e t a) t := by
        have h1 := (hAux_y_an n b).differentiableAt.hasFDerivAt.comp_hasDerivAt t hx_s_an.differentiableAt.hasDerivAt
        refine h1.congr_deriv ?_
        have hsp : deriv x_e t = ∑ a : Index, deriv x_e t a • Pi.single a 1 := by
          funext c; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hsp, map_sum]
        exact Finset.sum_congr rfl fun a _ => by
          rw [map_smul, smul_eq_mul, ← c1b_coordPartial_eq_fderiv (hAux_y_an n b).differentiableAt a, mul_comm]
      exact hg_d.mul (hdx_s_an b).differentiableAt.hasDerivAt
    have hR_d : HasDerivAt (fun s => fderiv ℂ g_e (x_e s) (Pi.single n 1))
        (∑ a : Index, coordPartial a (fun y => fderiv ℂ g_e y (Pi.single n 1)) (x_e t) * deriv x_e t a) t := by
      have h1 := (hℓ_y_an n).differentiableAt.hasFDerivAt.comp_hasDerivAt t hx_s_an.differentiableAt.hasDerivAt
      refine h1.congr_deriv ?_
      have hsp : deriv x_e t = ∑ a : Index, deriv x_e t a • Pi.single a 1 := by
        funext c; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hsp, map_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [map_smul, smul_eq_mul, ← c1b_coordPartial_eq_fderiv (hℓ_y_an n).differentiableAt a, mul_comm]
    have heq_d := hL_d.deriv.symm.trans (heq_s.deriv_eq.trans hR_d.deriv)
    rw [Finset.sum_add_distrib] at heq_d
    have hswap : (∑ b : Index, (∑ a : Index, coordPartial a (fun y => auxM y n b) (x_e t) * deriv x_e t a) * deriv x_e t b) =
        ∑ a : Index, ∑ b : Index, coordPartial a (fun y => auxM y n b) (x_e t) * deriv x_e t a * deriv x_e t b := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    rw [← hswap]; linear_combination heq_d
  -- Step 2: Schwarz symmetry ∂_a ℓ_n = ∂_n ℓ_a
  have hSchw : ∀ a n : Index,
      coordPartial a (fun y => fderiv ℂ g_e y (Pi.single n 1)) (x_e t) =
      coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) := fun a n => by
    rw [c1b_coordPartial_eq_fderiv (hℓ_y_an n).differentiableAt a,
        c1b_coordPartial_eq_fderiv (hℓ_y_an a).differentiableAt n]
    have hfl1 : fderiv ℂ (fun y => fderiv ℂ g_e y (Pi.single n 1)) (x_e t) (Pi.single a 1) =
        fderiv ℂ (fderiv ℂ g_e) (x_e t) (Pi.single a 1) (Pi.single n 1) := by
      have h := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single n 1)).hasFDerivAt.comp (x_e t)
        hg_y_an.fderiv.differentiableAt.hasFDerivAt).fderiv
      exact congrFun (congrArg DFunLike.coe h) (Pi.single a 1)
    have hfl2 : fderiv ℂ (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) (Pi.single n 1) =
        fderiv ℂ (fderiv ℂ g_e) (x_e t) (Pi.single n 1) (Pi.single a 1) := by
      have h := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1)).hasFDerivAt.comp (x_e t)
        hg_y_an.fderiv.differentiableAt.hasFDerivAt).fderiv
      exact congrFun (congrArg DFunLike.coe h) (Pi.single n 1)
    rw [hfl1, hfl2]
    exact ((hg_y_an.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)).eq (Pi.single a 1) (Pi.single n 1)
  -- Step 3: ∂_n Eik(ε, x t) = 2 ∑ a, (∂_n ℓ_a) x'_a - ∑ a b, (∂_n aux_{a b}) x'_a x'_b
  have hEik_n : ∀ n : Index, coordPartial n Eik_e (x_e t) =
      2 * ∑ a : Index, coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) * deriv x_e t a -
        ∑ a : Index, ∑ b : Index, coordPartial n (fun y => auxM y a b) (x_e t) * deriv x_e t a * deriv x_e t b := by
    intro n
    let u : MPt → MPt := fun y => (auxM y)⁻¹.mulVec (fun b => fderiv ℂ g_e y (Pi.single b 1))
    have hEik_eq : Eik_e = fun y => ∑ a : Index, fderiv ℂ g_e y (Pi.single a 1) * u y a := by
      funext y; simp only [Eik_e, u, Matrix.mulVec, dotProduct]
    have hd_eik : coordPartial n Eik_e (x_e t) =
        ∑ a : Index, (coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) * deriv x_e t a +
          fderiv ℂ g_e (x_e t) (Pi.single a 1) * coordPartial n (fun y => u y a) (x_e t)) := by
      rw [hEik_eq]
      have hsum_d : HasDerivAt (fun s => ∑ a : Index, fderiv ℂ g_e (shift (x_e t) n s) (Pi.single a 1) * u (shift (x_e t) n s) a)
          (∑ a : Index, (coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) * deriv x_e t a +
            fderiv ℂ g_e (x_e t) (Pi.single a 1) * coordPartial n (fun y => u y a) (x_e t))) 0 := by
        refine HasDerivAt.fun_sum fun a _ => ?_
        have h1 : HasDerivAt (fun s => fderiv ℂ g_e (shift (x_e t) n s) (Pi.single a 1))
            (coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t)) 0 := by
          rw [c1b_coordPartial_eq_fderiv (hℓ_y_an a).differentiableAt n]
          exact c1b_hasDerivAt_comp_shift (hℓ_y_an a).differentiableAt n
        have h2 : HasDerivAt (fun s => u (shift (x_e t) n s) a) (coordPartial n (fun y => u y a) (x_e t)) 0 := by
          rw [c1b_coordPartial_eq_fderiv (hU_y_an a).differentiableAt n]
          exact c1b_hasDerivAt_comp_shift (hU_y_an a).differentiableAt n
        simpa only [shift_zero, u, hU_at_x a] using h1.fun_mul h2
      exact hsum_d.deriv
    have hℓ_rel : ∀ a : Index,
        coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) =
          ∑ b : Index, (coordPartial n (fun y => auxM y a b) (x_e t) * deriv x_e t b +
            auxM (x_e t) a b * coordPartial n (fun y => u y b) (x_e t)) := fun a => by
      have heq_y : (fun y => ∑ b : Index, auxM y a b * u y b) =ᶠ[𝓝 (x_e t)]
          fun y => fderiv ℂ g_e y (Pi.single a 1) := by
        filter_upwards [(AnalyticMatrixInverse.analyticAt_det auxM hAux_y_an).continuousAt.eventually_ne hdet] with y hd'
        have h1 : ((auxM y).mulVec (u y)) a = fderiv ℂ g_e y (Pi.single a 1) := by
          simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd'), Matrix.one_mulVec]
        exact h1
      have hsum_d : HasDerivAt (fun s => ∑ b : Index, auxM (shift (x_e t) n s) a b * u (shift (x_e t) n s) b)
          (∑ b : Index, (coordPartial n (fun y => auxM y a b) (x_e t) * deriv x_e t b +
            auxM (x_e t) a b * coordPartial n (fun y => u y b) (x_e t))) 0 := by
        refine HasDerivAt.fun_sum fun b _ => ?_
        have h1 : HasDerivAt (fun s => auxM (shift (x_e t) n s) a b)
            (coordPartial n (fun y => auxM y a b) (x_e t)) 0 := by
          rw [c1b_coordPartial_eq_fderiv (hAux_y_an a b).differentiableAt n]
          exact c1b_hasDerivAt_comp_shift (hAux_y_an a b).differentiableAt n
        have h2 : HasDerivAt (fun s => u (shift (x_e t) n s) b) (coordPartial n (fun y => u y b) (x_e t)) 0 := by
          rw [c1b_coordPartial_eq_fderiv (hU_y_an b).differentiableAt n]
          exact c1b_hasDerivAt_comp_shift (hU_y_an b).differentiableAt n
        simpa only [shift_zero, u, hU_at_x b] using h1.fun_mul h2
      have htend : Tendsto (fun s : ℂ => (shift (x_e t) n s : MPt)) (𝓝 (0 : ℂ)) (𝓝 (x_e t)) := by
        simpa only [shift_zero] using (c1b_hasDerivAt_shift (x_e t) n).continuousAt.tendsto
      exact ((heq_y.comp_tendsto htend).deriv_eq.symm.trans hsum_d.deriv)
    have hℓ_x : ∀ a : Index, fderiv ℂ g_e (x_e t) (Pi.single a 1) = ∑ b : Index, auxM (x_e t) a b * deriv x_e t b := fun a => by
      have h1 := hvel t ht (Pi.single a 1)
      rw [← h1]; unfold metricPair Matrix.mulVec dotProduct
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun b _ => by rw [hAuxSym (x_e t) a b, mul_comm]
    have hsecond : (∑ a : Index, fderiv ℂ g_e (x_e t) (Pi.single a 1) * coordPartial n (fun y => u y a) (x_e t)) =
        ∑ a : Index, deriv x_e t a * (coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) -
          ∑ b : Index, coordPartial n (fun y => auxM y a b) (x_e t) * deriv x_e t b) := by
      calc (∑ a : Index, fderiv ℂ g_e (x_e t) (Pi.single a 1) * coordPartial n (fun y => u y a) (x_e t))
          = ∑ a : Index, ∑ b : Index, auxM (x_e t) a b * deriv x_e t b * coordPartial n (fun y => u y a) (x_e t) := by
              refine Finset.sum_congr rfl fun a _ => by rw [hℓ_x a, Finset.sum_mul]
        _ = ∑ b : Index, ∑ a : Index, deriv x_e t b * (auxM (x_e t) b a * coordPartial n (fun y => u y a) (x_e t)) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hAuxSym (x_e t) a b]; ring
        _ = ∑ b : Index, deriv x_e t b * (∑ a : Index, auxM (x_e t) b a * coordPartial n (fun y => u y a) (x_e t)) := by
              refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ a : Index, deriv x_e t a * (coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) -
              ∑ b : Index, coordPartial n (fun y => auxM y a b) (x_e t) * deriv x_e t b) := by
              refine Finset.sum_congr rfl fun a _ => by
                congr 1; have hr := hℓ_rel a; rw [Finset.sum_add_distrib] at hr; linear_combination -hr
    rw [hd_eik, Finset.sum_add_distrib, hsecond]
    have hring : (∑ a : Index, deriv x_e t a * (coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) -
          ∑ b : Index, coordPartial n (fun y => auxM y a b) (x_e t) * deriv x_e t b)) =
        (∑ a : Index, coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) * deriv x_e t a) -
          ∑ a : Index, ∑ b : Index, coordPartial n (fun y => auxM y a b) (x_e t) * deriv x_e t a * deriv x_e t b := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hring]; ring
  -- Step 4: Combine Steps 1-3 and contract with (auxM (x_e t))⁻¹ m n!
  have hlow_n : ∀ n : Index,
      ∑ b : Index, auxM (x_e t) n b * deriv (fun s => deriv x_e s b) t +
        ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (auxM) (x_e t)) a b n * deriv x_e t a * deriv x_e t b =
      (1 / 2 : ℂ) * coordPartial n Eik_e (x_e t) := fun n => by
    have hD := hDiff_n n
    have hE := hEik_n n
    have hS : (∑ a : Index, coordPartial a (fun y => fderiv ℂ g_e y (Pi.single n 1)) (x_e t) * deriv x_e t a) =
        ∑ a : Index, coordPartial n (fun y => fderiv ℂ g_e y (Pi.single a 1)) (x_e t) * deriv x_e t a :=
      Finset.sum_congr rfl fun a _ => by rw [hSchw a n]
    have hsym_sum : (∑ a : Index, ∑ b : Index, coordPartial a (fun y => auxM y n b) (x_e t) * deriv x_e t a * deriv x_e t b) =
        (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
          (coordPartial a (fun y => auxM y b n) (x_e t) + coordPartial b (fun y => auxM y a n) (x_e t)) *
            deriv x_e t a * deriv x_e t b := by
      have h1 : (∑ a : Index, ∑ b : Index, coordPartial a (fun y => auxM y b n) (x_e t) * deriv x_e t a * deriv x_e t b) =
          ∑ a : Index, ∑ b : Index, coordPartial a (fun y => auxM y n b) (x_e t) * deriv x_e t a * deriv x_e t b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          have hfn : (fun y => auxM y b n) = fun y => auxM y n b := funext fun y => hAuxSym y b n
          rw [hfn]
      have h2 : (∑ a : Index, ∑ b : Index, coordPartial b (fun y => auxM y a n) (x_e t) * deriv x_e t a * deriv x_e t b) =
          ∑ a : Index, ∑ b : Index, coordPartial a (fun y => auxM y n b) (x_e t) * deriv x_e t a * deriv x_e t b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          have hfn : (fun y => auxM y b n) = fun y => auxM y n b := funext fun y => hAuxSym y b n
          rw [hfn]; ring
      have hadd : (∑ a : Index, ∑ b : Index,
            (coordPartial a (fun y => auxM y b n) (x_e t) + coordPartial b (fun y => auxM y a n) (x_e t)) *
              deriv x_e t a * deriv x_e t b) =
          (∑ a : Index, ∑ b : Index, coordPartial a (fun y => auxM y b n) (x_e t) * deriv x_e t a * deriv x_e t b) +
          (∑ a : Index, ∑ b : Index, coordPartial b (fun y => auxM y a n) (x_e t) * deriv x_e t a * deriv x_e t b) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hadd, h1, h2]; ring
    have hlc : (∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (auxM) (x_e t)) a b n * deriv x_e t a * deriv x_e t b) =
        (1 / 2 : ℂ) * (∑ a : Index, ∑ b : Index,
            (coordPartial a (fun y => auxM y b n) (x_e t) + coordPartial b (fun y => auxM y a n) (x_e t)) *
              deriv x_e t a * deriv x_e t b) -
        (1 / 2 : ℂ) * (∑ a : Index, ∑ b : Index, coordPartial n (fun y => auxM y a b) (x_e t) * deriv x_e t a * deriv x_e t b) := by
      unfold lowerConnection metricFirst
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hlc, ← hsym_sum]; linear_combination hD + hS + (1 / 2 : ℂ) * hE.symm
  have hcon : (∑ n : Index, (auxM (x_e t))⁻¹ m n *
        (∑ b : Index, auxM (x_e t) n b * deriv (fun s => deriv x_e s b) t +
          ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (auxM) (x_e t)) a b n * deriv x_e t a * deriv x_e t b)) =
      (1 / 2 : ℂ) * ∑ n : Index, (auxM (x_e t))⁻¹ m n * coordPartial n Eik_e (x_e t) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by rw [hlow_n n]; ring
  rw [← hcon]; simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · calc deriv (fun s => deriv x_e s m) t
        = ((1 : Matrix Index Index ℂ).mulVec (fun b => deriv (fun s => deriv x_e s b) t)) m := by rw [Matrix.one_mulVec]
      _ = (((auxM (x_e t))⁻¹ * auxM (x_e t)).mulVec (fun b => deriv (fun s => deriv x_e s b) t)) m := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
      _ = ∑ n : Index, (auxM (x_e t))⁻¹ m n * ∑ b : Index, auxM (x_e t) n b * deriv (fun s => deriv x_e s b) t := by
            rw [← Matrix.mulVec_mulVec]; rfl
  · unfold christoffelAction CoordinateFields.connection ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n _ => by ring

private theorem c1b_eik_analyticAt
    (auxMetric : ℂ → MetricField) (g : ℂ → MPt → ℂ) {y₀ : MPt}
    (hAuxAn : ∀ a b : Index, AnalyticAt ℂ (fun q : ℂ × MPt => auxMetric q.1 q.2 a b) (0, y₀))
    (hAuxDet : (auxMetric 0 y₀).det ≠ 0)
    (hgAn : AnalyticAt ℂ (fun q : ℂ × MPt => g q.1 q.2) (0, y₀)) :
    (∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => (auxMetric p.1 p.2)⁻¹ a b) (0, y₀)) ∧
    AnalyticAt ℂ (fun p : ℂ × MPt =>
      ∑ a : Index, fderiv ℂ (g p.1) p.2 (Pi.single a 1) *
        ∑ b : Index, (auxMetric p.1 p.2)⁻¹ a b * fderiv ℂ (g p.1) p.2 (Pi.single b 1)) (0, y₀) := by
  have hAuxInv : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => (auxMetric p.1 p.2)⁻¹ a b) (0, y₀) :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => auxMetric p.1 p.2) hAuxAn hAuxDet
  have hℓ : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (g p.1) p.2 (Pi.single a 1)) (0, y₀) :=
    fun a => c1b_partial_snd_an hgAn (Pi.single a 1)
  exact ⟨hAuxInv, Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    (hℓ a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAuxInv a b).fun_mul (hℓ b))⟩

/-- Modulo-`ε^(N+2)` auxiliary-metric null-geodesic equations along `L.rayPoint ε i w₀` on `ball 0 ρ₀`. -/
private theorem c1b_aux_null [C1bCtx] {N : ℕ}
    (auxMetric : ℂ → MetricField) (g : ℂ → MPt → ℂ) (x : ℂ → ℂ → MPt)
    {rPt ρ₀ η : ℝ} (hη : 0 < η)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun q : ℂ × MPt => auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt))
    (hAuxDet : ∀ q ∈ ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt, (auxMetric q.1 q.2).det ≠ 0)
    (hAuxSym : ∀ ε y a b, auxMetric ε y a b = auxMetric ε y b a)
    (hgAn : AnalyticOnNhd ℂ (fun q : ℂ × MPt => g q.1 q.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt))
    (hEikZero : ∀ y ∈ ball (0 : MPt) rPt,
      jetTrunc (N + 1) (fun ε => ∑ a : Index, fderiv ℂ (g ε) y (Pi.single a 1) *
        ∑ b : Index, (auxMetric ε y)⁻¹ a b * fderiv ℂ (g ε) y (Pi.single b 1)) = 0)
    (hX_an : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => x p.1 p.2) (0, t) ∧ x 0 t ∈ ball (0 : MPt) rPt)
    (hRayVel : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ v : MPt,
      metricPair (auxMetric ε (x ε s)) (deriv (x ε) s) v = fderiv ℂ (g ε) (x ε s) v)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    jetTrunc (N + 1) (fun ε => metricPair (auxMetric ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 := by
  let Eik : ℂ × MPt → ℂ := fun p =>
    ∑ a : Index, fderiv ℂ (g p.1) p.2 (Pi.single a 1) *
      ∑ b : Index, (auxMetric p.1 p.2)⁻¹ a b * fderiv ℂ (g p.1) p.2 (Pi.single b 1)
  have hx0_in : x 0 t ∈ ball (0 : MPt) rPt := (hX_an t ht).2
  have hxt_an : AnalyticAt ℂ (fun ε => x ε t) 0 := c1b_comp (hX_an t ht).1 (analyticAt_id.prod analyticAt_const) rfl
  have hEik_an : AnalyticAt ℂ Eik (0, x 0 t) :=
    (c1b_eik_analyticAt auxMetric g
      (fun a b => hAuxAn a b (0, x 0 t) ⟨mem_ball_self hη, hx0_in⟩)
      (hAuxDet (0, x 0 t) ⟨mem_ball_self hη, hx0_in⟩)
      (hgAn (0, x 0 t) ⟨mem_ball_self hη, hx0_in⟩)).2
  have hEik_ev0 : ∀ᶠ y in 𝓝 (x 0 t), jetTrunc (N + 1) (fun ε => Eik (ε, y)) = 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx0_in) hEikZero
  have hxt_in_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ ball (0 : ℂ) η ∧ x ε t ∈ ball (0 : MPt) rPt :=
    Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hη)) (hxt_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx0_in))
  have hnull_ev : (fun ε => metricPair (auxMetric ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => Eik (ε, x ε t) := by
    filter_upwards [hRayVel, hxt_in_ev] with ε hvel ⟨hεη, hxin⟩
    have hdet : (auxMetric ε (x ε t)).det ≠ 0 := hAuxDet (ε, x ε t) ⟨hεη, hxin⟩
    have hdx_eq : deriv (x ε) t = (auxMetric ε (x ε t))⁻¹.mulVec (fun b => fderiv ℂ (g ε) (x ε t) (Pi.single b 1)) := by
      have hmul : (auxMetric ε (x ε t)).mulVec (deriv (x ε) t) = fun b => fderiv ℂ (g ε) (x ε t) (Pi.single b 1) := by
        funext b
        have h1 := hvel t ht (Pi.single b 1)
        rw [← h1]; unfold metricPair Matrix.mulVec dotProduct
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun a _ => by rw [hAuxSym ε (x ε t) b a, mul_comm]
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
    rw [hvel t ht (deriv (x ε) t)]
    have hsplit : deriv (x ε) t = ∑ a : Index, deriv (x ε) t a • Pi.single a 1 := by
      funext c; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hsplit, map_sum]
    simp only [map_smul, smul_eq_mul, Eik, hdx_eq, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [c1b_jt_congr (N + 1) hnull_ev]
  exact c1b_jt_comp_zero (N + 1) Eik (fun ε => x ε t) hEik_an
    (fun a => c1b_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).analyticAt _) hxt_an rfl) hEik_ev0

private theorem c1b_aux_geodesic [C1bCtx] {N : ℕ}
    (auxMetric : ℂ → MetricField) (g : ℂ → MPt → ℂ) (x : ℂ → ℂ → MPt)
    {rPt ρ₀ η : ℝ} (hη : 0 < η)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun q : ℂ × MPt => auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt))
    (hAuxDet : ∀ q ∈ ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt, (auxMetric q.1 q.2).det ≠ 0)
    (hAuxSym : ∀ ε y a b, auxMetric ε y a b = auxMetric ε y b a)
    (hgAn : AnalyticOnNhd ℂ (fun q : ℂ × MPt => g q.1 q.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt))
    (hEikZero : ∀ y ∈ ball (0 : MPt) rPt,
      jetTrunc (N + 1) (fun ε => ∑ a : Index, fderiv ℂ (g ε) y (Pi.single a 1) *
        ∑ b : Index, (auxMetric ε y)⁻¹ a b * fderiv ℂ (g ε) y (Pi.single b 1)) = 0)
    (hX_an : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => x p.1 p.2) (0, t) ∧ x 0 t ∈ ball (0 : MPt) rPt)
    (hRayVel : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ v : MPt,
      metricPair (auxMetric ε (x ε s)) (deriv (x ε) s) v = fderiv ℂ (g ε) (x ε s) v)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) (m : Index) :
    jetTrunc (N + 1) (fun ε =>
      deriv (fun s => deriv (x ε) s m) t +
        christoffelAction (auxMetric ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) = 0 := by
  let Eik : ℂ × MPt → ℂ := fun p =>
    ∑ a : Index, fderiv ℂ (g p.1) p.2 (Pi.single a 1) *
      ∑ b : Index, (auxMetric p.1 p.2)⁻¹ a b * fderiv ℂ (g p.1) p.2 (Pi.single b 1)
  have hx0_in : x 0 t ∈ ball (0 : MPt) rPt := (hX_an t ht).2
  have hx_an : AnalyticAt ℂ (fun p : ℂ × ℂ => x p.1 p.2) (0, t) := (hX_an t ht).1
  have hslice_t : AnalyticAt ℂ (fun ε : ℂ => (ε, t)) 0 := analyticAt_id.prod analyticAt_const
  have hxt_an : AnalyticAt ℂ (fun ε => x ε t) 0 := by
    have h := c1b_comp hx_an hslice_t rfl
    exact h
  have harg_xt : AnalyticAt ℂ (fun ε : ℂ => (ε, x ε t)) 0 := analyticAt_id.prod hxt_an
  obtain ⟨hAuxInv_an, hEik_an⟩ := c1b_eik_analyticAt auxMetric g
    (fun a b => hAuxAn a b (0, x 0 t) ⟨mem_ball_self hη, hx0_in⟩)
    (hAuxDet (0, x 0 t) ⟨mem_ball_self hη, hx0_in⟩)
    (hgAn (0, x 0 t) ⟨mem_ball_self hη, hx0_in⟩)
  have hEik_ev0 : ∀ᶠ y in 𝓝 (x 0 t), jetTrunc (N + 1) (fun ε => Eik (ε, y)) = 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx0_in) hEikZero
  have hxt_in_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ ball (0 : ℂ) η ∧ x ε t ∈ ball (0 : MPt) rPt :=
    Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hη)) (hxt_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx0_in))
  have hEik_d0 : ∀ n : Index, jetTrunc (N + 1) (fun ε => coordPartial n (fun y => Eik (ε, y)) (x ε t)) = 0 := fun n => by
    have hd_ev := c1b_jt_fderiv_zero (N + 1) Eik (x 0 t) hEik_an hEik_ev0 (Pi.single n 1)
    have hd_an : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ Eik p (0, Pi.single n 1)) (0, x 0 t) := by
      have h := c1b_comp ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), Pi.single n 1)).analyticAt _) hEik_an.fderiv rfl
      exact h
    have hxt_a : ∀ a : Index, AnalyticAt ℂ (fun ε => x ε t a) 0 := fun a => by
      have h := c1b_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).analyticAt (x 0 t)) hxt_an rfl
      exact h
    have hval0 : jetTrunc (N + 1) (fun ε => fderiv ℂ Eik (ε, x ε t) (0, Pi.single n 1)) = 0 :=
      c1b_jt_comp_zero (N + 1) (fun p => fderiv ℂ Eik p (0, Pi.single n 1)) (fun ε => x ε t) hd_an hxt_a hd_ev
    refine (c1b_jt_congr (N + 1) ?_).trans hval0
    filter_upwards [(continuousAt_id.prodMk hxt_an.continuousAt).eventually hEik_an.eventually_analyticAt] with ε hε
    have hd1 : HasFDerivAt (fun y => Eik (ε, y)) ((fderiv ℂ Eik (ε, x ε t)).comp (ContinuousLinearMap.inr ℂ ℂ MPt)) (x ε t) :=
      hε.differentiableAt.hasFDerivAt.comp (x ε t) (hasFDerivAt_prodMk_right ε (x ε t))
    rw [c1b_coordPartial_eq_fderiv hd1.differentiableAt n, hd1.fderiv]; rfl
  have hgeo_ev : (fun ε => deriv (fun s => deriv (x ε) s m) t +
        christoffelAction (auxMetric ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => (1 / 2 : ℂ) * ∑ n : Index, (auxMetric ε (x ε t))⁻¹ m n * coordPartial n (fun y => Eik (ε, y)) (x ε t) := by
    filter_upwards [hRayVel, hxt_in_ev,
      (continuousAt_id.prodMk continuousAt_const).eventually hx_an.eventually_analyticAt] with ε hvel ⟨hεη, hxin⟩ hx_ε
    exact c1b_aux_geodesic_pt ht (auxMetric ε) (g ε) (x ε) (hAuxSym ε) (hAuxDet (ε, x ε t) ⟨hεη, hxin⟩)
      (hx_ε.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      ((hgAn (ε, x ε t) ⟨hεη, hxin⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      (fun a b => (hAuxAn a b (ε, x ε t) ⟨hεη, hxin⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      hvel m
  have hinv_c : ∀ n : Index, AnalyticAt ℂ (fun ε => (auxMetric ε (x ε t))⁻¹ m n) 0 := fun n => by
    have h := c1b_comp (hAuxInv_an m n) harg_xt rfl
    exact h
  have hdeik_c : ∀ n : Index, AnalyticAt ℂ (fun ε => coordPartial n (fun y => Eik (ε, y)) (x ε t)) 0 := fun n => by
    have h := c1b_comp (c1b_coordPartial_snd_an hEik_an n) harg_xt rfl
    exact h
  rw [c1b_jt_congr (N + 1) hgeo_ev,
      c1b_jt_mul (N + 1) analyticAt_const
        (Finset.analyticAt_fun_sum Finset.univ fun n _ => (hinv_c n).fun_mul (hdeik_c n)),
      c1b_jt_sum (N + 1) Finset.univ _ fun n _ => (hinv_c n).fun_mul (hdeik_c n)]
  have hsum0 : (∑ n : Index, jetTrunc (N + 1) (fun ε => (auxMetric ε (x ε t))⁻¹ m n * coordPartial n (fun y => Eik (ε, y)) (x ε t))) = 0 :=
    Finset.sum_eq_zero fun n _ => by
      rw [c1b_jt_mul (N + 1) (hinv_c n) (hdeik_c n), hEik_d0 n, mul_zero]
  rw [hsum0, mul_zero]

private theorem c1b_aux_null_geodesic [C1bCtx] {N : ℕ}
    (auxMetric : ℂ → MetricField) (g : ℂ → MPt → ℂ) (x : ℂ → ℂ → MPt)
    {rPt ρ₀ η : ℝ} (hη : 0 < η)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun q : ℂ × MPt => auxMetric q.1 q.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt))
    (hAuxDet : ∀ q ∈ ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt, (auxMetric q.1 q.2).det ≠ 0)
    (hAuxSym : ∀ ε y a b, auxMetric ε y a b = auxMetric ε y b a)
    (hgAn : AnalyticOnNhd ℂ (fun q : ℂ × MPt => g q.1 q.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) rPt))
    (hEikZero : ∀ y ∈ ball (0 : MPt) rPt,
      jetTrunc (N + 1) (fun ε => ∑ a : Index, fderiv ℂ (g ε) y (Pi.single a 1) *
        ∑ b : Index, (auxMetric ε y)⁻¹ a b * fderiv ℂ (g ε) y (Pi.single b 1)) = 0)
    (hX_an : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => x p.1 p.2) (0, t) ∧ x 0 t ∈ ball (0 : MPt) rPt)
    (hRayVel : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ v : MPt,
      metricPair (auxMetric ε (x ε s)) (deriv (x ε) s) v = fderiv ℂ (g ε) (x ε s) v)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    jetTrunc (N + 1) (fun ε => metricPair (auxMetric ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 ∧
    ∀ m : Index, jetTrunc (N + 1) (fun ε =>
      deriv (fun s => deriv (x ε) s m) t +
        christoffelAction (auxMetric ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) = 0 :=
  ⟨c1b_aux_null auxMetric g x hη hAuxAn hAuxDet hAuxSym hgAn hEikZero hX_an hRayVel ht,
   c1b_aux_geodesic auxMetric g x hη hAuxAn hAuxDet hAuxSym hgAn hEikZero hX_an hRayVel ht⟩

private theorem c1b_stageSucc_joint_pt [C1bCtx] {N : ℕ}
    (C_sm : GenerationStage (N + 1)) (L0 L1 : RawSourceOpticalLift) (auxMetric : ℂ → MetricField)
    {rPt' rDir' ρ₀ η' : ℝ}
    (hrDir' : 1 < rDir') (hρ₀_pos : 0 < ρ₀) (hη' : 0 < η')
    (hL0g : L0.graph = ft4GraphLift C_sm.graph) (hL0a : L0.auxMetric = auxMetric)
    (hL1g : L1.graph = ft4GraphLift C_sm.graph) (hL1a : L1.auxMetric = auxMetric)
    (hL1r : L1.rayPoint = ft14AbstractRayFn L0 (fun _ _ => ρ₀))
    (hGrHolSm : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_sm.graph i u.1 u.2)
      (ball (0 : MPt) rPt' ×ˢ ball (0 : K5Dir) rDir'))
    (hGrFlatSm : ∀ i, ∀ y ∈ ball (0 : MPt) rPt', ∀ q : K5Dir, residue (N + 1) (C_sm.graph i y q) = ft2FlatScalar i y q)
    (hEik : ∀ i, ∀ y ∈ ball (0 : MPt) rPt', ∀ q ∈ ball (0 : K5Dir) rDir',
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun u : MPt × K5Dir => ft4GraphLift C_sm.graph ε i u.1 u.2) (auxMetric ε y)⁻¹ y q) = 0)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun w : ℂ × MPt => auxMetric w.1 w.2 a b)
      (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt'))
    (hAuxDet : ∀ w ∈ ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt', (auxMetric w.1 w.2).det ≠ 0)
    (hAuxSym : ∀ ε y a b, auxMetric ε y a b = auxMetric ε y b a)
    (hAuxFlat : ∀ y ∈ ball (0 : MPt) rPt', auxMetric 0 y = FixedTangent.metric)
    (i : K5Chart) (w : P9Pt) (hw2 : ‖w 2‖ < rDir') (hw4 : ‖w 4‖ < rDir')
    (hwtube : ‖ft2RayBase i w‖ + (2 * ρ₀) * ‖ft2RayDir i w‖ < rPt')
    (hRayVel : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ v : MPt,
      metricPair (L1.auxMetric ε (L1.rayPoint ε i w t)) (deriv (L1.rayPoint ε i w) t) v =
        fderiv ℂ (fun y => L1.graph ε i y ![w 2, w 4]) (L1.rayPoint ε i w t) v) :
    (∀ t ∈ ball (0 : ℂ) ρ₀,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => L1.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
      L1.rayPoint 0 i w t = ft2RayPoint i w t ∧
      L1.rayPoint 0 i w t ∈ ball (0 : MPt) rPt' ∧
      (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => c1bOptFund L1 ρ₀ v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
      jetTrunc (N + 1) (fun ε => metricPair (auxMetric ε (L1.rayPoint ε i w t))
        (deriv (L1.rayPoint ε i w) t) (deriv (L1.rayPoint ε i w) t)) = 0 ∧
      ∀ m : Index, jetTrunc (N + 1) (fun ε =>
        deriv (fun s => deriv (L1.rayPoint ε i w) s m) t +
          christoffelAction (auxMetric ε) (L1.rayPoint ε i w t) (deriv (L1.rayPoint ε i w) t) (deriv (L1.rayPoint ε i w) t) m) = 0) ∧
    ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
      IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (ft14LightStageOptPot L1 q.1 i q.2) (fun t => c1bOptFund L1 ρ₀ q.1 i t q.2) := by
  obtain ⟨R₁, hR₁, hR₁_η, X, hX_an, hX_spec, hX_flat⟩ :=
    c1b_ray_joint_an C_sm L0 auxMetric hrDir' hρ₀_pos hη' hL0g hL0a hGrHolSm hGrFlatSm hAuxAn hAuxDet hAuxFlat i w hw2 hw4 hwtube
  have hX_spec' : ∀ q ∈ ball (0 : ℂ) R₁ ×ˢ ball w R₁, ∀ t ∈ ball (0 : ℂ) (2 * ρ₀),
      X q t ∈ ball (0 : MPt) rPt' ∧ L1.rayPoint q.1 i q.2 t = X q t := by
    rw [hL1r]; exact hX_spec
  obtain ⟨R₂, hR₂, _, hF_an, hF_ode⟩ :=
    c1b_optFund_joint_an L1 hρ₀_pos hR₁
      (fun a b => by rw [hL1a]; exact (hAuxAn a b).mono (Set.prod_mono (ball_subset_ball hR₁_η) subset_rfl))
      (fun q hq => by rw [hL1a]; exact hAuxDet q ⟨ball_subset_ball hR₁_η hq.1, hq.2⟩)
      (fun y hy => by rw [hL1a]; exact hAuxFlat y hy) i w X hX_an hX_spec'
  have hX_ball2 : ∀ t ∈ ball (0 : ℂ) ρ₀, t ∈ ball (0 : ℂ) (2 * ρ₀) := fun t ht => ball_subset_ball (by linarith) ht
  have hRP_an : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => L1.rayPoint v.1 i v.2.1 v.2.2) (0, w, t) := fun t ht => by
    have harg : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ((v.1, v.2.1), v.2.2)) (0, w, t) :=
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
    have h1 : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => X (v.1, v.2.1) v.2.2) (0, w, t) := by
      have h := c1b_comp (hX_an ((0, w), t) ⟨⟨mem_ball_self hR₁, mem_ball_self hR₁⟩, hX_ball2 t ht⟩) harg rfl
      exact h
    refine h1.congr ?_
    filter_upwards [(isOpen_ball.prod (isOpen_ball.prod isOpen_ball)).mem_nhds
      ⟨mem_ball_self hR₁, mem_ball_self hR₁, hX_ball2 t ht⟩] with v ⟨hv1, hv2, hvt⟩
    exact (hX_spec' (v.1, v.2.1) ⟨hv1, hv2⟩ v.2.2 hvt).2.symm
  have hq_w_in : (![w 2, w 4] : K5Dir) ∈ ball (0 : K5Dir) rDir' :=
    mem_ball_zero_iff.2 ((pi_norm_lt_iff (by linarith)).2 fun m => by fin_cases m <;> assumption)
  have hNG : ∀ t ∈ ball (0 : ℂ) ρ₀,
      jetTrunc (N + 1) (fun ε => metricPair (auxMetric ε (L1.rayPoint ε i w t))
        (deriv (L1.rayPoint ε i w) t) (deriv (L1.rayPoint ε i w) t)) = 0 ∧
      ∀ m : Index, jetTrunc (N + 1) (fun ε =>
        deriv (fun s => deriv (L1.rayPoint ε i w) s m) t +
          christoffelAction (auxMetric ε) (L1.rayPoint ε i w t) (deriv (L1.rayPoint ε i w) t) (deriv (L1.rayPoint ε i w) t) m) = 0 := by
    intro t ht
    have hgAn_w : AnalyticOnNhd ℂ (fun q : ℂ × MPt => ft4GraphLift C_sm.graph q.1 i q.2 ![w 2, w 4])
        (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt') := fun q hq => by
      have hgl := c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball) (fun u : MPt × K5Dir => C_sm.graph i u.1 u.2)
        (hGrHolSm i) q.1 (z := (q.2, ![w 2, w 4])) (Set.mk_mem_prod hq.2 hq_w_in)
      have harg : AnalyticAt ℂ (fun p : ℂ × MPt => (p.1, p.2, (![w 2, w 4] : K5Dir))) q :=
        analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
      have h := c1b_comp hgl harg rfl
      exact h
    have hX_s : ∀ s ∈ ball (0 : ℂ) ρ₀,
        AnalyticAt ℂ (fun p : ℂ × ℂ => L1.rayPoint p.1 i w p.2) (0, s) ∧ L1.rayPoint 0 i w s ∈ ball (0 : MPt) rPt' := fun s hs =>
      ⟨by
        have harg : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1, w, p.2)) (0, s) :=
          analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
        have h := c1b_comp (hRP_an s hs) harg rfl
        exact h,
       by rw [(hX_spec' (0, w) ⟨mem_ball_self hR₁, mem_ball_self hR₁⟩ s (hX_ball2 s hs)).2]
          exact (hX_spec' (0, w) ⟨mem_ball_self hR₁, mem_ball_self hR₁⟩ s (hX_ball2 s hs)).1⟩
    exact c1b_aux_null_geodesic auxMetric (fun ε y => ft4GraphLift C_sm.graph ε i y ![w 2, w 4]) (fun ε s => L1.rayPoint ε i w s)
      hη' hAuxAn hAuxDet hAuxSym hgAn_w (fun y hy => hEik i y hy ![w 2, w 4] hq_w_in) hX_s
      (by rwa [hL1a, hL1g] at hRayVel) ht
  refine ⟨fun t ht => ?_, Filter.eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hR₂, mem_ball_self hR₂⟩) hF_ode⟩
  have hfl_t : L1.rayPoint 0 i w t = ft2RayPoint i w t :=
    ((hX_spec' (0, w) ⟨mem_ball_self hR₁, mem_ball_self hR₁⟩ t (hX_ball2 t ht)).2).trans (hX_flat t (hX_ball2 t ht))
  have hmem_t : L1.rayPoint 0 i w t ∈ ball (0 : MPt) rPt' := by
    rw [(hX_spec' (0, w) ⟨mem_ball_self hR₁, mem_ball_self hR₁⟩ t (hX_ball2 t ht)).2]
    exact (hX_spec' (0, w) ⟨mem_ball_self hR₁, mem_ball_self hR₁⟩ t (hX_ball2 t ht)).1
  exact ⟨fun b => by
      have h := c1b_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).analyticAt (L1.rayPoint 0 i w t)) (hRP_an t ht) rfl
      exact h,
    hfl_t, hmem_t, hF_an t ht, (hNG t ht).1, (hNG t ht).2⟩

/-- Helper for Step 2-3 of `c1b_stageSucc_canonical`: build the canonical base readout `R_base`
using `c1bOptFund` and verify `FT14CanonicalReadoutData`, joint `(ε, w, t)` analyticity,
flat hit times, and modulo-`ε^(N+2)` auxiliary null-geodesic equations. -/
private theorem c1b_stageSucc_baseCan [C1bCtx] {N : ℕ} {P : GenerationPresentation}
    (C_big C_sm : GenerationStage (N + 1)) (d : ℂ → MPt → ℂ)
    {δ_sm R_sm rPt' rDir' ρ₀ η' : ℝ}
    (hP : IsGenerationPresentation P)
    (hR_sm : 1 < R_sm) (hrPt' : 0 < rPt') (hrDir' : 1 < rDir') (hRsm_dir : R_sm < rDir')
    (hρ₀_pos : 0 < ρ₀) (hη' : 0 < η')
    (hChSm : C_sm.chart = fun _ => k5Tube δ_sm R_sm)
    (hOvSm : C_sm.overlap = supplementTubeOverlap δ_sm R_sm)
    (hSameGraph : C_sm.graph = C_big.graph)
    (hFinSm : IsFiniteContactStage C_sm)
    (hPtIndSm : ∀ i j, P.independent i j → ∀ z ∈ C_sm.overlap i j, ∀ q,
      C_sm.point i j z q = generationPointFromLog (N + 1) (C_sm.logCoeff i j) i j z q)
    (hFit : FT14LightStageChartFit C_sm rPt' rDir' ρ₀)
    (hTubeFit : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      ‖w 2‖ < rDir' ∧ ‖w 4‖ < rDir' ∧ ‖ft2RayBase i w‖ + (2 * ρ₀) * ‖ft2RayDir i w‖ < rPt')
    (hLaw : FT4FiveCoordinateLaw C_sm C_sm.graph (ball (0 : MPt) rPt') rDir')
    (hAnn : FT4OverlapInAnnulus C_sm rDir')
    (hGrHolSm : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_sm.graph i u.1 u.2)
      (ball (0 : MPt) rPt' ×ˢ ball (0 : K5Dir) rDir'))
    (hGrFlatSm : ∀ i, ∀ y ∈ ball (0 : MPt) rPt', ∀ q : K5Dir, residue (N + 1) (C_sm.graph i y q) = ft2FlatScalar i y q)
    (hEik : ∀ i, ∀ y ∈ ball (0 : MPt) rPt', ∀ q ∈ ball (0 : K5Dir) rDir',
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun u : MPt × K5Dir => ft4GraphLift C_sm.graph ε i u.1 u.2)
        (trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) ε y)⁻¹ y q) = 0)
    (hDenHyp : FT14LightStageDensityHyp C_sm rPt' d)
    (hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ
      (fun w : ℂ × MPt => trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) w.1 w.2 a b)
      (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt'))
    (hAuxDet : ∀ w ∈ ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt',
      (trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) w.1 w.2).det ≠ 0)
    (hAuxSym : ∀ ε y a b, trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) ε y a b =
      trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) ε y b a)
    (hAuxFlat : ∀ y ∈ ball (0 : MPt) rPt',
      trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) 0 y = FixedTangent.metric)
    (hRawNewAn : ∀ a b : Index, AnalyticOnNhd ℂ
      (fun w : ℂ × MPt => ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) d w.1 w.2 a b)
      (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt'))
    (hRawSym : ∀ ε y a b, ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) d ε y a b =
      ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) d ε y b a)
    (hRawFlat : ∀ y ∈ ball (0 : MPt) rPt', d 0 y ^ 2 = 1 →
      ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) d 0 y = FixedTangent.metric)
    (hDetNew : ∀ ε ∈ ball (0 : ℂ) η', ∀ x ∈ ball (0 : MPt) rPt',
      d ε x ≠ 0 ∧
      (trialNineDirectionSystem (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, x)).det ≠ 0 ∧
      (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, x))).det ≠ 0) :
    ∃ R_base : SourceStageReadout,
      R_base.pointRadius = rPt' ∧ R_base.directionRadius = rDir' ∧
      R_base.lift.density = d ∧
      R_base.lift.auxMetric = trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) ∧
      R_base.lift.rawMetric = ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) d ∧
      R_base.rayDomain = (fun _ _ => ball (0 : ℂ) ρ₀) ∧
      FT14CanonicalReadoutData C_sm rPt' rDir' ρ₀ d ft14LightConstBundle R_base ∧
      (∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
        (∀ t ∈ ball (0 : ℂ) ρ₀,
          (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R_base.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
          R_base.lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
          R_base.lift.rayDir 0 i w t = (w 2, w 4) ∧
          (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R_base.lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
          jetTrunc (N + 1) (fun ε => metricPair (R_base.lift.auxMetric ε (R_base.lift.rayPoint ε i w t))
            (deriv (R_base.lift.rayPoint ε i w) t) (deriv (R_base.lift.rayPoint ε i w) t)) = 0 ∧
          ∀ m : Index, jetTrunc (N + 1) (fun ε =>
            deriv (fun s => deriv (R_base.lift.rayPoint ε i w) s m) t +
              christoffelAction (R_base.lift.auxMetric ε) (R_base.lift.rayPoint ε i w t)
                (deriv (R_base.lift.rayPoint ε i w) t) (deriv (R_base.lift.rayPoint ε i w) t) m) = 0) ∧
        ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
          IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (ft14LightStageOptPot R_base.lift q.1 i q.2)
            (fun t => R_base.lift.fundamental q.1 i t q.2)) ∧
      (∀ i j, ∀ z ∈ C_sm.overlap i j, R_base.lift.hitTime 0 i j z = ft2HitTime i j z) ∧
      ∀ i, ∀ z ∈ C_sm.chart i,
        jetTrunc (N + 1) (fun ε => R_base.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0 := by
  let fN : ℂ → MPt → K5Dir → ℂ := fun e => ft4GraphLift C_big.graph e (false, false)
  let auxMetric : ℂ → MetricField := trialMetricOfGraph fN
  let rawMetric : ℂ → MetricField := ft5RawOfAux fN d
  let ρ : K5Chart → P9Pt → ℝ := fun _ _ => ρ₀
  let L0 : RawSourceOpticalLift :=
    { raw := ft14LightBundleRaw ft14LightConstBundle (ft4PolyTransition C_sm.point)
      graph := ft4GraphLift C_sm.graph
      density := d
      auxMetric := auxMetric
      rawMetric := rawMetric
      rayPoint := fun _ _ _ _ => 0
      rayDir := fun _ _ z _ => (z 2, z 4)
      hitTime := fun _ _ _ _ => 0
      fundamental := fun _ _ _ _ => 1 }
  let rayPoint : ℂ → K5Chart → P9Pt → ℂ → MPt := ft14AbstractRayFn L0 ρ
  let hitTime : ℂ → K5Chart → K5Chart → P9Pt → ℂ := ft14AbstractHitTime L0 C_sm.point ρ
  let L1 : RawSourceOpticalLift := { L0 with rayPoint := rayPoint, hitTime := hitTime }
  let Fch : ℂ → K5Chart → ℂ → P9Pt → P57Matrix ℂ := c1bOptFund L1 ρ₀
  let Lfin : RawSourceOpticalLift := { L1 with fundamental := Fch }
  let R_base : SourceStageReadout :=
    { pointRadius := rPt'
      directionRadius := rDir'
      lift := Lfin
      rayDomain := fun _ _ => ball (0 : ℂ) ρ₀ }
  have hBuild_ch : ∀ i, ∀ z ∈ C_sm.chart i, FT14RayBuildHyp (N + 1) i L0.auxMetric (fun e => L0.graph e i) z (2 * ρ₀) :=
    fun i z hz => let hf := hFit.2.1 i z hz
      c1b_rayBuildHyp C_sm auxMetric hrDir' hρ₀_pos hη' hGrHolSm hGrFlatSm hEik hAuxAn hAuxDet
        (fun q _ => by ext a b; exact hAuxSym q.1 q.2 b a) hAuxFlat i z hf.1 hf.2.1 hf.2.2
  have hStart_ch : ∀ i, ∀ z ∈ C_sm.chart i, FT14RayStartHyp L0 i (fun _ => 2 * ρ₀) z :=
    fun i z hz => let hf := hFit.2.1 i z hz
      c1b_rayStartHyp C_sm L0 auxMetric hrDir' hρ₀_pos hη' rfl rfl hGrHolSm hGrFlatSm hAuxAn hAuxDet hAuxFlat i z hf.1 hf.2.1 hf.2.2
  have hRay_ch : ∀ i, ∀ z ∈ C_sm.chart i,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ v : MPt,
        metricPair (L1.auxMetric ε (L1.rayPoint ε i z t)) (deriv (L1.rayPoint ε i z) t) v =
        fderiv ℂ (fun y => L1.graph ε i y ![z 2, z 4]) (L1.rayPoint ε i z t) v) ∧
      (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ m : Fin 5,
        jetTrunc (N + 1) (fun ε => k5Jet1 (L1.graph ε i (L1.rayPoint ε i z t)) ![z 2, z 4] m) =
          jetTrunc (N + 1) (fun _ => z m)) := fun i z hz => by
    obtain ⟨hB11, _, hinc0⟩ := hHit.1 (hBuild_ch i z hz)
    obtain ⟨_, hvel, hinc, _⟩ := hHit.2.2.2.1 (N + 1) L1 i z (fun ε => ft14InitPoint (L0.graph ε i) i z) ρ₀ hB11
      (fun _ => rfl) hinc0
    exact ⟨hvel, hinc⟩
  obtain ⟨hov_k5, hφ0_eq⟩ := hHit.2.2.1 C_sm hP hFinSm hPtIndSm hrDir' hAnn
  have hLand_all : ∀ i j, ∀ z ∈ C_sm.overlap i j,
      hitTime 0 i j z = ft2HitTime i j z ∧
      AnalyticAt ℂ (fun ε => hitTime ε i j z) 0 ∧
      ∀ b : Index,
        jetTrunc (N + 1) (fun ε => rayPoint ε i z (hitTime ε i j z) b) =
        jetTrunc (N + 1) (fun ε => rayPoint ε j (ft4PolyTransition C_sm.point ε i j z) 0 b) := by
    intro i j z hz
    have hzc : z ∈ C_sm.chart i := (hFinSm.2.1 i j).2 hz
    obtain ⟨hz2, hz4, _⟩ := hFit.2.1 i z hzc
    have hw_ov : ft4PolyTransition C_sm.point 0 i j z ∈ C_sm.overlap j i := by
      have hres : ft4PolyTransition C_sm.point 0 i j z = fun q => residue (N + 1) (C_sm.point i j z q) :=
        funext fun q => c1b_jetLift_zero (N + 1) _
      rw [hres]; exact (hFinSm.2.2.2.2.2.1 i j z hz).1
    have hwc : ft4PolyTransition C_sm.point 0 i j z ∈ C_sm.chart j := (hFinSm.2.1 j i).2 hw_ov
    have hball_w : ft14FlatBase j (ft4PolyTransition C_sm.point 0 i j z) ∈ ball (0 : MPt) rPt' := by
      rw [hTZ.2.2.2.1, mem_ball_zero_iff]
      have hnn : 0 ≤ (2 * ρ₀) * ‖ft2RayDir j (ft4PolyTransition C_sm.point 0 i j z)‖ := mul_nonneg (by positivity) (norm_nonneg _)
      linarith [(hFit.2.1 j _ hwc).2.2]
    exact hHit.2.2.2.2 C_sm L0 rPt' rDir' ρ i j z rfl hz (fun a b => (hFinSm.2.1 a b).1) hFinSm.2.2.2.2.1
      (hov_k5 i j z hz) (hφ0_eq i j z hz) hLaw hAnn (hBuild_ch i z hzc) (hFit.2.2 i j z hz) hz2 hz4
      (hStart_ch j _ hwc) hball_w
  have hJoint_all : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      (∀ t ∈ ball (0 : ℂ) ρ₀,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
        rayPoint 0 i w t = ft2RayPoint i w t ∧
        rayPoint 0 i w t ∈ ball (0 : MPt) rPt' ∧
        (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => Fch v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
        jetTrunc (N + 1) (fun ε => metricPair (auxMetric ε (rayPoint ε i w t))
          (deriv (rayPoint ε i w) t) (deriv (rayPoint ε i w) t)) = 0 ∧
        ∀ m : Index, jetTrunc (N + 1) (fun ε =>
          deriv (fun s => deriv (rayPoint ε i w) s m) t +
            christoffelAction (auxMetric ε) (rayPoint ε i w t) (deriv (rayPoint ε i w) t) (deriv (rayPoint ε i w) t) m) = 0) ∧
      ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
        IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (ft14LightStageOptPot L1 q.1 i q.2) (fun t => Fch q.1 i t q.2) :=
    fun i w hw => let ht := hTubeFit i w hw
      c1b_stageSucc_joint_pt C_sm L0 L1 auxMetric hrDir' hρ₀_pos hη' rfl rfl rfl rfl rfl
        hGrHolSm hGrFlatSm hEik hAuxAn hAuxDet hAuxSym hAuxFlat i w ht.1 ht.2.1 ht.2.2
        (hRay_ch i w (by rw [hChSm]; exact hw)).1
  have hFund_ch : ∀ i, ∀ z ∈ C_sm.chart i, ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (ft14LightStageOptPot R_base.lift ε i z) (fun t => R_base.lift.fundamental ε i t z) :=
    fun i z hz => (continuousAt_id.prodMk continuousAt_const).eventually (hJoint_all i z (by rwa [hChSm] at hz)).2
  have hBaseSrc : IsSourceStageReadout
      { C_sm with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState R_base.lift ε i z q) } R_base := by
    refine ⟨hrPt', hrDir', ?_, ?_, ?_⟩
    · refine ⟨fun i x _ q _ => (hJTL (N + 1) (C_sm.graph i x q)).symm, fun x hx => ?_, ?_, fun x hx => ?_, fun _ _ _ _ => rfl, ?_⟩
      · refine ⟨hAuxDet (0, x) ⟨mem_ball_self hη', hx⟩, ?_, ?_⟩
        · refine (c1b_jt_congr (N + 1) ?_).trans rfl
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη')] with ε hε
          exact (c1b_trialMetric_nine_pointwise (hDetNew ε hε x hx).2.1 (hDetNew ε hε x hx).2.2).2.1
        · intro u v hu hv
          refine (c1b_jt_congr (N + 1) ?_).trans (hJC.1.2.2.2.1 (N + 1))
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη')] with ε hε
          have h9 := c1b_trialMetric_nine_pointwise (hDetNew ε hε x hx).2.1 (hDetNew ε hε x hx).2.2
          simpa only [R_base, Lfin, L1, L0, hSameGraph] using h9.2.2 u v hu hv
      · intro i j x hx q hq hz m
        have hq' : (![q 0, q 1] : K5Dir) = q := funext fun k => by fin_cases k <;> rfl
        obtain ⟨a2, a4⟩ := hAnn i j _ hz
        have n0 : ‖q 0‖ < rDir' := (norm_le_pi_norm q 0).trans_lt hq
        have n1 : ‖q 1‖ < rDir' := (norm_le_pi_norm q 1).trans_lt hq
        have hp : (q 0, q 1) ∈ p1p1Overlap rDir' i.swap j.swap := ⟨⟨n0, a2⟩, ⟨n1, a4⟩⟩
        have h := hLaw x hx i.swap j.swap (q 0, q 1) hp m
        simp only [Prod.swap_swap] at h; rw [hq'] at h; exact h
      · refine ⟨(hDenHyp x hx).2.2, fun a b => c1b_jt_congr (N + 1) ?_⟩
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη')] with ε hε
        have hdne := (hDetNew ε hε x hx).1
        change auxMetric ε x a b = d ε x ^ 2 * ((d ε x ^ 2)⁻¹ * auxMetric ε x a b)
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hdne), one_mul]
      · intro i j z hz
        have hzc : z ∈ C_sm.chart i := (hFinSm.2.1 i j).2 hz
        obtain ⟨hvel, hinc⟩ := hRay_ch i z hzc
        obtain ⟨hτ0, _, hτland⟩ := hLand_all i j z hz
        exact ⟨by show hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀; rw [hτ0, mem_ball_zero_iff]; exact hFit.2.2 i j z hz,
          (convex_ball (0 : ℂ) ρ₀).isPreconnected, hinc,
          fun t ht v => c1b_jt_congr (N + 1) (hvel.mono fun ε hε => hε t ht v), hτland, hFund_ch i z hzc⟩
    · exact fun x hx => ⟨(hDenHyp x hx).1, fun a b => hRawNewAn a b (0, x) ⟨mem_ball_self hη', hx⟩⟩
    · intro i j z hz q
      exact ⟨c1b_polyLift_analyticAt (hFinSm.2.1 i j).1 (fun w => C_sm.point i j w q) (hFinSm.2.2.2.2.1 i j q) 0 hz,
        (hJTL (N + 1) (C_sm.point i j z q)).symm⟩
  have hBaseAn : IsAnalyticSourceReadout C_sm R_base := by
    have hEvalSub : ∀ i, readoutRayEvalBase C_sm i ⊆ C_sm.chart i := fun i z hz => by
      rcases hz with h | h
      · exact h
      · obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h; exact (hFinSm.2.1 i j).2 hj
    have hRaySub : ∀ i, readoutRayBase C_sm R_base i ⊆ C_sm.chart i := fun i z hz => by
      rcases hz with h | h
      · exact hEvalSub i h
      · obtain ⟨_, ⟨j, rfl⟩, w, hw, rfl⟩ := h
        have hres : ft4PolyTransition C_sm.point 0 j i w = fun q => residue (N + 1) (C_sm.point j i w q) :=
          funext fun q => c1b_jetLift_zero (N + 1) _
        change ft4PolyTransition C_sm.point 0 j i w ∈ C_sm.chart i
        rw [hres]; exact (hFinSm.2.1 i j).2 (hFinSm.2.2.2.2.2.1 j i w hw).1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x hx q hq
      exact c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball) (fun u : MPt × K5Dir => C_sm.graph i u.1 u.2)
        (hGrHolSm i) 0 ⟨hx, mem_ball_zero_iff.2 hq⟩
    · intro i j x hx q hq hov'
      have hq' : (match R_base.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => k5DirProj (φ i j) (R_base.lift.graph 0 i x) q) ∈ ball (0 : K5Dir) rDir' := by
        have hz0 : k5Jet1 (R_base.lift.graph 0 i x) q ∈ C_sm.overlap i j := hov'
        have hφ0 := hφ0_eq i j _ hz0
        have hdir_eq : (match R_base.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => k5DirProj (φ i j) (R_base.lift.graph 0 i x) q) =
            ![k5Transition i j (k5Jet1 (R_base.lift.graph 0 i x) q) 2, k5Transition i j (k5Jet1 (R_base.lift.graph 0 i x) q) 4] := by
          show ![ft4PolyTransition C_sm.point 0 i j (k5Jet1 (R_base.lift.graph 0 i x) q) 2,
            ft4PolyTransition C_sm.point 0 i j (k5Jet1 (R_base.lift.graph 0 i x) q) 4] = _
          rw [hφ0]
        rw [hdir_eq, mem_ball_zero_iff]
        have hz0_ov : k5Jet1 (R_base.lift.graph 0 i x) q ∈ supplementTubeOverlap δ_sm R_sm i j := by
          rwa [hOvSm] at hz0
        have htr_in : k5Transition i j (k5Jet1 (R_base.lift.graph 0 i x) q) ∈ k5Tube δ_sm R_sm := hz0_ov.2.2
        exact (pi_norm_lt_iff (by linarith)).2 fun m => by
          fin_cases m <;> [exact htr_in.2.2.2.1.trans hRsm_dir; exact htr_in.2.2.2.2.trans hRsm_dir]
      exact c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball) (fun u : MPt × K5Dir => C_sm.graph j u.1 u.2)
        (hGrHolSm j) 0 ⟨hx, hq'⟩
    · exact fun x hx a b => hAuxAn a b (0, x) ⟨mem_ball_self hη', hx⟩
    · intro i z hz t ht
      have hzt : z ∈ k5Tube δ_sm R_sm := by have h := hEvalSub i hz; rwa [hChSm] at h
      have hJ := (hJoint_all i z hzt).1 t ht
      have hq_in : (![z 2, z 4] : K5Dir) ∈ ball (0 : K5Dir) rDir' :=
        mem_ball_zero_iff.2 ((pi_norm_lt_iff (by linarith)).2 fun m => by
          fin_cases m <;> [exact (hTubeFit i z hzt).1; exact (hTubeFit i z hzt).2.1])
      have harg_t : AnalyticAt ℂ (fun v : ℂ × ℂ => (v.1, z, v.2)) (0, t) :=
        analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
      exact ⟨fun b => by have h := c1b_comp (hJ.1 b) harg_t rfl; exact h,
        analyticAt_const,
        fun a' b' => by have h := c1b_comp (hJ.2.2.2.1 a' b') harg_t rfl; exact h,
        c1b_polyLift_analyticAt (isOpen_ball.prod isOpen_ball) (fun u : MPt × K5Dir => C_sm.graph i u.1 u.2)
          (hGrHolSm i) 0 ⟨hJ.2.2.1, hq_in⟩,
        fun a b => hAuxAn a b (0, R_base.lift.rayPoint 0 i z t) ⟨mem_ball_self hη', hJ.2.2.1⟩⟩
    · intro i z hz
      have hzt : z ∈ k5Tube δ_sm R_sm := by have h := hRaySub i hz; rwa [hChSm] at h
      have hJ := (hJoint_all i z hzt).1 0 (mem_ball_self hρ₀_pos)
      exact ⟨hJ.1, (hDenHyp _ hJ.2.2.1).1⟩
    · intro i j z hz
      exact ⟨(hLand_all i j z hz).2.1, analyticAt_const, fun _ _ => analyticAt_const⟩
    · intro i z _ q
      exact ⟨fun _ => analyticAt_const, analyticAt_const, analyticAt_const, analyticAt_const⟩
  have hBaseCan : FT14CanonicalReadoutData C_sm rPt' rDir' ρ₀ d ft14LightConstBundle R_base :=
    ⟨rfl, rfl, rfl, rfl, rfl,
      by show auxMetric = _; dsimp only [auxMetric, fN]; rw [hSameGraph],
      by show rawMetric = _; dsimp only [rawMetric, fN]; rw [hSameGraph],
      rfl, rfl, hBaseSrc, hBaseAn, hRawSym, hRawFlat,
      fun i j z hz => (hLand_all i j z hz).1, fun i z hz => by
        have hfl := ((hJoint_all i z (by rwa [hChSm] at hz)).1 0 (mem_ball_self hρ₀_pos)).2.1
        simpa only [ft2RayPoint, zero_smul, add_zero] using hfl, hFund_ch⟩
  have hSlice_ch : ∀ i, ∀ z ∈ C_sm.chart i,
      jetTrunc (N + 1) (fun ε => R_base.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0 := by
    intro i z hz
    obtain ⟨hB11, _, _⟩ := hHit.1 (hBuild_ch i z hz)
    rcases hB11 with ⟨c, m0, ℓ, R0, r0, r, sθ, hR0, hrlt, _, hsθ, hgD, hauxD, hauxDet, hauxSym, haux0, hg0, hx0D, hbd, _⟩
    have hgD_θ : DifferentiableOn ℂ (fun q : ℂ × MPt => L0.graph q.1 i q.2 ![z 2, z 4]) (ball (0 : ℂ) R0 ×ˢ ball c r0) :=
      hgD.comp (differentiableOn_fst.prodMk (differentiableOn_snd.prodMk (differentiableOn_const _)))
        (fun _ h => ⟨h.1, h.2, mem_ball_self hsθ⟩)
    obtain ⟨R_s, hRs_pos, _, _, hRs_sol⟩ := hCore.2.2.2.2.1 L0.auxMetric (fun e => L0.graph e i) ![z 2, z 4]
      (fun ε => ft14InitPoint (L0.graph ε i) i z) c m0 ℓ hR0 hrlt hρ₀_pos hgD_θ hauxD hauxDet hauxSym haux0 hg0 hx0D hbd
    refine (c1b_jt_congr (N + 1) ?_).trans (hJC.1.2.2.2.1 (N + 1))
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hRs_pos)] with ε hε
    have h0 := (hRs_sol ε hε).1
    change ft11Sel (ft9RayFieldOf (L0.auxMetric ε) (L0.graph ε i) ![z 2, z 4])
      (ft14InitPoint (L0.graph ε i) i z) (2 * ρ₀) 0 (p1Other i.2, p1Other i.1) = 0
    rw [h0]
    rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft14InitPoint, ft14FlatBase, ft14tFlatShift, p1Hat, p1Other]
  refine ⟨R_base, rfl, rfl, rfl, rfl, rfl, rfl, hBaseCan, fun i w hw => ?_, fun i j z hz => (hLand_all i j z hz).1, hSlice_ch⟩
  have hJ := hJoint_all i w hw
  exact ⟨fun t ht => ⟨(hJ.1 t ht).1, (hJ.1 t ht).2.1, rfl, (hJ.1 t ht).2.2.2.1, (hJ.1 t ht).2.2.2.2.1, (hJ.1 t ht).2.2.2.2.2⟩, hJ.2⟩

/-- Step 1 of `c1b_stageSucc_canonical`: verify auxiliary/raw analyticity, tube fit, five-coordinate law,
eikonal equation, density hypothesis, and construct the canonical base readout `R_base`. -/
private theorem c1b_stageSucc_prep [C1bCtx] {N : ℕ} {P : GenerationPresentation}
    (C_big C_sm : GenerationStage (N + 1)) (R_old : SourceStageReadout)
    {δ₀ R₀ rPt₀ rDir₀ η₀ δ_sm R_sm rPt' rDir' ρ₀ η' : ℝ}
    (hP : IsGenerationPresentation P)
    (hδ₀ : 0 < δ₀) (hR₀ : 1 < R₀) (_hrDir₀ : 1 < rDir₀) (hη₀ : 0 < η₀)
    (hδ_sm : 0 < δ_sm) (hR_sm : 1 < R_sm) (hrPt' : 0 < rPt') (hrPt_le : rPt' ≤ rPt₀)
    (hrDir' : 1 < rDir') (hrDir_R₀ : rDir' < R₀) (hrDir_le : rDir' ≤ rDir₀)
    (hRsm_dir : R_sm < rDir') (hρ₀ : ρ₀ = (2 + R_sm) * δ_sm)
    (h3rPt : (1 + rDir') * rPt' ≤ δ₀) (hfit_ineq : (1 + R_sm) * δ_sm + (2 * ρ₀) * R_sm ^ 2 < rPt')
    (hη' : 0 < η') (hη'_le : η' ≤ η₀)
    (hRold_rad : rPt₀ ≤ R_old.pointRadius ∧ rDir₀ ≤ R_old.directionRadius)
    (hOvBig : ∀ i j, supplementTubeOverlap δ₀ R₀ i j ⊆ C_big.overlap i j)
    (hChSm : C_sm.chart = fun _ => k5Tube δ_sm R_sm)
    (hOvSm : C_sm.overlap = supplementTubeOverlap δ_sm R_sm)
    (hSameData : C_sm.logCoeff = C_big.logCoeff ∧ C_sm.point = C_big.point ∧
      C_sm.graph = C_big.graph ∧ C_sm.density = C_big.density)
    (hSrcOld : IsSourceStageReadout C_big R_old)
    (hAnOld : IsAnalyticSourceReadout C_big R_old)
    (hFinBig : IsFiniteContactStage C_big) (hFinSm : IsFiniteContactStage C_sm)
    (hPtIndSm : ∀ i j, P.independent i j → ∀ z ∈ C_sm.overlap i j, ∀ q,
      C_sm.point i j z q = generationPointFromLog (N + 1) (C_sm.logCoeff i j) i j z q)
    (hPtIndBig : ∀ i j, P.independent i j → ∀ z ∈ C_big.overlap i j, ∀ q,
      C_big.point i j z q = generationPointFromLog (N + 1) (C_big.logCoeff i j) i j z q)
    (hPtFlatBig : ∀ i j, ∀ z ∈ C_big.overlap i j, (fun q => residue (N + 1) (C_big.point i j z q)) = k5Transition i j z)
    (hLogsBig : ∀ i j, P.independent i j → ∀ m < N + 1, ∀ y ∈ C_big.overlap j i, AnalyticAt ℂ (C_big.logCoeff i j (m + 1)) y)
    (hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_big.graph i u.1 u.2)
      (ball (0 : MPt) rPt₀ ×ˢ ball (0 : K5Dir) rDir₀))
    (hGrFlat : ∀ x ∈ ball (0 : MPt) rPt₀, ∀ i q, residue (N + 1) (C_big.graph i x q) = ft2FlatScalar i x q)
    (hGrFour : ∀ x ∈ ball (0 : MPt) rPt₀, ∀ a₁ b₁ : Bool,
      C_big.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))
    (hDenOldAn : AnalyticOnNhd ℂ (fun w : ℂ × MPt => R_old.lift.density w.1 w.2)
      (ball (0 : ℂ) η₀ ×ˢ ball (0 : MPt) rPt₀))
    (hDenFlat : ∀ x ∈ ball (0 : MPt) rPt₀, R_old.lift.density 0 x = 1)
    (hRawNewAn : ∀ a b : Index, AnalyticOnNhd ℂ
      (fun w : ℂ × MPt => ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) R_old.lift.density w.1 w.2 a b)
      (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt'))
    (hDetNew : ∀ ε ∈ ball (0 : ℂ) η', ∀ x ∈ ball (0 : MPt) rPt',
      R_old.lift.density ε x ≠ 0 ∧
      (trialNineDirectionSystem (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, x)).det ≠ 0 ∧
      (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, x))).det ≠ 0) :
    ∃ R_base : SourceStageReadout,
      R_base.pointRadius = rPt' ∧ R_base.directionRadius = rDir' ∧
      R_base.lift.density = R_old.lift.density ∧
      R_base.lift.rawMetric = ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) R_old.lift.density ∧
      R_base.rayDomain = (fun _ _ => ball (0 : ℂ) ρ₀) ∧
      FT14LightStageGraphHyp P C_sm rPt' rDir' ρ₀ ∧
      FT14LightStageDensityHyp C_sm rPt' R_old.lift.density ∧
      FT14CanonicalReadoutData C_sm rPt' rDir' ρ₀ R_old.lift.density ft14LightConstBundle R_base ∧
      (∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
        ‖w 2‖ < rDir' ∧ ‖w 4‖ < rDir' ∧ ‖ft2RayBase i w‖ + (2 * ρ₀) * ‖ft2RayDir i w‖ < rPt') ∧
      (∀ a b : Index, AnalyticOnNhd ℂ
        (fun w : ℂ × MPt => trialMetricOfGraph (fun e => ft4GraphLift C_big.graph e (false, false)) w.1 w.2 a b)
        (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt')) ∧
      (∀ ε y a b, ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) R_old.lift.density ε y a b =
        ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) R_old.lift.density ε y b a) ∧
      (∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
        (∀ t ∈ ball (0 : ℂ) ρ₀,
          (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R_base.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
          R_base.lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
          R_base.lift.rayDir 0 i w t = (w 2, w 4) ∧
          (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R_base.lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
          jetTrunc (N + 1) (fun ε => metricPair (R_base.lift.auxMetric ε (R_base.lift.rayPoint ε i w t))
            (deriv (R_base.lift.rayPoint ε i w) t) (deriv (R_base.lift.rayPoint ε i w) t)) = 0 ∧
          ∀ m : Index, jetTrunc (N + 1) (fun ε =>
            deriv (fun s => deriv (R_base.lift.rayPoint ε i w) s m) t +
              christoffelAction (R_base.lift.auxMetric ε) (R_base.lift.rayPoint ε i w t)
                (deriv (R_base.lift.rayPoint ε i w) t) (deriv (R_base.lift.rayPoint ε i w) t) m) = 0) ∧
        ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
          IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (ft14LightStageOptPot R_base.lift q.1 i q.2)
            (fun t => R_base.lift.fundamental q.1 i t q.2)) ∧
      (∀ i j, ∀ z ∈ C_sm.overlap i j, R_base.lift.hitTime 0 i j z = ft2HitTime i j z) ∧
      ∀ i, ∀ z ∈ C_sm.chart i,
        jetTrunc (N + 1) (fun ε => R_base.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0 := by
  have hρ₀_pos : 0 < ρ₀ := by rw [hρ₀]; positivity
  let fN : ℂ → MPt → K5Dir → ℂ := fun e => ft4GraphLift C_big.graph e (false, false)
  let d : ℂ → MPt → ℂ := R_old.lift.density
  let auxMetric : ℂ → MetricField := trialMetricOfGraph fN
  let rawMetric : ℂ → MetricField := ft5RawOfAux fN d
  have hAuxAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun w : ℂ × MPt => auxMetric w.1 w.2 a b)
      (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt') := fun a b w hw => by
    have hd_at := hDenOldAn w ⟨ball_subset_ball hη'_le hw.1, ball_subset_ball hrPt_le hw.2⟩
    have hd2_at : AnalyticAt ℂ (fun v : ℂ × MPt => d v.1 v.2 ^ 2) w :=
      (hd_at.fun_mul hd_at).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
    refine (hd2_at.fun_mul (hRawNewAn a b w hw)).congr ?_
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hw] with v hv
    have hdne := (hDetNew v.1 hv.1 v.2 hv.2).1
    change d v.1 v.2 ^ 2 * ((d v.1 v.2 ^ 2)⁻¹ * auxMetric v.1 v.2 a b) = auxMetric v.1 v.2 a b
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hdne), one_mul]
  have hAuxDet : ∀ w ∈ ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt', (auxMetric w.1 w.2).det ≠ 0 := fun w hw => by
    have h := (hDetNew w.1 hw.1 w.2 hw.2).2.2
    show (trialUnpack (trialNineDirectionCoefficients fN (w.1, w.2)))⁻¹.det ≠ 0
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero h
  have hAuxSym : ∀ ε y a b, auxMetric ε y a b = auxMetric ε y b a := fun ε y a b => hJC.2.2.1 fN ε y a b
  have hAuxFlat : ∀ y ∈ ball (0 : MPt) rPt', auxMetric 0 y = FixedTangent.metric := fun y hy =>
    c1b_trialMetric_zero_eq (ball_subset_ball hrPt_le hy)
      (fun x hx q => (c1b_jetLift_zero (N + 1) _).trans (hGrFlat x hx (false, false) q))
      (hDetNew 0 (mem_ball_self hη') y hy).2.1
  have hRawSym : ∀ ε y a b, rawMetric ε y a b = rawMetric ε y b a := fun ε y a b => by
    change ((d ε y ^ 2)⁻¹ : ℂ) * auxMetric ε y a b = ((d ε y ^ 2)⁻¹ : ℂ) * auxMetric ε y b a
    rw [hAuxSym]
  have hRawFlat : ∀ y ∈ ball (0 : MPt) rPt', d 0 y ^ 2 = 1 → rawMetric 0 y = FixedTangent.metric := fun y hy hd1 => by
    dsimp only [rawMetric, ft5RawOfAux]; rw [hd1, inv_one, one_smul]; exact hAuxFlat y hy
  obtain ⟨hFit, hTubeFit⟩ := c1b_chartFit_of_tube C_sm hδ_sm hR_sm hRsm_dir hρ₀ hfit_ineq hChSm hOvSm
  have hLaw : FT4FiveCoordinateLaw C_sm C_sm.graph (ball (0 : MPt) rPt') rDir' :=
    c1b_fiveCoordLaw C_big C_sm R_old hδ₀ hR₀ hrPt' hrPt_le hrDir' hrDir_R₀ hrDir_le h3rPt hRold_rad
      hOvBig hSameData.2.2.1 hSameData.2.1 hSrcOld hAnOld hGrFlat hGrHol hFinBig hPtFlatBig
  have hAnn : FT4OverlapInAnnulus C_sm rDir' := fun i j z hz =>
    c1b_annulus_of_overlap hR_sm hRsm_dir.le i j (by rwa [hOvSm] at hz)
  have hGrHolSm : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_sm.graph i u.1 u.2)
      (ball (0 : MPt) rPt' ×ˢ ball (0 : K5Dir) rDir') := fun i k => by
    rw [hSameData.2.2.1]; exact (hGrHol i k).mono (Set.prod_mono (ball_subset_ball hrPt_le) (ball_subset_ball hrDir_le))
  have hGrFlatSm : ∀ i, ∀ y ∈ ball (0 : MPt) rPt', ∀ q : K5Dir, residue (N + 1) (C_sm.graph i y q) = ft2FlatScalar i y q :=
    fun i y hy q => by rw [hSameData.2.2.1]; exact hGrFlat y (ball_subset_ball hrPt_le hy) i q
  have hEik : ∀ i, ∀ y ∈ ball (0 : MPt) rPt', ∀ q ∈ ball (0 : K5Dir) rDir',
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun u : MPt × K5Dir => ft4GraphLift C_sm.graph ε i u.1 u.2) (auxMetric ε y)⁻¹ y q) = 0 := by
    have hLawBig : FT4FiveCoordinateLaw C_big C_big.graph (ball (0 : MPt) rPt') rDir' := by
      unfold FT4FiveCoordinateLaw at hLaw ⊢
      simpa only [hSameData.2.1, hSameData.2.2.1] using hLaw
    have hE := c1b_eik_zero C_big hP hFinBig hrPt' hrDir' hη' hPtFlatBig hLogsBig hPtIndBig
      (fun i k => (hGrHol i k).mono (Set.prod_mono (ball_subset_ball hrPt_le) (ball_subset_ball hrDir_le)))
      (fun x hx i q => hGrFlat x (ball_subset_ball hrPt_le hx) i q)
      (fun x hx a₁ b₁ => hGrFour x (ball_subset_ball hrPt_le hx) a₁ b₁)
      hLawBig
      (fun x hx σ τ p hp => hOvBig σ.swap τ.swap (c1b_flat_k5Jet1_mem_overlap hδ₀ hR₀ hrDir' hrDir_R₀ h3rPt hx hp))
      hAuxAn hAuxDet
    intro i y hy q hq; rw [hSameData.2.2.1]; exact hE i y hy q hq
  have hEik_sm : ∀ i, ∀ y ∈ ball (0 : MPt) rPt', ∀ q ∈ ball (0 : K5Dir) rDir',
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun u : MPt × K5Dir => ft4GraphLift C_sm.graph ε i u.1 u.2)
        (trialMetricOfGraph (fun e => ft4GraphLift C_sm.graph e (false, false)) ε y)⁻¹ y q) = 0 := by
    intro i y hy q hq
    have h := hEik i y hy q hq
    dsimp only [auxMetric, fN] at h
    rw [hSameData.2.2.1] at h ⊢
    exact h
  have hGraphHyp : FT14LightStageGraphHyp P C_sm rPt' rDir' ρ₀ :=
    ⟨hFinSm, hPtIndSm, hrPt', hrDir', hLaw, hAnn, hGrHolSm, hGrFlatSm, hEik_sm, hFit⟩
  have hDenHyp : FT14LightStageDensityHyp C_sm rPt' d := fun x hx =>
    ⟨hDenOldAn (0, x) ⟨mem_ball_self hη₀, ball_subset_ball hrPt_le hx⟩,
     by dsimp only [d]; rw [hDenFlat x (ball_subset_ball hrPt_le hx)]; exact one_ne_zero,
     by rw [hSameData.2.2.2]; exact (hSrcOld.2.2.1.2.2.2.1 x (ball_subset_ball (hrPt_le.trans hRold_rad.1) hx)).1⟩
  obtain ⟨R_base, hR_pt, hR_dir, hR_den, _, hR_raw, hR_dom, hBaseCan, hJointBase, hHitBase, hSliceBase⟩ :=
    c1b_stageSucc_baseCan C_big C_sm d hP hR_sm hrPt' hrDir' hRsm_dir hρ₀_pos hη'
      hChSm hOvSm hSameData.2.2.1 hFinSm hPtIndSm hFit hTubeFit hLaw hAnn hGrHolSm hGrFlatSm hEik
      hDenHyp hAuxAn hAuxDet hAuxSym hAuxFlat hRawNewAn hRawSym hRawFlat hDetNew
  exact ⟨R_base, hR_pt, hR_dir, hR_den, hR_raw, hR_dom, hGraphHyp, hDenHyp, hBaseCan, hTubeFit,
    hAuxAn, hRawSym, hJointBase, hHitBase, hSliceBase⟩

/-- Build the canonical strict V2 readout `R_can` for stage `N + 1` at a fixed parameter `p ∈ U₀`,
with `R_can.lift.density = R_old.lift.density`, `R_can.lift.rawMetric = ft5RawOfAux ...`,
joint `(ε, w, t)` analyticity of `rayPoint` and `fundamental`, uniform optical ODE, flat hit times,
and modulo-`ε^(N+2)` auxiliary null-geodesic equations on `ball 0 ρ₀`. -/
private theorem c1b_stageSucc_canonical [C1bCtx] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (a_in : OriginalInputRep)
    (C_big C_sm : GenerationStage (N + 1)) (R_old : SourceStageReadout)
    {δ₀ R₀ rPt₀ rDir₀ η₀ δ_sm R_sm rPt' rDir' ρ₀ η' : ℝ}
    (hP : IsGenerationPresentation P)
    (hδ₀ : 0 < δ₀) (hR₀ : 1 < R₀) (_hrPt₀ : 0 < rPt₀) (hrDir₀ : 1 < rDir₀) (hη₀ : 0 < η₀)
    (hδ_sm : 0 < δ_sm) (hR_sm : 1 < R_sm) (hrPt' : 0 < rPt') (hrPt_le : rPt' ≤ rPt₀)
    (hrDir' : 1 < rDir') (hrDir_R₀ : rDir' < R₀) (hrDir_le : rDir' ≤ rDir₀)
    (hRsm_dir : R_sm < rDir') (hρ₀ : ρ₀ = (2 + R_sm) * δ_sm)
    (h3rPt : (1 + rDir') * rPt' ≤ δ₀) (hfit_ineq : (1 + R_sm) * δ_sm + (2 * ρ₀) * R_sm ^ 2 < rPt')
    (hη' : 0 < η') (hη'_le : η' ≤ η₀)
    (hRold_rad : rPt₀ ≤ R_old.pointRadius ∧ rDir₀ ≤ R_old.directionRadius)
    (hOvBig : ∀ i j, supplementTubeOverlap δ₀ R₀ i j ⊆ C_big.overlap i j)
    (hChSm : C_sm.chart = fun _ => k5Tube δ_sm R_sm)
    (hOvSm : C_sm.overlap = supplementTubeOverlap δ_sm R_sm)
    (hSameData : C_sm.logCoeff = C_big.logCoeff ∧ C_sm.point = C_big.point ∧
      C_sm.graph = C_big.graph ∧ C_sm.density = C_big.density)
    (hCorrOld : IsCorrectedSourceStage Λ a_in C_big R_old)
    (hAnOld : IsAnalyticSourceReadout C_big R_old)
    (hMarkOld : IsSec5ReadoutMarked (N + 1) R_old)
    (hFinBig : IsFiniteContactStage C_big) (hFinSm : IsFiniteContactStage C_sm)
    (hPtIndSm : ∀ i j, P.independent i j → ∀ z ∈ C_sm.overlap i j, ∀ q,
      C_sm.point i j z q = generationPointFromLog (N + 1) (C_sm.logCoeff i j) i j z q)
    (hPtIndBig : ∀ i j, P.independent i j → ∀ z ∈ C_big.overlap i j, ∀ q,
      C_big.point i j z q = generationPointFromLog (N + 1) (C_big.logCoeff i j) i j z q)
    (hCubicSm : ∀ i j m, C_sm.logCoeff i j m ∈ k5CubicGauge (C_sm.overlap j i))
    (hPtFlatBig : ∀ i j, ∀ z ∈ C_big.overlap i j, (fun q => residue (N + 1) (C_big.point i j z q)) = k5Transition i j z)
    (hLogsBig : ∀ i j, P.independent i j → ∀ m < N + 1, ∀ y ∈ C_big.overlap j i, AnalyticAt ℂ (C_big.logCoeff i j (m + 1)) y)
    (hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => C_big.graph i u.1 u.2)
      (ball (0 : MPt) rPt₀ ×ˢ ball (0 : K5Dir) rDir₀))
    (hGrFlat : ∀ x ∈ ball (0 : MPt) rPt₀, ∀ i q, residue (N + 1) (C_big.graph i x q) = ft2FlatScalar i x q)
    (hGrFour : ∀ x ∈ ball (0 : MPt) rPt₀, ∀ a₁ b₁ : Bool,
      C_big.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))
    (hRawOldAn : ∀ a b : Index, AnalyticOnNhd ℂ (fun w : ℂ × MPt => R_old.lift.rawMetric w.1 w.2 a b)
      (ball (0 : ℂ) η₀ ×ˢ ball (0 : MPt) rPt₀))
    (hDenOldAn : AnalyticOnNhd ℂ (fun w : ℂ × MPt => R_old.lift.density w.1 w.2)
      (ball (0 : ℂ) η₀ ×ˢ ball (0 : MPt) rPt₀))
    (hDenFlat : ∀ x ∈ ball (0 : MPt) rPt₀, R_old.lift.density 0 x = 1)
    (hRawNewAn : ∀ a b : Index, AnalyticOnNhd ℂ
      (fun w : ℂ × MPt => ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) R_old.lift.density w.1 w.2 a b)
      (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt'))
    (hDetNew : ∀ ε ∈ ball (0 : ℂ) η', ∀ x ∈ ball (0 : MPt) rPt',
      R_old.lift.density ε x ≠ 0 ∧
      (trialNineDirectionSystem (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, x)).det ≠ 0 ∧
      (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift C_big.graph e (false, false)) (ε, x))).det ≠ 0) :
    ∃ R_can : SourceStageReadout,
      let C_can : GenerationStage (N + 1) :=
        { C_sm with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState R_can.lift ε i z q) }
      R_can.pointRadius = rPt' ∧ R_can.directionRadius = rDir' ∧
      R_can.lift.density = R_old.lift.density ∧
      R_can.lift.rawMetric = ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) R_old.lift.density ∧
      IsStrictCorrectedSourceStageV2 Λ a_in C_can R_can ∧
      IsAnalyticSourceReadout C_can R_can ∧
      IsSec5ReadoutMarked (N + 1) R_can ∧
      FT14LightStageChartFit C_can rPt' rDir' ρ₀ ∧
      (∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
        ball (0 : ℂ) ρ₀ ⊆ R_can.rayDomain i w ∧
        ‖w 2‖ < rDir' ∧ ‖w 4‖ < rDir' ∧
        ‖ft2RayBase i w‖ + (2 * ρ₀) * ‖ft2RayDir i w‖ < rPt' ∧
        (∀ t ∈ ball (0 : ℂ) ρ₀,
          (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R_can.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
          R_can.lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
          R_can.lift.rayDir 0 i w t = (w 2, w 4) ∧
          (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R_can.lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
          jetTrunc (N + 1) (fun ε => metricPair (R_can.lift.auxMetric ε (R_can.lift.rayPoint ε i w t))
            (deriv (R_can.lift.rayPoint ε i w) t) (deriv (R_can.lift.rayPoint ε i w) t)) = 0 ∧
          ∀ m : Index, jetTrunc (N + 1) (fun ε =>
            deriv (fun s => deriv (R_can.lift.rayPoint ε i w) s m) t +
              christoffelAction (R_can.lift.auxMetric ε) (R_can.lift.rayPoint ε i w t)
                (deriv (R_can.lift.rayPoint ε i w) t) (deriv (R_can.lift.rayPoint ε i w) t) m) = 0) ∧
        ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
          IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (ft14LightStageOptPot R_can.lift q.1 i q.2)
            (fun t => R_can.lift.fundamental q.1 i t q.2)) ∧
      (∀ i j, ∀ z ∈ C_can.overlap i j, R_can.lift.hitTime 0 i j z = ft2HitTime i j z) ∧
      ∀ i, ∀ z ∈ C_can.chart i,
        jetTrunc (N + 1) (fun ε => R_can.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0 := by
  let rawMetric : ℂ → MetricField := ft5RawOfAux (fun e => ft4GraphLift C_big.graph e (false, false)) R_old.lift.density
  obtain ⟨R_base, hR_pt, hR_dir, hR_den, hR_raw, hR_dom, hGraphHyp, hDenHyp, hBaseCan, hTubeFit,
      hAuxAn, hRawSym, hJointBase, hHitBase, hSliceBase⟩ :=
    c1b_stageSucc_prep C_big C_sm R_old hP hδ₀ hR₀ hrDir₀ hη₀ hδ_sm hR_sm hrPt' hrPt_le hrDir' hrDir_R₀
      hrDir_le hRsm_dir hρ₀ h3rPt hfit_ineq hη' hη'_le hRold_rad hOvBig hChSm hOvSm hSameData
      hCorrOld.1 hAnOld hFinBig hFinSm hPtIndSm hPtIndBig hPtFlatBig hLogsBig hGrHol hGrFlat hGrFour
      hDenOldAn hDenFlat hRawNewAn hDetNew
  have hMetCong := c1b_metric_congr C_big R_old hrPt' hrPt_le hrDir₀ hη₀ hη' hη'_le hRold_rad
    hCorrOld.1 hAnOld hMarkOld (hGrHol (false, false)) (fun x hx q => hGrFlat x hx (false, false) q)
    hRawOldAn hDenOldAn hDenFlat hAuxAn hDetNew
  have hCurv := c1b_curv_and_records Λ a_in C_big R_old hrPt' hη₀ hη' (hrPt_le.trans hRold_rad.1)
    hCorrOld hMarkOld (fun a b => (hRawOldAn a b).mono (Set.prod_mono subset_rfl (ball_subset_ball hrPt_le)))
    rawMetric hRawNewAn hRawSym
    (fun x hx => ⟨(hMetCong x hx).2.1, (hMetCong x hx).2.2⟩)
  have hRicBase : ∀ x ∈ ball (0 : MPt) rPt', ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationRicci (R_base.lift.rawMetric ε) x b c) =
      jetTrunc (N + 1) (fun ε => (ε * Λ) * R_base.lift.rawMetric ε x b c) := by
    rw [hR_raw]; exact hCurv.1
  obtain ⟨B_next, hBc, _, hSrcCan, hAnCan, hMultCan, hSelCan, hAffCan⟩ :=
    hTrAff Λ C_sm R_old.lift.density R_base hP hGraphHyp hCubicSm hDenHyp hBaseCan hRicBase
  let R_can := ft14LightRebundle B_next (ft4PolyTransition C_sm.point) R_base
  let C_can : GenerationStage (N + 1) :=
    { C_sm with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState R_can.lift ε i z q) }
  have hSch0 : ∀ x ∈ ball (0 : MPt) rPt', ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R_base.lift.rawMetric ε) x b c) = 0 :=
    hOpt.2 Λ C_sm R_old.lift.density ft14LightConstBundle R_base hDenHyp hBaseCan hRicBase
  have hSch0_sm : ∀ x ∈ ball (0 : MPt) rPt', ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift C_sm.graph e (false, false)) R_old.lift.density ε) x b c) = 0 := by
    intro x hx b c; rw [hSameData.2.2.1]; rw [← hR_raw]; exact hSch0 x hx b c
  have hDef0 : ∀ i j, ∀ z ∈ C_can.overlap i j, ∀ q : Fin 2,
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect R_can.lift ε i j z q) = 0 := by
    have hSM := (hSMult.2.2.2.2 C_sm C_sm.density R_old.lift.density hP hGraphHyp hCubicSm hDenHyp hSch0_sm R_base hBaseCan).2.2
    intro i j z hz q
    have heq : (fun ε => finiteSourceOpticalDefect R_can.lift ε i j z q) =
        fun ε => finiteSourceOpticalDefect (ft14LightRebundle { ft14LightConstBundle with c := strictContactMultiplier C_sm }
          (ft4PolyTransition C_sm.point) R_base).lift ε i j z q := by
      funext ε; unfold finiteSourceOpticalDefect finiteSourceOpticalMatrix finiteSourceState
      simp only [R_can, ft14LightRebundle, ft14LightBundleRaw, hBc]
    rw [heq]; exact hSM i j z hz q
  have hDen0 : C_can.density 0 = 1 := by
    change C_sm.density 0 = 1; rw [hSameData.2.2.2]; exact hCorrOld.2.2.2.2.1
  have hRawOptCan : IsRawFiniteOpticalReadout C_can R_can.pointRadius R_can.directionRadius R_can.lift R_can.rayDomain := by
    refine ⟨hSrcCan.2.2.1, ?_, hDef0⟩
    have h1 := (hDenHyp 0 (mem_ball_self hrPt')).2.2
    change jetTrunc (N + 1) (fun ε => R_base.lift.density ε 0) = 1
    rw [hR_den, ← h1]; exact hDen0
  have hCorrCan : IsCorrectedSourceStage Λ a_in C_can R_can :=
    ⟨hSrcCan, hRawOptCan, hSelCan.1.1, hAffCan.1.1, hDen0,
      by change ∀ x ∈ ball (0 : MPt) R_base.pointRadius, _; rw [hR_pt]; simpa only [R_can, ft14LightRebundle, hR_raw] using hCurv.1,
      by simpa only [R_can, ft14LightRebundle, hR_raw] using hCurv.2.1⟩
  have hMarkCan : IsSec5ReadoutMarked (N + 1) R_can := by
    unfold IsSec5ReadoutMarked
    simpa only [R_can, ft14LightRebundle, hR_raw] using hCurv.2.2
  refine ⟨R_can, hR_pt, hR_dir, hR_den, hR_raw,
    ⟨hCorrCan, hMultCan, hSelCan, hAffCan⟩, hAnCan, hMarkCan, hGraphHyp.2.2.2.2.2.2.2.2.2, fun i w hw => ?_,
    fun i j z hz => hHitBase i j z hz, fun i z hz => hSliceBase i z hz⟩
  have htf := hTubeFit i w hw
  have hJ := hJointBase i w hw
  refine ⟨by change ball (0 : ℂ) ρ₀ ⊆ R_base.rayDomain i w; rw [hR_dom], htf.1, htf.2.1, htf.2.2,
    fun t ht => hJ.1 t ht, hJ.2⟩


/-! ### Part 5: Monotone radii, tube shrinking, transcript splice, and public theorem -/

private noncomputable def c1bMonoMin (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => min (c1bMonoMin f n) (f (n + 1))

private theorem c1bMonoMin_le (f : ℕ → ℝ) : ∀ n, c1bMonoMin f n ≤ f n
  | 0 => le_rfl
  | _ + 1 => min_le_right _ _

private theorem c1bMonoMin_anti (f : ℕ → ℝ) (n : ℕ) : c1bMonoMin f (n + 1) ≤ c1bMonoMin f n :=
  min_le_left _ _

private theorem c1bMonoMin_gt {c : ℝ} {f : ℕ → ℝ} (hf : ∀ n, c < f n) : ∀ n, c < c1bMonoMin f n
  | 0 => hf 0
  | n + 1 => lt_min (c1bMonoMin_gt hf n) (hf (n + 1))

private theorem c1b_stage_trialCauchy_irrel {M : ℕ} (Λ : ℂ) (a_in : OriginalInputRep)
    (C : GenerationStage M) (R : SourceStageReadout) {rPt rDir ρ₀ : ℝ}
    (tc : K5Chart → P9Pt → Fin 2 → JetAlgebra M) :
    let C' : GenerationStage M := { C with trialCauchy := tc }
    (IsStrictCorrectedSourceStageV2 Λ a_in C R → IsStrictCorrectedSourceStageV2 Λ a_in C' R) ∧
    (IsAnalyticSourceReadout C R → IsAnalyticSourceReadout C' R) ∧
    (FT14LightStageChartFit C rPt rDir ρ₀ → FT14LightStageChartFit C' rPt rDir ρ₀) := by
  intro C'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold IsStrictCorrectedSourceStageV2 IsCorrectedSourceStage IsSourceStageReadout
      IsRawIncidenceOpticalReadout IsRawFiniteOpticalReadout IsSourceSelectedTractor
      IsSourceAffineOverlap IsStrictSourceContactMultiplierV2 IsStrictSourceContactMultiplier
      IsStrictSourceSelectedTractorV2 IsStrictSourceSelectedTractor
      IsStrictSourceAffineOverlapV2 IsStrictSourceAffineOverlap
      readoutRayEvalBase at h ⊢
    exact h
  · unfold IsAnalyticSourceReadout readoutRayBase readoutRayEvalBase at h ⊢
    exact h
  · unfold FT14LightStageChartFit at h ⊢
    exact h

private noncomputable def c1bSpliceTranscript {k : ℕ} (E₁ : Sec5ExecutionTranscript k)
    (U₀ : Set (GenerationParam k)) (R_can : (N : ℕ) → GenerationParam k → SourceStageReadout) :
    Sec5ExecutionTranscript k :=
  let cauchy_can : (N : ℕ) → GenerationParam k → K5Chart → P9Pt → Fin 2 → JetAlgebra N := fun N p =>
    if p ∈ U₀ then fun i z q => jetTrunc N (fun ε => finiteSourceState (R_can N p).lift ε i z q)
    else (E₁.stage N p).cauchy
  let stage_can : (N : ℕ) → GenerationParam k → GenerationStage N := fun N p =>
    match N with
    | 0 => if p ∈ U₀ then { E₁.stage 0 p with cauchy := cauchy_can 0 p } else E₁.stage 0 p
    | m + 1 => if p ∈ U₀ then
        { E₁.stage (m + 1) p with
          cauchy := cauchy_can (m + 1) p
          trialCauchy := fun i z q => jetCoeffLift m (cauchy_can m p i z q) }
      else E₁.stage (m + 1) p
  let trial_can : (N : ℕ) → GenerationParam k → GenerationStage (N + 1) := fun N p =>
    if p ∈ U₀ then
      { E₁.trial N p with trialCauchy := fun i z q => jetCoeffLift N (cauchy_can N p i z q) }
    else E₁.trial N p
  { E₁ with
    stage := stage_can
    readout := R_can
    trial := trial_can }

private theorem c1b_splice_stageFields {k : ℕ} (E₁ : Sec5ExecutionTranscript k)
    (U₀ : Set (GenerationParam k)) (R_can : (N : ℕ) → GenerationParam k → SourceStageReadout)
    (N : ℕ) (p : GenerationParam k) :
    let E' := c1bSpliceTranscript E₁ U₀ R_can
    (E'.stage N p).chart = (E₁.stage N p).chart ∧
    (E'.stage N p).overlap = (E₁.stage N p).overlap ∧
    (E'.stage N p).logCoeff = (E₁.stage N p).logCoeff ∧
    (E'.stage N p).point = (E₁.stage N p).point ∧
    (E'.stage N p).graph = (E₁.stage N p).graph ∧
    (E'.stage N p).density = (E₁.stage N p).density ∧
    (E'.stage N p).trialDefect = (E₁.stage N p).trialDefect ∧
    (E'.stage N p).trialSchouten = (E₁.stage N p).trialSchouten ∧
    (E'.stage N p).opticalClass = (E₁.stage N p).opticalClass ∧
    (E'.stage N p).trialRecord = (E₁.stage N p).trialRecord ∧
    (E'.stage N p).scalarBeforeConstantCorrection = (E₁.stage N p).scalarBeforeConstantCorrection ∧
    (E'.stage N p).densityBeforeConstantCorrection = (E₁.stage N p).densityBeforeConstantCorrection := by
  cases N <;> dsimp only [c1bSpliceTranscript] <;> split_ifs <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c1b_splice_preserves_v2 {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E₁ : Sec5ExecutionTranscript k) (U₀ : Set (GenerationParam k))
    (R_can : (N : ℕ) → GenerationParam k → SourceStageReadout)
    (hE1_V2 : HasFamilyUniformSec5TranscriptV2 P a E₁)
    (hE1_Supp : HasSec5TranscriptSupplementCore P a E₁)
    (hR_out : ∀ N p, p ∉ U₀ → R_can N p = E₁.readout N p)
    (hCan_U₀ : ∀ p ∈ a.base, p ∈ U₀ → ∀ N,
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) ((c1bSpliceTranscript E₁ U₀ R_can).stage N p) (R_can N p) ∧
      IsAnalyticSourceReadout ((c1bSpliceTranscript E₁ U₀ R_can).stage N p) (R_can N p) ∧
      IsSec5ReadoutMarked N (R_can N p)) :
    let E' := c1bSpliceTranscript E₁ U₀ R_can
    HasStrictSec5ExecutionTranscriptV2 P a E' ∧
    HasAnalyticSec5Readouts a E' ∧
    HasMarkedReadoutMetrics a E' ∧
    HasSec5TranscriptSupplementCore P a E' := by
  intro E'
  have hStageFields := c1b_splice_stageFields E₁ U₀ R_can
  have hStageStrict : ∀ p ∈ a.base, ∀ N,
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (E'.stage N p) (E'.readout N p) ∧
      IsAnalyticSourceReadout (E'.stage N p) (E'.readout N p) ∧
      IsSec5ReadoutMarked N (E'.readout N p) := fun p hpB N => by
    by_cases hp₀ : p ∈ U₀
    · exact hCan_U₀ p hpB hp₀ N
    · have hst : E'.stage N p = E₁.stage N p := by cases N <;> simp [E', c1bSpliceTranscript, hp₀]
      have hrd : E'.readout N p = E₁.readout N p := hR_out N p hp₀
      rw [hst, hrd]
      exact ⟨(hE1_V2.1.2 p hpB N).1, (hE1_V2.2.1 p hpB N).1, hE1_V2.2.2.1 p hpB N⟩
  have hExec' : HasSec5ExecutionTranscript P a E' := by
    refine ⟨⟨hE1_V2.1.1.1.1, hE1_V2.1.1.1.2.1, hE1_V2.1.1.1.2.2.1, fun p hpB => ?_⟩, fun p hpB N => ?_⟩
    · have hE1p := hE1_V2.1.1.1.2.2.2 p hpB
      refine ⟨fun N => ?_, fun i j z hz q => ?_, fun x => ?_, fun z hz => ?_, fun z hz => ?_,
        fun N i j hind z hz q => ?_, fun N i j n => ?_, fun N => ?_⟩
      · have hF := hStageFields N p
        have h := hE1p.1 N
        unfold IsFiniteContactStage at h ⊢; rwa [hF.1, hF.2.1, hF.2.2.2.1]
      · have hF := hStageFields 0 p; rw [hF.2.1] at hz; rw [hF.2.2.2.1]; exact hE1p.2.1 i j z hz q
      · rw [(hStageFields 0 p).2.2.2.2.2.1]; exact hE1p.2.2.1 x
      · have hF := hStageFields 1 p; rw [hF.2.1] at hz; rw [hF.2.2.1]; exact hE1p.2.2.2.1 z hz
      · have hF := hStageFields 1 p; rw [hF.2.1] at hz; rw [hF.2.2.1]; exact hE1p.2.2.2.2.1 z hz
      · have hF := hStageFields N p; rw [hF.2.1] at hz; rw [hF.2.2.2.1, hF.2.2.1]; exact hE1p.2.2.2.2.2.1 N i j hind z hz q
      · have hF := hStageFields N p; rw [hF.2.1, hF.2.2.1]; exact hE1p.2.2.2.2.2.2.1 N i j n
      · have hgs := hE1p.2.2.2.2.2.2.2 N
        have hFN := hStageFields N p; have hFS := hStageFields (N + 1) p
        refine ⟨by rw [hFN.2.1, hFS.2.1]; exact hgs.1, by rw [hFN.1, hFS.1]; exact hgs.2.1,
          fun i j hind z hz n hn => by rw [hFS.2.1] at hz; rw [hFS.2.2.1, hFN.2.2.1]; exact hgs.2.2.1 i j hind z hz n hn,
          fun i z hz q => ?_,
          by rw [hFS.2.2.2.2.2.2.2.2.1, hFS.2.2.2.2.2.2.2.1]; exact hgs.2.2.2.2.1,
          by rw [hFS.2.2.2.2.2.2.2.2.1]; exact hgs.2.2.2.2.2.1,
          by rw [hFS.2.2.2.2.2.1, hFS.2.2.2.2.2.2.2.2.2.2.2, hFS.2.2.2.2.2.2.2.2.2.2.1]; exact hgs.2.2.2.2.2.2⟩
        by_cases hp₀ : p ∈ U₀
        · cases N <;> simp [E', c1bSpliceTranscript, hp₀]
        · have h1 : E'.stage (N + 1) p = E₁.stage (N + 1) p := by simp [E', c1bSpliceTranscript, hp₀]
          have h2 : E'.stage N p = E₁.stage N p := by cases N <;> simp [E', c1bSpliceTranscript, hp₀]
          rw [h1] at hz; rw [h1, h2]; exact hgs.2.2.2.1 i z hz q
    · have hE1s := hE1_V2.1.1.2 p hpB N
      have hFN := hStageFields N p; have hFS := hStageFields (N + 1) p
      have hTrFields : (E'.trial N p).chart = (E₁.trial N p).chart ∧
          (E'.trial N p).overlap = (E₁.trial N p).overlap ∧
          (E'.trial N p).logCoeff = (E₁.trial N p).logCoeff ∧
          (E'.trial N p).point = (E₁.trial N p).point ∧
          (E'.trial N p).graph = (E₁.trial N p).graph ∧
          (E'.trial N p).density = (E₁.trial N p).density ∧
          (E'.trial N p).cauchy = (E₁.trial N p).cauchy := by
        dsimp only [E', c1bSpliceTranscript]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨(hStageStrict p hpB N).1.1, (hStageStrict p hpB (N + 1)).1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := hE1s.2.2.1; unfold IsUnrepairedSourceLift at h ⊢
        rwa [hFS.2.1, hFN.2.2.1, hFS.2.2.2.2.2.2.1]
      · have h := hE1s.2.2.2.1; unfold IsFiniteContactStage at h ⊢; rwa [hTrFields.1, hTrFields.2.1, hTrFields.2.2.2.1]
      · have h := hE1s.2.2.2.2.1; unfold IsSourceStageReadout IsRawIncidenceOpticalReadout at h ⊢
        rwa [hTrFields.1, hTrFields.2.1, hTrFields.2.2.2.1, hTrFields.2.2.2.2.1, hTrFields.2.2.2.2.2.1, hTrFields.2.2.2.2.2.2]
      · rw [hFS.2.1, hTrFields.2.1]; exact hE1s.2.2.2.2.2.1
      · rw [hFS.2.1, hFS.2.2.2.2.2.2.1]; exact hE1s.2.2.2.2.2.2.1
      · rw [hFS.2.1, hFS.2.2.2.2.2.2.1]; exact hE1s.2.2.2.2.2.2.2.1
      · rw [hFS.2.1, hTrFields.2.2.1, hFS.2.2.2.2.2.2.1, hFN.2.2.1]; exact hE1s.2.2.2.2.2.2.2.2.1
      · rw [hTrFields.2.1, hTrFields.2.2.2.1, hTrFields.2.2.1]; exact hE1s.2.2.2.2.2.2.2.2.2.1
      · intro i; refine ⟨by rw [hFS.1, hTrFields.1]; exact (hE1s.2.2.2.2.2.2.2.2.2.2.1 i).1, fun z hz q => ?_⟩
        by_cases hp₀ : p ∈ U₀
        · simp [E', c1bSpliceTranscript, hp₀]
        · have h1 : E'.trial N p = E₁.trial N p := by simp [E', c1bSpliceTranscript, hp₀]
          have h2 : E'.stage (N + 1) p = E₁.stage (N + 1) p := by simp [E', c1bSpliceTranscript, hp₀]
          rw [h2] at hz; rw [h1, h2]; exact (hE1s.2.2.2.2.2.2.2.2.2.2.1 i).2 z hz q
      · rw [hTrFields.2.2.2.2.2.1, hFN.2.2.2.2.2.1]; exact hE1s.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hFS.2.2.2.2.2.2.2.1]; exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hFS.2.2.2.2.2.2.2.2.2.1]; exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hFS.2.1, hFS.2.2.1, hTrFields.2.2.1, hFS.2.2.2.2.2.2.2.2.1, hFS.2.2.2.2.2.2.2.2.2.1]
        exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hFS.2.1, hFS.2.2.2.1]; exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hFS.2.2.2.2.1]; exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hFS.2.2.2.2.2.2.2.2.2.2.2]; exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hFN.2.2.2.2.2.1]; exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hFN.2.2.2.2.2.1]; exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hFS.2.2.2.2.2.2.2.2.2.2.1]; exact hE1s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hStrictV2' : HasStrictSec5ExecutionTranscriptV2 P a E' :=
    ⟨hExec', fun p hpB N => ⟨(hStageStrict p hpB N).1, (hE1_V2.1.2 p hpB N).2.1,
      fun i => by rw [(hStageFields (N + 1) p).1]; exact (hE1_V2.1.2 p hpB N).2.2.1 i,
      fun i j => by rw [(hStageFields (N + 1) p).2.1]; exact (hE1_V2.1.2 p hpB N).2.2.2 i j⟩⟩
  have hAn' : HasAnalyticSec5Readouts a E' := fun p hpB N => by
    refine ⟨(hStageStrict p hpB N).2.1, ?_, (hE1_V2.2.1 p hpB N).2.2⟩
    have h := (hE1_V2.2.1 p hpB N).2.1
    have hTrCh : (E'.trial N p).chart = (E₁.trial N p).chart := by dsimp only [E', c1bSpliceTranscript]; split_ifs <;> rfl
    have hTrOv : (E'.trial N p).overlap = (E₁.trial N p).overlap := by dsimp only [E', c1bSpliceTranscript]; split_ifs <;> rfl
    unfold IsAnalyticSourceReadout readoutRayBase readoutRayEvalBase at h ⊢
    rwa [hTrCh, hTrOv]
  have hMark' : HasMarkedReadoutMetrics a E' := fun p hpB N => (hStageStrict p hpB N).2.2
  have hSupp' : HasSec5TranscriptSupplementCore P a E' :=
    ⟨hE1_Supp.1, fun p hpB i j hind => by rw [(hStageFields 1 p).2.1]; exact hE1_Supp.2 p hpB i j hind⟩
  exact ⟨hStrictV2', hAn', hMark', hSupp'⟩

private theorem c1b_splice_stageData {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E₀ E₁ : Sec5ExecutionTranscript k) (U U₀ : Set (GenerationParam k))
    (R_can : (N : ℕ) → GenerationParam k → SourceStageReadout)
    {N : ℕ} {δ₀ R₀ rPt₀ rDir₀ η₀ δ_sm R_sm rPt' rDir' η' : ℝ}
    (hU₀_open : IsOpen U₀) (hU₀_sub_U : U₀ ⊆ U) (hU₀_base : U₀ ⊆ a.base)
    (hδ_sm : 0 < δ_sm) (hR_sm : 1 < R_sm) (hR_sm3 : R_sm < 3)
    (hrPt' : 0 < rPt') (hrPt'_le : rPt' ≤ rPt₀) (hrDir' : 1 < rDir') (hrDir'_le : rDir' ≤ rDir₀)
    (hδ_le : δ_sm ≤ δ₀) (hR_le : R_sm ≤ R₀) (hη'_pos : 0 < η')
    (hS : IsFamilyUniformStageData P a U δ₀ R₀ rPt₀ rDir₀ η₀ (fun p => (E₀.stage N p, E₀.readout N p)))
    (hE1_same : ∀ p, (E₁.stage N p).logCoeff = (E₀.stage N p).logCoeff ∧
      (E₁.stage N p).point = (E₀.stage N p).point ∧
      (E₁.stage N p).graph = (E₀.stage N p).graph ∧
      (E₁.stage N p).density = (E₀.stage N p).density)
    (hE1_ch : ∀ p ∈ U, (E₁.stage N p).chart = fun _ => k5Tube δ_sm R_sm)
    (hE1_ov : ∀ p ∈ U, (E₁.stage N p).overlap = supplementTubeOverlap δ_sm R_sm)
    (hExec' : HasSec5ExecutionTranscript P a (c1bSpliceTranscript E₁ U₀ R_can))
    (hStageStrict : ∀ p ∈ U₀,
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) ((c1bSpliceTranscript E₁ U₀ R_can).stage N p) (R_can N p) ∧
      IsAnalyticSourceReadout ((c1bSpliceTranscript E₁ U₀ R_can).stage N p) (R_can N p) ∧
      IsSec5ReadoutMarked N (R_can N p))
    (hRad' : ∀ p ∈ U₀, rPt' ≤ (R_can N p).pointRadius ∧ rDir' ≤ (R_can N p).directionRadius)
    (hDenFlat' : ∀ p ∈ U₀, ∀ x ∈ ball (0 : MPt) rPt', (R_can N p).lift.density 0 x = 1)
    (hRawAn' : ∀ a₁ b₁ : Index, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => (R_can N v.1).lift.rawMetric v.2.1 v.2.2 a₁ b₁)
      (U₀ ×ˢ (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt')))
    (hDenAn' : AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => (R_can N v.1).lift.density v.2.1 v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) rPt'))) :
    let E' := c1bSpliceTranscript E₁ U₀ R_can
    IsFamilyUniformStageData P a U₀ δ_sm R_sm rPt' rDir' η' (fun p => (E'.stage N p, E'.readout N p)) := by
  intro E'
  have hStageFields := c1b_splice_stageFields E₁ U₀ R_can N
  have hSub_ov : ∀ i j, supplementTubeOverlap δ_sm R_sm i j ⊆ supplementTubeOverlap δ₀ R₀ i j :=
    c1b_overlap_mono hδ_le hR_le
  rcases hS with ⟨_, _, _, _, _, _, _, _, hM0_all, _, hTube0, _, hDen0_all, hGrFl0, hGr4_0, hLogD0, hPtD0, hGrD0, hDenD0, _, _⟩
  refine ⟨hU₀_open, hU₀_base, hδ_sm, hR_sm, hR_sm3, hrPt', hrDir', hη'_pos, fun p hp₀ => ?_, hRad',
    fun p hp₀ => ⟨fun i => by rw [(hStageFields p).1, hE1_ch p (hU₀_sub_U hp₀)],
      fun i j => by rw [(hStageFields p).2.1, hE1_ov p (hU₀_sub_U hp₀)]⟩,
    fun _ p hp₀ => ⟨by rw [(hStageFields p).1, hE1_ch p (hU₀_sub_U hp₀)],
      by rw [(hStageFields p).2.1, hE1_ov p (hU₀_sub_U hp₀)]⟩,
    fun p hp₀ x hx => ⟨by rw [(hStageFields p).2.2.2.2.2.1, (hE1_same p).2.2.2]; exact (hDen0_all p (hU₀_sub_U hp₀) x (ball_subset_ball hrPt'_le hx)).1,
      hDenFlat' p hp₀ x hx⟩,
    fun p hp₀ x hx i q => by rw [(hStageFields p).2.2.2.2.1, (hE1_same p).2.2.1]; exact hGrFl0 p (hU₀_sub_U hp₀) x (ball_subset_ball hrPt'_le hx) i q,
    fun p hp₀ x hx a₁ b₁ => by rw [(hStageFields p).2.2.2.2.1, (hE1_same p).2.2.1]; exact hGr4_0 p (hU₀_sub_U hp₀) x (ball_subset_ball hrPt'_le hx) a₁ b₁,
    fun i j m hm => ((hLogD0 i j m hm).mono (Set.prod_mono hU₀_sub_U (hSub_ov j i))).congr
      (fun v _ => by rw [(hStageFields v.1).2.2.1, (hE1_same v.1).1]),
    fun i j q l hl => ((hPtD0 i j q l hl).mono (Set.prod_mono hU₀_sub_U (hSub_ov i j))).congr
      (fun v _ => by rw [(hStageFields v.1).2.2.2.1, (hE1_same v.1).2.1]),
    fun i l hl => ((hGrD0 i l hl).mono (Set.prod_mono hU₀_sub_U (Set.prod_mono (ball_subset_ball hrPt'_le) (ball_subset_ball hrDir'_le)))).congr
      (fun v _ => by rw [(hStageFields v.1).2.2.2.2.1, (hE1_same v.1).2.2.1]),
    fun l hl => ((hDenD0 l hl).mono (Set.prod_mono hU₀_sub_U (ball_subset_ball hrPt'_le))).congr
      (fun v _ => by rw [(hStageFields v.1).2.2.2.2.2.1, (hE1_same v.1).2.2.2]),
    hRawAn', hDenAn'⟩
  have hst := hStageStrict p hp₀
  have hM0 := (hM0_all p (hU₀_sub_U hp₀)).1
  have hF := hStageFields p
  have hS1 := hE1_same p
  refine ⟨⟨⟨hst.1.1, (hExec'.1.2.2.2 p (hU₀_base hp₀)).1 N,
      (hExec'.1.2.2.2 p (hU₀_base hp₀)).2.2.2.2.2.1 N,
      (hExec'.1.2.2.2 p (hU₀_base hp₀)).2.2.2.2.2.2.1 N⟩,
    fun i j z hz => by
      rw [hF.2.1, hE1_ov p (hU₀_sub_U hp₀)] at hz; rw [hF.2.2.2.1, hS1.2.1]
      exact hM0.2.1 i j z ((hTube0 p (hU₀_sub_U hp₀)).2 i j (hSub_ov i j hz)),
    by rw [hF.2.2.2.2.2.1, hS1.2.2.2]; exact hM0.2.2.1,
    by rw [hF.2.2.2.2.1, hS1.2.2.1]; exact hM0.2.2.2.1,
    by rw [hF.2.2.2.2.1, hS1.2.2.1]; exact hM0.2.2.2.2.1,
    hst.2.1, hst.2.2⟩, hst.1⟩

private theorem c1b_nonCircular_transfer {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E₀ E' : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    (hNC : HasNonCircularSec5TrialStageAt P a E₀ N p)
    (hTrCh : (E'.trial N p).chart = (E₀.trial N p).chart)
    (hTrOv : (E'.trial N p).overlap = (E₀.trial N p).overlap)
    (hTrLog : (E'.trial N p).logCoeff = (E₀.trial N p).logCoeff)
    (hTrPt : (E'.trial N p).point = (E₀.trial N p).point)
    (hTrGr : (E'.trial N p).graph = (E₀.trial N p).graph)
    (hTrDen : (E'.trial N p).density = (E₀.trial N p).density)
    (hTrR : E'.trialReadout N p = E₀.trialReadout N p)
    (hOpt : (E'.stage (N + 1) p).opticalClass = (E₀.stage (N + 1) p).opticalClass)
    (hRec : (E'.stage (N + 1) p).trialRecord = (E₀.stage (N + 1) p).trialRecord)
    (hLog : (E'.stage (N + 1) p).logCoeff = (E₀.stage (N + 1) p).logCoeff)
    (hOvSub : ∀ i j, (E'.stage (N + 1) p).overlap i j ⊆ (E₀.stage (N + 1) p).overlap i j) :
    HasNonCircularSec5TrialStageAt P a E' N p := by
  obtain ⟨r_pt, r_dir, ρ₀, R, d_trial, hHyp, hNCOpt, hCls, hSum⟩ := hNC
  have hReb : strictTrialRebundle (E'.trial N p) (E'.trialReadout N p) =
      strictTrialRebundle (E₀.trial N p) (E₀.trialReadout N p) := by
    unfold strictTrialRebundle strictContactMultiplier
    rw [hTrPt, hTrR]
  have hHyp' : HasSec5StageTrialTheorem55Hyp P (E'.trial N p) (E'.trialReadout N p) r_pt r_dir ρ₀ R d_trial := by
    obtain ⟨hP, hGr, hCG, hDen, hDen0, hCan, hSch0, hR1, hTube⟩ := hHyp
    refine ⟨hP, ?_, ?_, ?_, hDen0, ?_, ?_, hR1, ?_⟩
    · unfold FT14LightStageGraphHyp IsFiniteContactStage FT4FiveCoordinateLaw FT4OverlapInAnnulus FT14LightStageChartFit at hGr ⊢
      rwa [hTrCh, hTrOv, hTrLog, hTrPt, hTrGr]
    · rwa [hTrLog, hTrOv]
    · unfold FT14LightStageDensityHyp at hDen ⊢
      rwa [hTrDen]
    · rcases hCan with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩
      refine ⟨by rwa [hTrR], by rwa [hTrR], by rwa [hTrR], by rwa [hTrR, hTrGr], by rwa [hTrR],
        by rwa [hTrR, hTrGr], by rwa [hTrR, hTrGr], by rwa [hTrR, hTrPt], by rwa [hTrR],
        ?_, ?_, by rwa [hTrR], by rwa [hTrR], by rwa [hTrR, hTrOv], by rwa [hTrR, hTrCh], by rwa [hTrR, hTrCh]⟩
      · unfold IsSourceStageReadout IsRawIncidenceOpticalReadout at c10 ⊢
        rwa [hTrCh, hTrOv, hTrPt, hTrGr, hTrDen, hTrR]
      · unfold IsAnalyticSourceReadout readoutRayBase readoutRayEvalBase at c11 ⊢
        rwa [hTrCh, hTrOv, hTrR]
    · rwa [hTrR]
    · rwa [hTrCh]
  have hNCOpt' : HasNonCircularTrialOpticalClass R (E'.trial N p) (E'.trialReadout N p) := by
    obtain ⟨hMult, hDef, hAll⟩ := hNCOpt
    refine ⟨?_, ?_, ?_⟩
    · unfold IsStrictSourceContactMultiplierV2 IsStrictSourceContactMultiplier at hMult ⊢
      rwa [hTrCh, hTrOv, hReb]
    · rw [hTrOv, hReb]; exact hDef
    · intro n; rw [hReb, hTrR]; exact hAll n
  refine ⟨r_pt, r_dir, ρ₀, R, d_trial, hHyp', hNCOpt', ?_, ?_⟩
  · intro n; rw [hReb, hOpt]; exact hCls n
  · intro E_iso hConn hr i j hij z hz
    have h := hSum E_iso hConn (fun n => by rw [← hReb]; exact hr n) i j hij z (hOvSub j i hz)
    simpa only [hReb, hRec, hLog, hTrLog] using h

private theorem c1b_local_fixedRule_canonical [C1bCtx]
    {P : GenerationPresentation} (hP_rep : IsP59RepairPresentation P)
    (hFam : ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
        HasFamilyUniformSec5TranscriptV2 P a E ∧
        HasSec5TranscriptSupplementCore P a E ∧
        (∀ N : ℕ, ∃ (δ R rPt rDir η : ℝ),
          IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E.stage N p, E.readout N p))) ∧
        (∀ p ∈ U,
          (∀ i j, P.independent i j → ∀ z ∈ (E.stage 1 p).overlap j i,
            (E.zeroLift 0 p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
          ∀ N : ℕ,
            (∀ x ∈ Metric.ball (0 : MPt) (E.trialReadout N p).pointRadius,
              (∀ i (q : K5Dir), ‖q‖ < (E.trialReadout N p).directionRadius →
                residue (N + 1) ((E.trial N p).graph i x q) = ft2FlatScalar i x q) ∧
              ∀ a₁ b₁ : Bool,
                (E.trial N p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
                  algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
            (∀ i j,
              (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => (E.zeroLift N p).point i j z q)
                ((E.stage (N + 1) p).overlap i j)) ∧
              ∀ z ∈ (E.stage (N + 1) p).overlap i j,
                (fun q => residue (N + 1) ((E.zeroLift N p).point i j z q)) = k5Transition i j z)) ∧
        (∀ p ∈ U, ∀ N : ℕ, HasNonCircularSec5TrialStageAt P a E N p) ∧
        (∀ p ∈ U, ∀ N : ℕ,
          (∀ x ∈ Metric.ball (0 : MPt) (E.readout (N + 1) p).pointRadius, ∀ i : K5Chart,
            ∀ q ∈ Metric.ball (0 : K5Dir) (E.readout (N + 1) p).directionRadius,
              restriction N ((E.stage (N + 1) p).graph i x q) = (E.stage N p).graph i x q) ∧
          ∀ x : MPt, restriction N ((E.stage (N + 1) p).density x) = (E.stage N p).density x))
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a) :
    ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
      IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
      HasFamilyUniformSec5TranscriptV2 P a E ∧
      HasSec5TranscriptSupplementCore P a E ∧
      HasFamilyUniformSec5TranscriptV3 P a U E ∧
      (∀ p ∈ U, ∀ N : ℕ, HasNonCircularSec5TrialStageAt P a E N p) ∧
      (∀ p ∈ U,
        (∀ i j, P.independent i j → ∀ z ∈ (E.stage 1 p).overlap j i,
          (E.zeroLift 0 p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
        ∀ N : ℕ,
          (∀ x ∈ Metric.ball (0 : MPt) (E.readout N p).pointRadius,
            residue N ((E.stage N p).density x) = 1 ∧
            (∀ i (q : K5Dir), ‖q‖ < (E.readout N p).directionRadius →
              residue N ((E.stage N p).graph i x q) = ft2FlatScalar i x q) ∧
            ∀ a₁ b₁ : Bool,
              (E.stage N p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
                algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
          (∀ x ∈ Metric.ball (0 : MPt) (E.trialReadout N p).pointRadius,
            (∀ i (q : K5Dir), ‖q‖ < (E.trialReadout N p).directionRadius →
              residue (N + 1) ((E.trial N p).graph i x q) = ft2FlatScalar i x q) ∧
            ∀ a₁ b₁ : Bool,
              (E.trial N p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
                algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
          (∀ i j,
            (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => (E.zeroLift N p).point i j z q)
              ((E.stage (N + 1) p).overlap i j)) ∧
            ∀ z ∈ (E.stage (N + 1) p).overlap i j,
              (fun q => residue (N + 1) ((E.zeroLift N p).point i j z q)) = k5Transition i j z) ∧
          (∀ i, ∀ z ∈ (E.stage N p).chart i,
            (E.readout N p).lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
            (E.readout N p).lift.rayDir 0 i z 0 = (z 2, z 4) ∧
            jetTrunc N (fun ε => (E.readout N p).lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0)) ∧
      (∀ p ∈ U, ∀ N : ℕ,
        (∀ x ∈ Metric.ball (0 : MPt) (E.readout (N + 1) p).pointRadius, ∀ i : K5Chart,
          ∀ q ∈ Metric.ball (0 : K5Dir) (E.readout (N + 1) p).directionRadius,
            restriction N ((E.stage (N + 1) p).graph i x q) = (E.stage N p).graph i x q) ∧
        ∀ x : MPt, restriction N ((E.stage (N + 1) p).density x) = (E.stage N p).density x) ∧
      ∀ N : ℕ, ∃ (δ R rPt rDir η ρ₀ : ℝ),
        0 < ρ₀ ∧
        IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E.stage N p, E.readout N p)) ∧
        ∀ p ∈ U,
          FT14LightStageChartFit (E.stage N p) rPt rDir ρ₀ ∧
          (∀ i, ∀ w ∈ k5Tube δ R,
            Metric.ball (0 : ℂ) ρ₀ ⊆ (E.readout N p).rayDomain i w ∧
            ‖w 2‖ < rDir ∧ ‖w 4‖ < rDir ∧
            ‖ft2RayBase i w‖ + (2 * ρ₀) * ‖ft2RayDir i w‖ < rPt ∧
            (∀ t ∈ Metric.ball (0 : ℂ) ρ₀,
              (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
                (E.readout N p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
              (E.readout N p).lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
              (E.readout N p).lift.rayDir 0 i w t = (w 2, w 4) ∧
              (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
                (E.readout N p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
              jetTrunc N (fun ε =>
                metricPair ((E.readout N p).lift.auxMetric ε
                    ((E.readout N p).lift.rayPoint ε i w t))
                  (deriv ((E.readout N p).lift.rayPoint ε i w) t)
                  (deriv ((E.readout N p).lift.rayPoint ε i w) t)) = 0 ∧
              ∀ m : Index, jetTrunc N (fun ε =>
                deriv (fun s => deriv ((E.readout N p).lift.rayPoint ε i w) s m) t +
                  christoffelAction ((E.readout N p).lift.auxMetric ε)
                    ((E.readout N p).lift.rayPoint ε i w t)
                    (deriv ((E.readout N p).lift.rayPoint ε i w) t)
                    (deriv ((E.readout N p).lift.rayPoint ε i w) t) m) = 0) ∧
            ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
              IsOpticalFundamentalOn (Metric.ball (0 : ℂ) ρ₀)
                (ft14LightStageOptPot (E.readout N p).lift q.1 i q.2)
                (fun t => (E.readout N p).lift.fundamental q.1 i t q.2)) ∧
          ∀ i j, ∀ z ∈ (E.stage N p).overlap i j,
            (E.readout N p).lift.hitTime 0 i j z = ft2HitTime i j z := by
  have hP : IsGenerationPresentation P := hP_rep.1
  obtain ⟨E₀, U, hU_open, hret_U, hclU_base, _, hFamV2, hSupp0, hStage0_all, hFixedU0, hNC0, hAdjacent0⟩ := hFam a ha
  obtain ⟨U₀, hU₀_open, hret_U₀, hclU₀_U, hclU₀_comp⟩ := hHolo.1 ha.2.1 hU_open hret_U
  have hU₀_sub_U : U₀ ⊆ U := subset_closure.trans hclU₀_U
  have hclU₀_base : closure U₀ ⊆ a.base := hclU₀_U.trans (subset_closure.trans hclU_base)
  have hU₀_base : U₀ ⊆ a.base := subset_closure.trans hclU₀_base
  choose δ₀ R₀ rPt₀ rDir₀ η₀ hStage0 using hStage0_all
  let rDir' : ℕ → ℝ := fun N => (1 + min (R₀ N) (rDir₀ N)) / 2
  let rPt' : ℕ → ℝ := fun N => min (rPt₀ N / 2) (δ₀ N / (1 + rDir' N))
  let R_raw : ℕ → ℝ := fun N => (1 + rDir' N) / 2
  let δ_raw : ℕ → ℝ := fun N => min (δ₀ N) (rPt' N / 100)
  let δ_sm : ℕ → ℝ := c1bMonoMin δ_raw
  let R_sm : ℕ → ℝ := c1bMonoMin R_raw
  let ρ₀ : ℕ → ℝ := fun N => (2 + R_sm N) * δ_sm N
  have hrDir'_props : ∀ N, 1 < rDir' N ∧ rDir' N < R₀ N ∧ rDir' N ≤ rDir₀ N := fun N => by
    have hS := hStage0 N
    have hR1 : 1 < R₀ N := hS.2.2.2.1
    have hd1 : 1 < rDir₀ N := hS.2.2.2.2.2.2.1
    have hmin1 : 1 < min (R₀ N) (rDir₀ N) := lt_min hR1 hd1
    refine ⟨by dsimp only [rDir']; linarith,
      by dsimp only [rDir']; linarith [min_le_left (R₀ N) (rDir₀ N)],
      by dsimp only [rDir']; linarith [min_le_right (R₀ N) (rDir₀ N)]⟩
  have hrPt'_props : ∀ N, 0 < rPt' N ∧ rPt' N < rPt₀ N ∧ (1 + rDir' N) * rPt' N ≤ δ₀ N := fun N => by
    have hS := hStage0 N
    have hδ0 : 0 < δ₀ N := hS.2.2.1
    have hr0 : 0 < rPt₀ N := hS.2.2.2.2.2.1
    have hd0 : 0 < 1 + rDir' N := by linarith [(hrDir'_props N).1]
    refine ⟨lt_min (by positivity) (div_pos hδ0 hd0),
      lt_of_le_of_lt (min_le_left _ _) (by linarith),
      by have h1 : rPt' N ≤ δ₀ N / (1 + rDir' N) := min_le_right _ _
         have h2 := mul_le_mul_of_nonneg_left h1 hd0.le
         rwa [mul_div_cancel₀ _ hd0.ne'] at h2⟩
  have hTube_mono_hyp : ∀ N, 0 < δ_sm N ∧ 1 < R_sm N ∧ δ_sm (N + 1) ≤ δ_sm N ∧ R_sm (N + 1) ≤ R_sm N := fun N => by
    have hδraw : ∀ n, 0 < δ_raw n := fun n => lt_min (hStage0 n).2.2.1 (by linarith [(hrPt'_props n).1])
    have hRraw : ∀ n, 1 < R_raw n := fun n => by dsimp only [R_raw]; linarith [(hrDir'_props n).1]
    exact ⟨c1bMonoMin_gt hδraw N, c1bMonoMin_gt hRraw N, c1bMonoMin_anti δ_raw N, c1bMonoMin_anti R_raw N⟩
  have hTube_bounds : ∀ N, δ_sm N ≤ δ₀ N ∧ R_sm N < rDir' N ∧ R_sm N < 3 ∧
      0 < ρ₀ N ∧ (1 + R_sm N) * δ_sm N + (2 * ρ₀ N) * R_sm N ^ 2 < rPt' N := fun N => by
    have hS := hStage0 N
    have hδle : δ_sm N ≤ δ_raw N := c1bMonoMin_le δ_raw N
    have hRle : R_sm N ≤ R_raw N := c1bMonoMin_le R_raw N
    have hδ0 : δ_sm N ≤ δ₀ N := hδle.trans (min_le_left _ _)
    have hδ100 : δ_sm N ≤ rPt' N / 100 := hδle.trans (min_le_right _ _)
    have hRdir : R_sm N < rDir' N := hRle.trans_lt (by dsimp only [R_raw]; linarith [(hrDir'_props N).1])
    have hR3 : R_sm N < 3 := (hRdir.trans (hrDir'_props N).2.1).trans hS.2.2.2.2.1
    have hδpos : 0 < δ_sm N := (hTube_mono_hyp N).1
    have hR1 : 1 < R_sm N := (hTube_mono_hyp N).2.1
    have hρpos : 0 < ρ₀ N := by dsimp only [ρ₀]; positivity
    have hRsq : R_sm N ^ 2 < 9 := by nlinarith
    have hfit : (1 + R_sm N) * δ_sm N + (2 * ρ₀ N) * R_sm N ^ 2 < rPt' N := by
      dsimp only [ρ₀]
      have h1 : (1 + R_sm N) * δ_sm N < 4 * δ_sm N := by nlinarith
      have h2 : (2 * ((2 + R_sm N) * δ_sm N)) * R_sm N ^ 2 < 90 * δ_sm N := by
        have ha' : 2 + R_sm N < 5 := by linarith
        have hb' : 0 < (2 + R_sm N) * δ_sm N := by positivity
        nlinarith
      linarith
    exact ⟨hδ0, hRdir, hR3, hρpos, hfit⟩
  let E₁ : Sec5ExecutionTranscript k := p59ShrinkTranscriptTubes E₀ δ_sm R_sm
  obtain ⟨hE1_V2, hE1_Supp, _, _, _⟩ := hTube P a E₀ δ_sm R_sm hFamV2 hSupp0 hTube_mono_hyp
  have hE1_ch : ∀ N, ∀ p ∈ U, (E₁.stage N p).chart = fun _ => k5Tube (δ_sm N) (R_sm N) := fun N p hp => by
    funext i; ext z; simp only [E₁, p59ShrinkTranscriptTubes, p59ShrinkStageTubes, Set.mem_inter_iff, and_iff_right_iff_imp]
    intro hz
    exact ((hStage0 N).2.2.2.2.2.2.2.2.2.2.1 p hp).1 i
      (c1b_tube_mono (hTube_bounds N).1 ((hTube_bounds N).2.1.trans (hrDir'_props N).2.1).le hz)
  have hE1_ov : ∀ N, ∀ p ∈ U, (E₁.stage N p).overlap = supplementTubeOverlap (δ_sm N) (R_sm N) := fun N p hp => by
    funext i j; ext z; simp only [E₁, p59ShrinkTranscriptTubes, p59ShrinkStageTubes, Set.mem_inter_iff, and_iff_right_iff_imp]
    intro hz
    exact ((hStage0 N).2.2.2.2.2.2.2.2.2.2.1 p hp).2 i j
      (c1b_overlap_mono (hTube_bounds N).1 ((hTube_bounds N).2.1.trans (hrDir'_props N).2.1).le i j hz)
  have hHolo_succ : ∀ N : ℕ, ∃ η' : ℝ, 0 < η' ∧ η' ≤ η₀ (N + 1) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η', ∀ x ∈ ball (0 : MPt) (rPt' (N + 1)),
        (E₀.readout (N + 1) p).lift.density ε x ≠ 0 ∧
        (trialNineDirectionSystem (fun e => ft4GraphLift (E₀.stage (N + 1) p).graph e (false, false)) (ε, x)).det ≠ 0 ∧
        (trialUnpack (trialNineDirectionCoefficients (fun e => ft4GraphLift (E₀.stage (N + 1) p).graph e (false, false)) (ε, x))).det ≠ 0) ∧
      ∀ a₁ b₁ : Index, AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × MPt =>
        ft5RawOfAux (fun e => ft4GraphLift (E₀.stage (N + 1) v.1).graph e (false, false))
          (E₀.readout (N + 1) v.1).lift.density v.2.1 v.2.2 a₁ b₁)
        (U₀ ×ˢ (ball (0 : ℂ) η' ×ˢ ball (0 : MPt) (rPt' (N + 1)))) := fun N => by
    have hS := hStage0 (N + 1)
    exact hHolo.2.2.2.2.2.2.2 hU_open hU₀_open hclU₀_comp hclU₀_U (hrPt'_props (N + 1)).1 (hrPt'_props (N + 1)).2.1
      hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1
      (fun l hl => hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (false, false) l hl)
      (fun p hp x hx q => hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp x hx (false, false) q)
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (fun p hp x hx => (hS.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp x hx).2)
  choose η_succ hη_succ using hHolo_succ
  let η' : ℕ → ℝ := fun N => match N with | 0 => 1 | m + 1 => η_succ m
  have hCan_succ_ex : ∀ (N : ℕ) (p : GenerationParam k), p ∈ U₀ →
      ∃ R_can : SourceStageReadout,
        let C_can : GenerationStage (N + 1) :=
          { E₁.stage (N + 1) p with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState R_can.lift ε i z q) }
        R_can.pointRadius = rPt' (N + 1) ∧ R_can.directionRadius = rDir' (N + 1) ∧
        R_can.lift.density = (E₀.readout (N + 1) p).lift.density ∧
        R_can.lift.rawMetric = ft5RawOfAux (fun e => ft4GraphLift (E₀.stage (N + 1) p).graph e (false, false))
          (E₀.readout (N + 1) p).lift.density ∧
        IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) C_can R_can ∧
        IsAnalyticSourceReadout C_can R_can ∧
        IsSec5ReadoutMarked (N + 1) R_can ∧
        FT14LightStageChartFit C_can (rPt' (N + 1)) (rDir' (N + 1)) (ρ₀ (N + 1)) ∧
        (∀ i, ∀ w ∈ k5Tube (δ_sm (N + 1)) (R_sm (N + 1)),
          ball (0 : ℂ) (ρ₀ (N + 1)) ⊆ R_can.rayDomain i w ∧
          ‖w 2‖ < rDir' (N + 1) ∧ ‖w 4‖ < rDir' (N + 1) ∧
          ‖ft2RayBase i w‖ + (2 * ρ₀ (N + 1)) * ‖ft2RayDir i w‖ < rPt' (N + 1) ∧
          (∀ t ∈ ball (0 : ℂ) (ρ₀ (N + 1)),
            (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R_can.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
            R_can.lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
            R_can.lift.rayDir 0 i w t = (w 2, w 4) ∧
            (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R_can.lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
            jetTrunc (N + 1) (fun ε => metricPair (R_can.lift.auxMetric ε (R_can.lift.rayPoint ε i w t))
              (deriv (R_can.lift.rayPoint ε i w) t) (deriv (R_can.lift.rayPoint ε i w) t)) = 0 ∧
            ∀ m : Index, jetTrunc (N + 1) (fun ε =>
              deriv (fun s => deriv (R_can.lift.rayPoint ε i w) s m) t +
                christoffelAction (R_can.lift.auxMetric ε) (R_can.lift.rayPoint ε i w t)
                  (deriv (R_can.lift.rayPoint ε i w) t) (deriv (R_can.lift.rayPoint ε i w) t) m) = 0) ∧
          ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
            IsOpticalFundamentalOn (ball (0 : ℂ) (ρ₀ (N + 1))) (ft14LightStageOptPot R_can.lift q.1 i q.2)
              (fun t => R_can.lift.fundamental q.1 i t q.2)) ∧
        (∀ i j, ∀ z ∈ C_can.overlap i j, R_can.lift.hitTime 0 i j z = ft2HitTime i j z) ∧
        ∀ i, ∀ z ∈ C_can.chart i,
          jetTrunc (N + 1) (fun ε => R_can.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0 := by
    intro N p hp₀
    have hpU : p ∈ U := hU₀_sub_U hp₀
    have hpB : p ∈ a.base := hU₀_base hp₀
    have hS := hStage0 (N + 1)
    obtain ⟨hMInv, _⟩ := hS.2.2.2.2.2.2.2.2.1 p hpU
    have hFinSm : IsFiniteContactStage (E₁.stage (N + 1) p) := (hE1_V2.1.1.1.2.2.2 p hpB).1 (N + 1)
    have hPtIndSm : ∀ i j, P.independent i j → ∀ z ∈ (E₁.stage (N + 1) p).overlap i j, ∀ q,
        (E₁.stage (N + 1) p).point i j z q = generationPointFromLog (N + 1) ((E₁.stage (N + 1) p).logCoeff i j) i j z q :=
      fun i j hind z hz q => (hE1_V2.1.1.1.2.2.2 p hpB).2.2.2.2.2.1 (N + 1) i j hind z hz q
    have hCubicSm : ∀ i j m, (E₁.stage (N + 1) p).logCoeff i j m ∈ k5CubicGauge ((E₁.stage (N + 1) p).overlap j i) :=
      fun i j m => (hE1_V2.1.1.1.2.2.2 p hpB).2.2.2.2.2.2.1 (N + 1) i j m
    have hLogsBig : ∀ i j, P.independent i j → ∀ m < N + 1, ∀ y ∈ (E₀.stage (N + 1) p).overlap j i,
        AnalyticAt ℂ ((E₀.stage (N + 1) p).logCoeff i j (m + 1)) y := by
      intro i j _ m hm y hy
      have hov_eq : (E₀.stage (N + 1) p).overlap = supplementTubeOverlap (δ₀ (N + 1)) (R₀ (N + 1)) :=
        (hS.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.succ_le_succ (Nat.zero_le N)) p hpU).2
      have hd : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => (E₀.stage (N + 1) v.1).logCoeff i j (m + 1) v.2)
          (U ×ˢ supplementTubeOverlap (δ₀ (N + 1)) (R₀ (N + 1)) j i) :=
        hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j (m + 1) (Nat.succ_le_of_lt hm)
      have hy_in : y ∈ supplementTubeOverlap (δ₀ (N + 1)) (R₀ (N + 1)) j i := by rwa [hov_eq] at hy
      have hopen_ov : IsOpen (supplementTubeOverlap (δ₀ (N + 1)) (R₀ (N + 1)) j i) := by
        rw [← hov_eq]; exact (hMInv.1.2.1.2.1 j i).1
      exact (hOsg (GenerationParam k × P9Pt) _ _ (hU_open.prod hopen_ov) hd (p, y) ⟨hpU, hy_in⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
    have hGrHol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => (E₀.stage (N + 1) p).graph i u.1 u.2)
        (ball (0 : MPt) (rPt₀ (N + 1)) ×ˢ ball (0 : K5Dir) (rDir₀ (N + 1))) := fun i l => by
      by_cases hl : l ≤ N + 1
      · have hd := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i l hl
        exact hd.comp ((differentiableOn_const (c := p)).prodMk differentiableOn_id) (fun _ h => ⟨hpU, h⟩)
      · have hzero : (fun u : MPt × K5Dir => jetCoeff (N + 1) ((E₀.stage (N + 1) p).graph i u.1 u.2) l) = fun _ => 0 :=
          funext fun u => (hJCB (N + 1)).2.2.1 _ l (lt_of_not_ge hl)
        rw [hzero]; exact differentiableOn_const (c := (0 : ℂ))
    exact c1b_stageSucc_canonical (a.label p) (a.input p) (E₀.stage (N + 1) p) (E₁.stage (N + 1) p) (E₀.readout (N + 1) p)
      hP hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1
      (hTube_mono_hyp (N + 1)).1 (hTube_mono_hyp (N + 1)).2.1 (hrPt'_props (N + 1)).1 (hrPt'_props (N + 1)).2.1.le
      (hrDir'_props (N + 1)).1 (hrDir'_props (N + 1)).2.1 (hrDir'_props (N + 1)).2.2
      (hTube_bounds (N + 1)).2.1 rfl (hrPt'_props (N + 1)).2.2 (hTube_bounds (N + 1)).2.2.2.2
      (hη_succ N).1 (hη_succ N).2.1 (hS.2.2.2.2.2.2.2.2.2.1 p hpU)
      (hS.2.2.2.2.2.2.2.2.2.2.1 p hpU).2 (hE1_ch (N + 1) p hpU) (hE1_ov (N + 1) p hpU)
      ⟨rfl, rfl, rfl, rfl⟩ hMInv.1.1 hMInv.2.2.2.2.2.1 hMInv.2.2.2.2.2.2
      hMInv.1.2.1 hFinSm hPtIndSm hMInv.1.2.2.1 hCubicSm hMInv.2.1 hLogsBig
      hGrHol (hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hpU) (hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hpU)
      (fun a₁ b₁ w hw => (hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₁ b₁ (p, w) ⟨hpU, hw⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl)
      (fun w hw => (hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (p, w) ⟨hpU, hw⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl)
      (fun x hx => (hS.2.2.2.2.2.2.2.2.2.2.2.2.1 p hpU x hx).2)
      (fun a₁ b₁ w hw => ((hη_succ N).2.2.2 a₁ b₁ (p, w) ⟨hp₀, hw⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl)
      ((hη_succ N).2.2.1 p hp₀)
  let R_can : (N : ℕ) → GenerationParam k → SourceStageReadout := fun N p =>
    match N with
    | 0 => if p ∈ U₀ then c1bFlatReadout (a.label p) (rPt' 0) (rDir' 0) (ρ₀ 0) else E₁.readout 0 p
    | m + 1 => if hp : p ∈ U₀ then Classical.choose (hCan_succ_ex m p hp) else E₁.readout (m + 1) p
  let E' : Sec5ExecutionTranscript k := c1bSpliceTranscript E₁ U₀ R_can
  have hStageFields := c1b_splice_stageFields E₁ U₀ R_can
  have hStage0_can : ∀ p ∈ U₀,
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (E'.stage 0 p) (E'.readout 0 p) ∧
      IsAnalyticSourceReadout (E'.stage 0 p) (E'.readout 0 p) ∧
      IsSec5ReadoutMarked 0 (E'.readout 0 p) ∧
      (∀ i, ∀ w ∈ k5Tube (δ_sm 0) (R_sm 0),
        ball (0 : ℂ) (ρ₀ 0) ⊆ (E'.readout 0 p).rayDomain i w ∧
        (∀ t ∈ ball (0 : ℂ) (ρ₀ 0),
          (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => (E'.readout 0 p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
          (E'.readout 0 p).lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
          (E'.readout 0 p).lift.rayDir 0 i w t = (w 2, w 4) ∧
          (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => (E'.readout 0 p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
          jetTrunc 0 (fun ε => metricPair ((E'.readout 0 p).lift.auxMetric ε ((E'.readout 0 p).lift.rayPoint ε i w t))
            (deriv ((E'.readout 0 p).lift.rayPoint ε i w) t) (deriv ((E'.readout 0 p).lift.rayPoint ε i w) t)) = 0 ∧
          ∀ m : Index, jetTrunc 0 (fun ε =>
            deriv (fun s => deriv ((E'.readout 0 p).lift.rayPoint ε i w) s m) t +
              christoffelAction ((E'.readout 0 p).lift.auxMetric ε) ((E'.readout 0 p).lift.rayPoint ε i w t)
                (deriv ((E'.readout 0 p).lift.rayPoint ε i w) t) (deriv ((E'.readout 0 p).lift.rayPoint ε i w) t) m) = 0) ∧
        ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
          IsOpticalFundamentalOn (ball (0 : ℂ) (ρ₀ 0)) (ft14LightStageOptPot (E'.readout 0 p).lift q.1 i q.2)
            (fun t => (E'.readout 0 p).lift.fundamental q.1 i t q.2)) ∧
      ∀ i j, ∀ z ∈ (E'.stage 0 p).overlap i j, (E'.readout 0 p).lift.hitTime 0 i j z = ft2HitTime i j z := fun p hp₀ => by
    have hpU : p ∈ U := hU₀_sub_U hp₀
    have hpB : p ∈ a.base := hU₀_base hp₀
    have hFit0 := (c1b_chartFit_of_tube (E₁.stage 0 p) (hTube_mono_hyp 0).1 (hTube_mono_hyp 0).2.1
      (hTube_bounds 0).2.1 rfl (hTube_bounds 0).2.2.2.2 (hE1_ch 0 p hpU) (hE1_ov 0 p hpU)).1
    have h0 := c1b_stage0_canonical (a.label p) (a.input p) (E₁.stage 0 p)
      (hrPt'_props 0).1 (hrDir'_props 0).1 (hTube_bounds 0).2.2.2.1 (hE1_ch 0 p hpU) (hE1_ov 0 p hpU)
      (hE1_V2.1.1.1.2.2.2 p hpB).2.1 (hE1_V2.1.1.1.2.2.2 p hpB).2.2.1
      (fun x hx i q => (hStage0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hpU x (ball_subset_ball (hrPt'_props 0).2.1.le hx) i q)
      hFit0
    simpa only [E', c1bSpliceTranscript, R_can, hp₀, ↓reduceIte] using h0
  have hStageSucc_can : ∀ N, ∀ p (hp₀ : p ∈ U₀),
      (E'.readout (N + 1) p).pointRadius = rPt' (N + 1) ∧
      (E'.readout (N + 1) p).directionRadius = rDir' (N + 1) ∧
      (E'.readout (N + 1) p).lift.density = (E₀.readout (N + 1) p).lift.density ∧
      (E'.readout (N + 1) p).lift.rawMetric = ft5RawOfAux (fun e => ft4GraphLift (E₀.stage (N + 1) p).graph e (false, false))
        (E₀.readout (N + 1) p).lift.density ∧
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (E'.stage (N + 1) p) (E'.readout (N + 1) p) ∧
      IsAnalyticSourceReadout (E'.stage (N + 1) p) (E'.readout (N + 1) p) ∧
      IsSec5ReadoutMarked (N + 1) (E'.readout (N + 1) p) ∧
      FT14LightStageChartFit (E'.stage (N + 1) p) (rPt' (N + 1)) (rDir' (N + 1)) (ρ₀ (N + 1)) ∧
      (∀ i, ∀ w ∈ k5Tube (δ_sm (N + 1)) (R_sm (N + 1)),
        ball (0 : ℂ) (ρ₀ (N + 1)) ⊆ (E'.readout (N + 1) p).rayDomain i w ∧
        ‖w 2‖ < rDir' (N + 1) ∧ ‖w 4‖ < rDir' (N + 1) ∧
        ‖ft2RayBase i w‖ + (2 * ρ₀ (N + 1)) * ‖ft2RayDir i w‖ < rPt' (N + 1) ∧
        (∀ t ∈ ball (0 : ℂ) (ρ₀ (N + 1)),
          (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => (E'.readout (N + 1) p).lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
          (E'.readout (N + 1) p).lift.rayPoint 0 i w t = ft2RayPoint i w t ∧
          (E'.readout (N + 1) p).lift.rayDir 0 i w t = (w 2, w 4) ∧
          (∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => (E'.readout (N + 1) p).lift.fundamental v.1 i v.2.2 v.2.1 a' b') (0, w, t)) ∧
          jetTrunc (N + 1) (fun ε => metricPair ((E'.readout (N + 1) p).lift.auxMetric ε ((E'.readout (N + 1) p).lift.rayPoint ε i w t))
            (deriv ((E'.readout (N + 1) p).lift.rayPoint ε i w) t) (deriv ((E'.readout (N + 1) p).lift.rayPoint ε i w) t)) = 0 ∧
          ∀ m : Index, jetTrunc (N + 1) (fun ε =>
            deriv (fun s => deriv ((E'.readout (N + 1) p).lift.rayPoint ε i w) s m) t +
              christoffelAction ((E'.readout (N + 1) p).lift.auxMetric ε) ((E'.readout (N + 1) p).lift.rayPoint ε i w t)
                (deriv ((E'.readout (N + 1) p).lift.rayPoint ε i w) t) (deriv ((E'.readout (N + 1) p).lift.rayPoint ε i w) t) m) = 0) ∧
        ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), w),
          IsOpticalFundamentalOn (ball (0 : ℂ) (ρ₀ (N + 1))) (ft14LightStageOptPot (E'.readout (N + 1) p).lift q.1 i q.2)
            (fun t => (E'.readout (N + 1) p).lift.fundamental q.1 i t q.2)) ∧
      (∀ i j, ∀ z ∈ (E'.stage (N + 1) p).overlap i j, (E'.readout (N + 1) p).lift.hitTime 0 i j z = ft2HitTime i j z) ∧
      ∀ i, ∀ z ∈ (E'.stage (N + 1) p).chart i,
        jetTrunc (N + 1) (fun ε => (E'.readout (N + 1) p).lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0 := fun N p hp₀ => by
    have hsp := Classical.choose_spec (hCan_succ_ex N p hp₀)
    dsimp only [E', c1bSpliceTranscript, R_can]
    simp only [hp₀, ↓reduceDIte, ↓reduceIte]
    have hirr := c1b_stage_trialCauchy_irrel (a.label p) (a.input p)
      { E₁.stage (N + 1) p with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState (Classical.choose (hCan_succ_ex N p hp₀)).lift ε i z q) }
      (Classical.choose (hCan_succ_ex N p hp₀)) (rPt := rPt' (N + 1)) (rDir := rDir' (N + 1)) (ρ₀ := ρ₀ (N + 1))
      (fun i z q => jetCoeffLift N (if p ∈ U₀ then jetTrunc N (fun ε => finiteSourceState (R_can N p).lift ε i z q) else (E₁.stage N p).cauchy i z q))
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hirr.1 hsp.2.2.2.2.1, hirr.2.1 hsp.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.1, hirr.2.2 hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨hStrictV2', hAn', hMark', hSupp'⟩ := c1b_splice_preserves_v2 P a E₁ U₀ R_can hE1_V2 hE1_Supp
    (fun N p hp₀ => by cases N <;> simp [R_can, hp₀])
    (fun p _ hp₀ N => by
      cases N with
      | zero => exact ⟨(hStage0_can p hp₀).1, (hStage0_can p hp₀).2.1, (hStage0_can p hp₀).2.2.1⟩
      | succ m => exact ⟨(hStageSucc_can m p hp₀).2.2.2.2.1, (hStageSucc_can m p hp₀).2.2.2.2.2.1, (hStageSucc_can m p hp₀).2.2.2.2.2.2.1⟩)
  have hExec' := hStrictV2'.1
  have hStageStrict : ∀ p ∈ U₀, ∀ N,
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (E'.stage N p) (E'.readout N p) ∧
      IsAnalyticSourceReadout (E'.stage N p) (E'.readout N p) ∧
      IsSec5ReadoutMarked N (E'.readout N p) := fun p hp₀ N => by
    cases N with
    | zero => exact ⟨(hStage0_can p hp₀).1, (hStage0_can p hp₀).2.1, (hStage0_can p hp₀).2.2.1⟩
    | succ m => exact ⟨(hStageSucc_can m p hp₀).2.2.2.2.1, (hStageSucc_can m p hp₀).2.2.2.2.2.1, (hStageSucc_can m p hp₀).2.2.2.2.2.2.1⟩
  have hRawAn' : ∀ N, ∀ a₁ b₁ : Index, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => (E'.readout N v.1).lift.rawMetric v.2.1 v.2.2 a₁ b₁)
      (U₀ ×ˢ (ball (0 : ℂ) (η' N) ×ˢ ball (0 : MPt) (rPt' N))) := fun N a₁ b₁ => by
    cases N with
    | zero =>
      intro v hv
      refine (analyticAt_const (v := FixedTangent.metric a₁ b₁)).congr ?_
      filter_upwards [(hU₀_open.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with w ⟨hw0, _, _⟩
      change FixedTangent.metric a₁ b₁ = (R_can 0 w.1).lift.rawMetric w.2.1 w.2.2 a₁ b₁
      dsimp only [R_can]; simp only [hw0, ↓reduceIte]; rfl
    | succ m =>
      intro v hv
      refine ((hη_succ m).2.2.2 a₁ b₁ v hv).congr ?_
      filter_upwards [(hU₀_open.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with w ⟨hw0, _, _⟩
      exact (congrFun (congrFun (congrFun (congrFun (hStageSucc_can m w.1 hw0).2.2.2.1 w.2.1) w.2.2) a₁) b₁).symm
  have hDenAn' : ∀ N, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => (E'.readout N v.1).lift.density v.2.1 v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) (η' N) ×ˢ ball (0 : MPt) (rPt' N))) := fun N => by
    cases N with
    | zero =>
      intro v hv
      refine (analyticAt_const (v := (1 : ℂ))).congr ?_
      filter_upwards [(hU₀_open.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with w ⟨hw0, _, _⟩
      change (1 : ℂ) = (R_can 0 w.1).lift.density w.2.1 w.2.2
      dsimp only [R_can]; simp only [hw0, ↓reduceIte]; rfl
    | succ m =>
      intro v ⟨hv0, hvε, hvx⟩
      have hS := hStage0 (m + 1)
      have h1 := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 v ⟨hU₀_sub_U hv0, ball_subset_ball (hη_succ m).2.1 hvε, ball_subset_ball (hrPt'_props (m + 1)).2.1.le hvx⟩
      refine h1.congr ?_
      filter_upwards [(hU₀_open.prod (isOpen_ball.prod isOpen_ball)).mem_nhds ⟨hv0, hvε, hvx⟩] with w ⟨hw0, _, _⟩
      exact (congrFun (congrFun (hStageSucc_can m w.1 hw0).2.2.1 w.2.1) w.2.2).symm
  have hη'_pos : ∀ N, 0 < η' N := fun N => by cases N with | zero => norm_num | succ m => exact (hη_succ m).1
  have hRad' : ∀ N, ∀ p ∈ U₀, (E'.readout N p).pointRadius = rPt' N ∧ (E'.readout N p).directionRadius = rDir' N := fun N p hp₀ => by
    cases N with
    | zero =>
      change (R_can 0 p).pointRadius = rPt' 0 ∧ (R_can 0 p).directionRadius = rDir' 0
      dsimp only [R_can]; simp only [hp₀, ↓reduceIte]; exact ⟨rfl, rfl⟩
    | succ m => exact ⟨(hStageSucc_can m p hp₀).1, (hStageSucc_can m p hp₀).2.1⟩
  have hRad'_le : ∀ N, ∀ p ∈ U₀, rPt' N ≤ (E'.readout N p).pointRadius ∧ rDir' N ≤ (E'.readout N p).directionRadius :=
    fun N p hp₀ => ⟨(hRad' N p hp₀).1.ge, (hRad' N p hp₀).2.ge⟩
  have hDenFlat' : ∀ N, ∀ p ∈ U₀, ∀ x ∈ ball (0 : MPt) (rPt' N), (R_can N p).lift.density 0 x = 1 := fun N p hp₀ x hx => by
    cases N with
    | zero => dsimp only [R_can]; simp only [hp₀, ↓reduceIte]; rfl
    | succ m =>
      change (E'.readout (m + 1) p).lift.density 0 x = 1
      rw [(hStageSucc_can m p hp₀).2.2.1]
      exact ((hStage0 (m + 1)).2.2.2.2.2.2.2.2.2.2.2.2.1 p (hU₀_sub_U hp₀) x (ball_subset_ball (hrPt'_props (m + 1)).2.1.le hx)).2
  have hFamV2' : HasFamilyUniformSec5TranscriptV2 P a E' :=
    ⟨hStrictV2', hAn', hMark', fun N =>
      ⟨U₀, rPt' N, rDir' N, δ_sm N, R_sm N, hU₀_open, hret_U₀, hU₀_base,
       (hrPt'_props N).1, (hrDir'_props N).1, (hTube_mono_hyp N).1, (hTube_mono_hyp N).2.1,
       fun p hp₀ => ⟨(hRad'_le N p hp₀).1, (hRad'_le N p hp₀).2, fun i => by rw [(hStageFields N p).1, hE1_ch N p (hU₀_sub_U hp₀)]⟩,
       fun a₁ b₁ => ⟨η' N, hη'_pos N, hRawAn' N a₁ b₁⟩,
       ⟨η' N, hη'_pos N, hDenAn' N⟩⟩⟩
  have hFamV3' : HasFamilyUniformSec5TranscriptV3 P a U₀ E' :=
    ⟨hU₀_open, hret_U₀, hclU₀_base, hclU₀_comp, hFamV2', fun N =>
      ⟨rPt' N, rDir' N, δ_sm N, R_sm N, η' N,
       (hrPt'_props N).1, (hrDir'_props N).1, (hTube_mono_hyp N).1, (hTube_mono_hyp N).2.1, hη'_pos N,
       fun p hp₀ => ⟨(hRad'_le N p hp₀).1, (hRad'_le N p hp₀).2, fun i => by rw [(hStageFields N p).1, hE1_ch N p (hU₀_sub_U hp₀)]⟩,
       hRawAn' N, hDenAn' N⟩⟩
  have hStageData' : ∀ N : ℕ, IsFamilyUniformStageData P a U₀ (δ_sm N) (R_sm N) (rPt' N) (rDir' N) (η' N)
      (fun p => (E'.stage N p, E'.readout N p)) := fun N =>
    c1b_splice_stageData P a E₀ E₁ U U₀ R_can hU₀_open hU₀_sub_U hU₀_base
      (hTube_mono_hyp N).1 (hTube_mono_hyp N).2.1 (hTube_bounds N).2.2.1
      (hrPt'_props N).1 (hrPt'_props N).2.1.le (hrDir'_props N).1 (hrDir'_props N).2.2
      (hTube_bounds N).1 ((hTube_bounds N).2.1.trans (hrDir'_props N).2.1).le (hη'_pos N)
      (hStage0 N) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (hE1_ch N) (hE1_ov N) hExec'
      (fun p hp₀ => hStageStrict p hp₀ N) (hRad'_le N) (hDenFlat' N) (hRawAn' N) (hDenAn' N)
  have hFixedU₀' : ∀ p ∈ U₀,
      (∀ i j, P.independent i j → ∀ z ∈ (E'.stage 1 p).overlap j i,
        (E'.zeroLift 0 p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
      ∀ N : ℕ,
        (∀ x ∈ Metric.ball (0 : MPt) (E'.readout N p).pointRadius,
          residue N ((E'.stage N p).density x) = 1 ∧
          (∀ i (q : K5Dir), ‖q‖ < (E'.readout N p).directionRadius →
            residue N ((E'.stage N p).graph i x q) = ft2FlatScalar i x q) ∧
          ∀ a₁ b₁ : Bool,
            (E'.stage N p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
              algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
        (∀ x ∈ Metric.ball (0 : MPt) (E'.trialReadout N p).pointRadius,
          (∀ i (q : K5Dir), ‖q‖ < (E'.trialReadout N p).directionRadius →
            residue (N + 1) ((E'.trial N p).graph i x q) = ft2FlatScalar i x q) ∧
          ∀ a₁ b₁ : Bool,
            (E'.trial N p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
              algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
        (∀ i j,
          (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => (E'.zeroLift N p).point i j z q)
            ((E'.stage (N + 1) p).overlap i j)) ∧
          ∀ z ∈ (E'.stage (N + 1) p).overlap i j,
            (fun q => residue (N + 1) ((E'.zeroLift N p).point i j z q)) = k5Transition i j z) ∧
        (∀ i, ∀ z ∈ (E'.stage N p).chart i,
          (E'.readout N p).lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
          (E'.readout N p).lift.rayDir 0 i z 0 = (z 2, z 4) ∧
          jetTrunc N (fun ε => (E'.readout N p).lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0) := by
    intro p hp₀
    have hpU : p ∈ U := hU₀_sub_U hp₀
    have hF0 := hFixedU0 p hpU
    have hOvSub : ∀ M i j, (E'.stage M p).overlap i j ⊆ (E₀.stage M p).overlap i j := fun M i j => by
      rw [(hStageFields M p).2.1]
      exact Set.inter_subset_left
    have hTrG : ∀ M, (E'.trial M p).graph = (E₀.trial M p).graph := fun M => by
      dsimp only [E', c1bSpliceTranscript, E₁, p59ShrinkTranscriptTubes]; simp only [hp₀, ↓reduceIte]
    refine ⟨fun i j hij z hz => hF0.1 i j hij z (hOvSub 1 j i hz), fun N => ⟨?_, ?_, ?_, ?_⟩⟩
    · intro x hx
      rw [(hRad' N p hp₀).1] at hx
      have hSD := hStageData' N
      exact ⟨(hSD.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp₀ x hx).1,
        fun i q _ => hSD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp₀ x hx i q,
        hSD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp₀ x hx⟩
    · intro x hx
      have h1 := (hF0.2 N).1 x hx
      rw [hTrG N]
      exact h1
    · intro i j
      have h1 := (hF0.2 N).2 i j
      exact ⟨fun q l => (h1.1 q l).mono (hOvSub (N + 1) i j), fun z hz => h1.2 z (hOvSub (N + 1) i j hz)⟩
    · intro i z hz
      have hzt : z ∈ k5Tube (δ_sm N) (R_sm N) := by
        rw [(hStageFields N p).1, hE1_ch N p hpU] at hz; exact hz
      cases N with
      | zero =>
        have h0 := (hStage0_can p hp₀).2.2.2.1 i z hzt
        have ht0 := h0.2.1 0 (mem_ball_self (hTube_bounds 0).2.2.2.1)
        refine ⟨by simpa [ft2RayPoint] using ht0.2.1, ht0.2.2.1, ?_⟩
        have hval0 : (fun ε => (E'.readout 0 p).lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = fun _ => 0 := by
          funext ε
          change (R_can 0 p).lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1) = 0
          dsimp only [R_can]; simp only [hp₀, ↓reduceIte]
          change ft2RayPoint i z 0 (p1Other i.2, p1Other i.1) = 0
          rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayPoint, ft2RayBase, ft2Coord, p1Hat, p1Other]
        rw [hval0]; exact hJC.1.2.2.2.1 0
      | succ m =>
        have hm := hStageSucc_can m p hp₀
        have ht0 := (hm.2.2.2.2.2.2.2.2.1 i z hzt).2.2.2.2.1 0 (mem_ball_self (hTube_bounds (m + 1)).2.2.2.1)
        exact ⟨by simpa [ft2RayPoint] using ht0.2.1, ht0.2.2.1, hm.2.2.2.2.2.2.2.2.2.2 i z hz⟩
  have hNC_U₀' : ∀ p ∈ U₀, ∀ N : ℕ, HasNonCircularSec5TrialStageAt P a E' N p := fun p hp₀ N => by
    have hTrEq : (E'.trial N p).chart = (E₀.trial N p).chart ∧
        (E'.trial N p).overlap = (E₀.trial N p).overlap ∧
        (E'.trial N p).logCoeff = (E₀.trial N p).logCoeff ∧
        (E'.trial N p).point = (E₀.trial N p).point ∧
        (E'.trial N p).graph = (E₀.trial N p).graph ∧
        (E'.trial N p).density = (E₀.trial N p).density := by
      dsimp only [E', c1bSpliceTranscript, E₁, p59ShrinkTranscriptTubes]
      simp [hp₀]
    exact c1b_nonCircular_transfer (hNC0 p (hU₀_sub_U hp₀) N)
      hTrEq.1 hTrEq.2.1 hTrEq.2.2.1 hTrEq.2.2.2.1 hTrEq.2.2.2.2.1 hTrEq.2.2.2.2.2
      rfl (hStageFields (N + 1) p).2.2.2.2.2.2.2.2.1 (hStageFields (N + 1) p).2.2.2.2.2.2.2.2.2.1
      (hStageFields (N + 1) p).2.2.1
      (fun i j => by rw [(hStageFields (N + 1) p).2.1]; exact Set.inter_subset_left)
  have hAdjacent' :
      (∀ p ∈ U₀, ∀ N : ℕ,
        (∀ x ∈ Metric.ball (0 : MPt) (E'.readout (N + 1) p).pointRadius, ∀ i : K5Chart,
          ∀ q ∈ Metric.ball (0 : K5Dir) (E'.readout (N + 1) p).directionRadius,
            restriction N ((E'.stage (N + 1) p).graph i x q) = (E'.stage N p).graph i x q) ∧
        ∀ x : MPt, restriction N ((E'.stage (N + 1) p).density x) = (E'.stage N p).density x) := by
    intro p hp₀ N
    have hpU := hU₀_sub_U hp₀
    obtain ⟨_, _, _, _, _, _, _, _, _, hRad0, _⟩ := hStage0 (N + 1)
    have hGraph (M : ℕ) : (E'.stage M p).graph = (E₀.stage M p).graph :=
      (hStageFields M p).2.2.2.2.1
    have hDensity (M : ℕ) : (E'.stage M p).density = (E₀.stage M p).density :=
      (hStageFields M p).2.2.2.2.2.1
    refine ⟨?_, fun x => ?_⟩
    · intro x hx i q hq
      rw [hGraph (N + 1), hGraph N]
      rw [(hRad' (N + 1) p hp₀).1] at hx
      rw [(hRad' (N + 1) p hp₀).2] at hq
      exact (hAdjacent0 p hpU N).1 x
        (ball_subset_ball ((hrPt'_props (N + 1)).2.1.le.trans (hRad0 p hpU).1) hx) i q
        (ball_subset_ball ((hrDir'_props (N + 1)).2.2.trans (hRad0 p hpU).2) hq)
    · rw [hDensity (N + 1), hDensity N]
      exact (hAdjacent0 p hpU N).2 x
  refine ⟨E', U₀, hU₀_open, hret_U₀, hclU₀_base, hclU₀_comp, hFamV2', hSupp', hFamV3', hNC_U₀', hFixedU₀',
    hAdjacent', fun N => ?_⟩
  refine ⟨δ_sm N, R_sm N, rPt' N, rDir' N, η' N, ρ₀ N, (hTube_bounds N).2.2.2.1, hStageData' N, fun p hp₀ => ?_⟩
  cases N with
  | zero =>
    have hcf := c1b_chartFit_of_tube (E'.stage 0 p) (hTube_mono_hyp 0).1 (hTube_mono_hyp 0).2.1
      (hTube_bounds 0).2.1 rfl (hTube_bounds 0).2.2.2.2
      (by rw [(hStageFields 0 p).1, hE1_ch 0 p (hU₀_sub_U hp₀)])
      (by rw [(hStageFields 0 p).2.1, hE1_ov 0 p (hU₀_sub_U hp₀)])
    have h0 := hStage0_can p hp₀
    exact ⟨hcf.1, fun i w hw => ⟨(h0.2.2.2.1 i w hw).1, (hcf.2 i w hw).1, (hcf.2 i w hw).2.1, (hcf.2 i w hw).2.2,
      (h0.2.2.2.1 i w hw).2.1, (h0.2.2.2.1 i w hw).2.2⟩, h0.2.2.2.2⟩
  | succ m =>
    have hm := hStageSucc_can m p hp₀
    exact ⟨hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1⟩

private noncomputable def c1bFiberSplice {k : ℕ} (U₀ : Set (GenerationParam k)) (a : GenerationInput k)
    (E_U : Sec5ExecutionTranscript k)
    (E_pt : ∀ p, p ∈ a.base → Sec5ExecutionTranscript 0) : Sec5ExecutionTranscript k where
  stage := fun N p => if p ∈ U₀ then E_U.stage N p else if hp : p ∈ a.base then (E_pt p hp).stage N 0 else E_U.stage N p
  readout := fun N p => if p ∈ U₀ then E_U.readout N p else if hp : p ∈ a.base then (E_pt p hp).readout N 0 else E_U.readout N p
  zeroLift := fun N p => if p ∈ U₀ then E_U.zeroLift N p else if hp : p ∈ a.base then (E_pt p hp).zeroLift N 0 else E_U.zeroLift N p
  trial := fun N p => if p ∈ U₀ then E_U.trial N p else if hp : p ∈ a.base then (E_pt p hp).trial N 0 else E_U.trial N p
  trialReadout := fun N p => if p ∈ U₀ then E_U.trialReadout N p else if hp : p ∈ a.base then (E_pt p hp).trialReadout N 0 else E_U.trialReadout N p
  beforeConstant := fun N p => if p ∈ U₀ then E_U.beforeConstant N p else if hp : p ∈ a.base then (E_pt p hp).beforeConstant N 0 else E_U.beforeConstant N p
  beforeConstantReadout := fun N p => if p ∈ U₀ then E_U.beforeConstantReadout N p else if hp : p ∈ a.base then (E_pt p hp).beforeConstantReadout N 0 else E_U.beforeConstantReadout N p

private theorem c1b_fixedRule_canonical_impl [C1bCtx] :
    T_5_9_fixed_rule_canonical_transcript_adjacent_v1 := by
  refine ⟨?_, ?_⟩
  · -- Clause (1)
    obtain ⟨P, hP_rep, hFam⟩ := hFamTr
    refine ⟨P, hP_rep, fun {k} a ha => ?_⟩
    obtain ⟨E_U, U₀, hU₀_open, hret_U₀, hclU₀_base, hclU₀_comp, hV2_U, hSupp_U, hV3_U, hNC_U, hFix_U, hAdjacent_U, hCan_U⟩ :=
      c1b_local_fixedRule_canonical hP_rep hFam a ha
    have hPtEx : ∀ p (hp : p ∈ a.base),
        ∃ (Ep : Sec5ExecutionTranscript 0),
          HasFamilyUniformSec5TranscriptV2 P (singleGenerationInput (a.label p) (a.input p)) Ep ∧
          HasSec5TranscriptSupplementCore P (singleGenerationInput (a.label p) (a.input p)) Ep ∧
          (∀ N : ℕ, HasNonCircularSec5TrialStageAt P (singleGenerationInput (a.label p) (a.input p)) Ep N 0) ∧
          ((∀ i j, P.independent i j → ∀ z ∈ (Ep.stage 1 0).overlap j i,
              (Ep.zeroLift 0 0).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
            ∀ N : ℕ,
              (∀ x ∈ Metric.ball (0 : MPt) (Ep.readout N 0).pointRadius,
                residue N ((Ep.stage N 0).density x) = 1 ∧
                (∀ i (q : K5Dir), ‖q‖ < (Ep.readout N 0).directionRadius →
                  residue N ((Ep.stage N 0).graph i x q) = ft2FlatScalar i x q) ∧
                ∀ a₁ b₁ : Bool,
                  (Ep.stage N 0).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
                    algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
              (∀ x ∈ Metric.ball (0 : MPt) (Ep.trialReadout N 0).pointRadius,
                (∀ i (q : K5Dir), ‖q‖ < (Ep.trialReadout N 0).directionRadius →
                  residue (N + 1) ((Ep.trial N 0).graph i x q) = ft2FlatScalar i x q) ∧
                ∀ a₁ b₁ : Bool,
                  (Ep.trial N 0).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
                    algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
              (∀ i j,
                (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => (Ep.zeroLift N 0).point i j z q)
                  ((Ep.stage (N + 1) 0).overlap i j)) ∧
                ∀ z ∈ (Ep.stage (N + 1) 0).overlap i j,
                  (fun q => residue (N + 1) ((Ep.zeroLift N 0).point i j z q)) = k5Transition i j z) ∧
              (∀ i, ∀ z ∈ (Ep.stage N 0).chart i,
                (Ep.readout N 0).lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
                (Ep.readout N 0).lift.rayDir 0 i z 0 = (z 2, z 4) ∧
                jetTrunc N (fun ε => (Ep.readout N 0).lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0)) := by
      intro p hp
      have hIn_p : IsGenerationInput (singleGenerationInput (a.label p) (a.input p)) :=
        ⟨isOpen_univ, isCompact_singleton, Set.singleton_nonempty 0, Set.subset_univ _,
          fun _ _ => ha.2.2.2.2.1 p hp, Or.inl rfl⟩
      obtain ⟨Ep, Up, _, hret_p, _, _, hV2_p, hSupp_p, _, hNC_p, hFix_p, _, _⟩ :=
        c1b_local_fixedRule_canonical hP_rep hFam (singleGenerationInput (a.label p) (a.input p)) hIn_p
      have h0p : (0 : GenerationParam 0) ∈ Up := hret_p (Set.mem_singleton 0)
      exact ⟨Ep, hV2_p, hSupp_p, hNC_p 0 h0p, hFix_p 0 h0p⟩
    let E_pt : ∀ p, p ∈ a.base → Sec5ExecutionTranscript 0 := fun p hp => Classical.choose (hPtEx p hp)
    have hE_pt : ∀ p (hp : p ∈ a.base),
        HasFamilyUniformSec5TranscriptV2 P (singleGenerationInput (a.label p) (a.input p)) (E_pt p hp) ∧
        HasSec5TranscriptSupplementCore P (singleGenerationInput (a.label p) (a.input p)) (E_pt p hp) ∧
        (∀ N : ℕ, HasNonCircularSec5TrialStageAt P (singleGenerationInput (a.label p) (a.input p)) (E_pt p hp) N 0) ∧
        ((∀ i j, P.independent i j → ∀ z ∈ ((E_pt p hp).stage 1 0).overlap j i,
            ((E_pt p hp).zeroLift 0 0).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
          ∀ N : ℕ,
            (∀ x ∈ Metric.ball (0 : MPt) ((E_pt p hp).readout N 0).pointRadius,
              residue N (((E_pt p hp).stage N 0).density x) = 1 ∧
              (∀ i (q : K5Dir), ‖q‖ < ((E_pt p hp).readout N 0).directionRadius →
                residue N (((E_pt p hp).stage N 0).graph i x q) = ft2FlatScalar i x q) ∧
              ∀ a₁ b₁ : Bool,
                ((E_pt p hp).stage N 0).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
                  algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
            (∀ x ∈ Metric.ball (0 : MPt) ((E_pt p hp).trialReadout N 0).pointRadius,
              (∀ i (q : K5Dir), ‖q‖ < ((E_pt p hp).trialReadout N 0).directionRadius →
                residue (N + 1) (((E_pt p hp).trial N 0).graph i x q) = ft2FlatScalar i x q) ∧
              ∀ a₁ b₁ : Bool,
                ((E_pt p hp).trial N 0).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
                  algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
            (∀ i j,
              (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => ((E_pt p hp).zeroLift N 0).point i j z q)
                (((E_pt p hp).stage (N + 1) 0).overlap i j)) ∧
              ∀ z ∈ ((E_pt p hp).stage (N + 1) 0).overlap i j,
                (fun q => residue (N + 1) (((E_pt p hp).zeroLift N 0).point i j z q)) = k5Transition i j z) ∧
            (∀ i, ∀ z ∈ ((E_pt p hp).stage N 0).chart i,
              ((E_pt p hp).readout N 0).lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
              ((E_pt p hp).readout N 0).lift.rayDir 0 i z 0 = (z 2, z 4) ∧
              jetTrunc N (fun ε => ((E_pt p hp).readout N 0).lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0)) :=
      fun p hp => Classical.choose_spec (hPtEx p hp)
    let E_fin : Sec5ExecutionTranscript k := c1bFiberSplice U₀ a E_U E_pt
    have hEqU : ∀ p ∈ U₀, ∀ N,
        E_fin.stage N p = E_U.stage N p ∧ E_fin.readout N p = E_U.readout N p ∧
        E_fin.zeroLift N p = E_U.zeroLift N p ∧ E_fin.trial N p = E_U.trial N p ∧
        E_fin.trialReadout N p = E_U.trialReadout N p ∧
        E_fin.beforeConstant N p = E_U.beforeConstant N p ∧
        E_fin.beforeConstantReadout N p = E_U.beforeConstantReadout N p := fun p hp₀ _ => by
      simp [E_fin, c1bFiberSplice, hp₀]
    have hEqOut : ∀ p (hp : p ∈ a.base), p ∉ U₀ → ∀ N,
        E_fin.stage N p = (E_pt p hp).stage N 0 ∧ E_fin.readout N p = (E_pt p hp).readout N 0 ∧
        E_fin.zeroLift N p = (E_pt p hp).zeroLift N 0 ∧ E_fin.trial N p = (E_pt p hp).trial N 0 ∧
        E_fin.trialReadout N p = (E_pt p hp).trialReadout N 0 ∧
        E_fin.beforeConstant N p = (E_pt p hp).beforeConstant N 0 ∧
        E_fin.beforeConstantReadout N p = (E_pt p hp).beforeConstantReadout N 0 := fun p hp hnot _ => by
      simp [E_fin, c1bFiberSplice, hnot, hp]
    have hStrictV2_fin : HasStrictSec5ExecutionTranscriptV2 P a E_fin := by
      refine ⟨⟨⟨hV2_U.1.1.1.1, hV2_U.1.1.1.2.1, hV2_U.1.1.1.2.2.1, fun p hp => ?_⟩, fun p hp N => ?_⟩, fun p hp N => ?_⟩
      · by_cases hp₀ : p ∈ U₀
        · have h := hV2_U.1.1.1.2.2.2 p hp
          refine ⟨fun N => by rw [(hEqU p hp₀ N).1]; exact h.1 N,
            fun i j z hz q => by rw [(hEqU p hp₀ 0).1] at hz ⊢; exact h.2.1 i j z hz q,
            fun x => by rw [(hEqU p hp₀ 0).1]; exact h.2.2.1 x,
            fun z hz => by rw [(hEqU p hp₀ 1).1] at hz ⊢; exact h.2.2.2.1 z hz,
            fun z hz => by rw [(hEqU p hp₀ 1).1] at hz ⊢; exact h.2.2.2.2.1 z hz,
            fun N i j hij z hz q => by rw [(hEqU p hp₀ N).1] at hz ⊢; exact h.2.2.2.2.2.1 N i j hij z hz q,
            fun N i j n => by rw [(hEqU p hp₀ N).1]; exact h.2.2.2.2.2.2.1 N i j n,
            fun N => by rw [(hEqU p hp₀ N).1, (hEqU p hp₀ (N + 1)).1]; exact h.2.2.2.2.2.2.2 N⟩
        · have h := (hE_pt p hp).1.1.1.1.2.2.2 0 (Set.mem_univ 0)
          refine ⟨fun N => by rw [(hEqOut p hp hp₀ N).1]; exact h.1 N,
            fun i j z hz q => by rw [(hEqOut p hp hp₀ 0).1] at hz ⊢; exact h.2.1 i j z hz q,
            fun x => by rw [(hEqOut p hp hp₀ 0).1]; exact h.2.2.1 x,
            fun z hz => by rw [(hEqOut p hp hp₀ 1).1] at hz ⊢; exact h.2.2.2.1 z hz,
            fun z hz => by rw [(hEqOut p hp hp₀ 1).1] at hz ⊢; exact h.2.2.2.2.1 z hz,
            fun N i j hij z hz q => by rw [(hEqOut p hp hp₀ N).1] at hz ⊢; exact h.2.2.2.2.2.1 N i j hij z hz q,
            fun N i j n => by rw [(hEqOut p hp hp₀ N).1]; exact h.2.2.2.2.2.2.1 N i j n,
            fun N => by rw [(hEqOut p hp hp₀ N).1, (hEqOut p hp hp₀ (N + 1)).1]; exact h.2.2.2.2.2.2.2 N⟩
      · by_cases hp₀ : p ∈ U₀
        · have h := hV2_U.1.1.2 p hp N
          dsimp only at h ⊢
          rw [(hEqU p hp₀ N).1, (hEqU p hp₀ (N + 1)).1, (hEqU p hp₀ N).2.1, (hEqU p hp₀ (N + 1)).2.1,
            (hEqU p hp₀ N).2.2.1, (hEqU p hp₀ N).2.2.2.1, (hEqU p hp₀ N).2.2.2.2.1,
            (hEqU p hp₀ N).2.2.2.2.2.1, (hEqU p hp₀ N).2.2.2.2.2.2]
          exact h
        · have h := (hE_pt p hp).1.1.1.2 0 (Set.mem_univ 0) N
          dsimp only at h ⊢
          rw [(hEqOut p hp hp₀ N).1, (hEqOut p hp hp₀ (N + 1)).1, (hEqOut p hp hp₀ N).2.1, (hEqOut p hp hp₀ (N + 1)).2.1,
            (hEqOut p hp hp₀ N).2.2.1, (hEqOut p hp hp₀ N).2.2.2.1, (hEqOut p hp hp₀ N).2.2.2.2.1,
            (hEqOut p hp hp₀ N).2.2.2.2.2.1, (hEqOut p hp hp₀ N).2.2.2.2.2.2]
          exact h
      · by_cases hp₀ : p ∈ U₀
        · have h := hV2_U.1.2 p hp N
          rw [(hEqU p hp₀ N).1, (hEqU p hp₀ N).2.1, (hEqU p hp₀ (N + 1)).1,
            (hEqU p hp₀ N).2.2.2.2.2.1, (hEqU p hp₀ N).2.2.2.2.2.2]
          exact h
        · have h := (hE_pt p hp).1.1.2 0 (Set.mem_univ 0) N
          rw [(hEqOut p hp hp₀ N).1, (hEqOut p hp hp₀ N).2.1, (hEqOut p hp hp₀ (N + 1)).1,
            (hEqOut p hp hp₀ N).2.2.2.2.2.1, (hEqOut p hp hp₀ N).2.2.2.2.2.2]
          exact h
    have hAn_fin : HasAnalyticSec5Readouts a E_fin := fun p hp N => by
      by_cases hp₀ : p ∈ U₀
      · have h := hV2_U.2.1 p hp N
        rw [(hEqU p hp₀ N).1, (hEqU p hp₀ N).2.1, (hEqU p hp₀ N).2.2.2.1, (hEqU p hp₀ N).2.2.2.2.1,
          (hEqU p hp₀ N).2.2.2.2.2.1, (hEqU p hp₀ N).2.2.2.2.2.2]
        exact h
      · have h := (hE_pt p hp).1.2.1 0 (Set.mem_univ 0) N
        rw [(hEqOut p hp hp₀ N).1, (hEqOut p hp hp₀ N).2.1, (hEqOut p hp hp₀ N).2.2.2.1, (hEqOut p hp hp₀ N).2.2.2.2.1,
          (hEqOut p hp hp₀ N).2.2.2.2.2.1, (hEqOut p hp hp₀ N).2.2.2.2.2.2]
        exact h
    have hMark_fin : HasMarkedReadoutMetrics a E_fin := fun p hp N => by
      by_cases hp₀ : p ∈ U₀
      · rw [(hEqU p hp₀ N).2.1]; exact hV2_U.2.2.1 p hp N
      · rw [(hEqOut p hp hp₀ N).2.1]; exact (hE_pt p hp).1.2.2.1 0 (Set.mem_univ 0) N
    have hSupp_fin : HasSec5TranscriptSupplementCore P a E_fin := by
      refine ⟨fun p hp N => ?_, fun p hp i j hij => ?_⟩
      · by_cases hp₀ : p ∈ U₀
        · rw [(hEqU p hp₀ N).2.2.2.2.1]; exact hSupp_U.1 p hp N
        · rw [(hEqOut p hp hp₀ N).2.2.2.2.1]; exact (hE_pt p hp).2.1.1 0 (Set.mem_univ 0) N
      · by_cases hp₀ : p ∈ U₀
        · rw [(hEqU p hp₀ 0).2.2.1, (hEqU p hp₀ 1).1]; exact hSupp_U.2 p hp i j hij
        · rw [(hEqOut p hp hp₀ 0).2.2.1, (hEqOut p hp hp₀ 1).1]; exact (hE_pt p hp).2.1.2 0 (Set.mem_univ 0) i j hij
    have hV2_fin : HasFamilyUniformSec5TranscriptV2 P a E_fin := by
      refine ⟨hStrictV2_fin, hAn_fin, hMark_fin, fun N => ?_⟩
      obtain ⟨rPt, rDir, δT, RT, η, hrPt, hrDir, hδT, hRT, hη, hRadT, hRawA, hDenA⟩ := hV3_U.2.2.2.2.2 N
      refine ⟨U₀, rPt, rDir, δT, RT, hU₀_open, hret_U₀, subset_closure.trans hclU₀_base,
        hrPt, hrDir, hδT, hRT, fun p hp₀ => ?_, fun a₁ b₁ => ⟨η, hη, ?_⟩, ⟨η, hη, ?_⟩⟩
      · rw [(hEqU p hp₀ N).2.1, (hEqU p hp₀ N).1]; exact hRadT p hp₀
      · intro v hv
        refine (hRawA a₁ b₁ v hv).congr ?_
        filter_upwards [(hU₀_open.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with w hw
        rw [(hEqU w.1 hw.1 N).2.1]
      · intro v hv
        refine (hDenA v hv).congr ?_
        filter_upwards [(hU₀_open.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with w hw
        rw [(hEqU w.1 hw.1 N).2.1]
    have hV3_fin : HasFamilyUniformSec5TranscriptV3 P a U₀ E_fin := by
      refine ⟨hU₀_open, hret_U₀, hclU₀_base, hclU₀_comp, hV2_fin, fun N => ?_⟩
      obtain ⟨rPt, rDir, δT, RT, η, hrPt, hrDir, hδT, hRT, hη, hRadT, hRawA, hDenA⟩ := hV3_U.2.2.2.2.2 N
      refine ⟨rPt, rDir, δT, RT, η, hrPt, hrDir, hδT, hRT, hη,
        fun p hp₀ => by rw [(hEqU p hp₀ N).2.1, (hEqU p hp₀ N).1]; exact hRadT p hp₀,
        fun a₁ b₁ v hv => (hRawA a₁ b₁ v hv).congr (by
          filter_upwards [(hU₀_open.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with w hw
          rw [(hEqU w.1 hw.1 N).2.1]),
        fun v hv => (hDenA v hv).congr (by
          filter_upwards [(hU₀_open.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with w hw
          rw [(hEqU w.1 hw.1 N).2.1])⟩
    have hFixed_fin : HasFixedRuleSec5Transcript P a E_fin := by
      refine ⟨hStrictV2_fin, hAn_fin, hMark_fin, hSupp_fin, fun p hp => ?_⟩
      by_cases hp₀ : p ∈ U₀
      · have h := hFix_U p hp₀
        refine ⟨fun i j hij z hz => by rw [(hEqU p hp₀ 1).1] at hz; rw [(hEqU p hp₀ 0).2.2.1]; exact h.1 i j hij z hz,
          fun N => ⟨?_, ?_, ?_, ?_⟩⟩
        · intro x hx; rw [(hEqU p hp₀ N).2.1] at hx; rw [(hEqU p hp₀ N).1, (hEqU p hp₀ N).2.1]; exact (h.2 N).1 x hx
        · intro x hx; rw [(hEqU p hp₀ N).2.2.2.2.1] at hx; rw [(hEqU p hp₀ N).2.2.2.1, (hEqU p hp₀ N).2.2.2.2.1]; exact (h.2 N).2.1 x hx
        · intro i j; rw [(hEqU p hp₀ N).2.2.1, (hEqU p hp₀ (N + 1)).1]; exact (h.2 N).2.2.1 i j
        · intro i z hz; rw [(hEqU p hp₀ N).1] at hz; rw [(hEqU p hp₀ N).2.1]; exact (h.2 N).2.2.2 i z hz
      · have h := (hE_pt p hp).2.2.2
        refine ⟨fun i j hij z hz => by rw [(hEqOut p hp hp₀ 1).1] at hz; rw [(hEqOut p hp hp₀ 0).2.2.1]; exact h.1 i j hij z hz,
          fun N => ⟨?_, ?_, ?_, ?_⟩⟩
        · intro x hx; rw [(hEqOut p hp hp₀ N).2.1] at hx; rw [(hEqOut p hp hp₀ N).1, (hEqOut p hp hp₀ N).2.1]; exact (h.2 N).1 x hx
        · intro x hx; rw [(hEqOut p hp hp₀ N).2.2.2.2.1] at hx; rw [(hEqOut p hp hp₀ N).2.2.2.1, (hEqOut p hp hp₀ N).2.2.2.2.1]; exact (h.2 N).2.1 x hx
        · intro i j; rw [(hEqOut p hp hp₀ N).2.2.1, (hEqOut p hp hp₀ (N + 1)).1]; exact (h.2 N).2.2.1 i j
        · intro i z hz; rw [(hEqOut p hp hp₀ N).1] at hz; rw [(hEqOut p hp hp₀ N).2.1]; exact (h.2 N).2.2.2 i z hz
    have hNC_fin : HasNonCircularSec5TrialStages P a E_fin := fun p hp N => by
      by_cases hp₀ : p ∈ U₀
      · unfold HasNonCircularSec5TrialStageAt
        rw [(hEqU p hp₀ N).2.2.2.1, (hEqU p hp₀ N).2.2.2.2.1, (hEqU p hp₀ (N + 1)).1]
        exact hNC_U p hp₀ N
      · unfold HasNonCircularSec5TrialStageAt
        rw [(hEqOut p hp hp₀ N).2.2.2.1, (hEqOut p hp hp₀ N).2.2.2.2.1, (hEqOut p hp hp₀ (N + 1)).1]
        exact (hE_pt p hp).2.2.1 N
    have hAdjacent_fin :
        (∀ p ∈ U₀, ∀ N : ℕ,
          (∀ x ∈ Metric.ball (0 : MPt) (E_fin.readout (N + 1) p).pointRadius, ∀ i : K5Chart,
            ∀ q ∈ Metric.ball (0 : K5Dir) (E_fin.readout (N + 1) p).directionRadius,
              restriction N ((E_fin.stage (N + 1) p).graph i x q) = (E_fin.stage N p).graph i x q) ∧
          ∀ x : MPt, restriction N ((E_fin.stage (N + 1) p).density x) = (E_fin.stage N p).density x) := by
      intro p hp₀ N
      rw [(hEqU p hp₀ (N + 1)).1, (hEqU p hp₀ (N + 1)).2.1, (hEqU p hp₀ N).1]
      exact hAdjacent_U p hp₀ N
    refine ⟨E_fin, U₀, hU₀_open, hret_U₀, hclU₀_base, hclU₀_comp, hV2_fin, hSupp_fin, hV3_fin, hFixed_fin, hNC_fin,
      hAdjacent_fin, fun N => ?_⟩
    obtain ⟨δ, R, rPt, rDir, η, ρ₀, hρ₀, hSD, hCanN⟩ := hCan_U N
    refine ⟨δ, R, rPt, rDir, η, ρ₀, hρ₀, ?_, fun p hp₀ => ?_⟩
    · rcases hSD with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
        fun p hp₀ => by dsimp only; rw [(hEqU p hp₀ N).1, (hEqU p hp₀ N).2.1]; exact h9 p hp₀,
        fun p hp₀ => by dsimp only; rw [(hEqU p hp₀ N).2.1]; exact h10 p hp₀,
        fun p hp₀ => by dsimp only; rw [(hEqU p hp₀ N).1]; exact h11 p hp₀,
        fun hN p hp₀ => by dsimp only; rw [(hEqU p hp₀ N).1]; exact h12 hN p hp₀,
        fun p hp₀ => by dsimp only; rw [(hEqU p hp₀ N).1, (hEqU p hp₀ N).2.1]; exact h13 p hp₀,
        fun p hp₀ => by dsimp only; rw [(hEqU p hp₀ N).1]; exact h14 p hp₀,
        fun p hp₀ => by dsimp only; rw [(hEqU p hp₀ N).1]; exact h15 p hp₀,
        fun i j m hm => (h16 i j m hm).congr fun v hv => by dsimp only; rw [(hEqU v.1 hv.1 N).1],
        fun i j q l hl => (h17 i j q l hl).congr fun v hv => by dsimp only; rw [(hEqU v.1 hv.1 N).1],
        fun i l hl => (h18 i l hl).congr fun v hv => by dsimp only; rw [(hEqU v.1 hv.1 N).1],
        fun l hl => (h19 l hl).congr fun v hv => by dsimp only; rw [(hEqU v.1 hv.1 N).1],
        fun a₁ b₁ v hv => (h20 a₁ b₁ v hv).congr (by
          filter_upwards [(hU₀_open.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with w hw
          rw [(hEqU w.1 hw.1 N).2.1]),
        fun v hv => (h21 v hv).congr (by
          filter_upwards [(hU₀_open.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with w hw
          rw [(hEqU w.1 hw.1 N).2.1])⟩
    · rw [(hEqU p hp₀ N).1, (hEqU p hp₀ N).2.1]
      exact hCanN p hp₀
  · -- Clause (2): Monotone stage tube shrinking preserves V3, HasFixedRuleSec5Transcript, and HasNonCircularSec5TrialStages
    intro k P a U E δ R hV3 hFR hNC hMono
    dsimp only
    obtain ⟨hV2', hSupp', hRd, hChSub, hOvSub⟩ := hTube P a E δ R hV3.2.2.2.2.1 hFR.2.2.2.1 hMono
    have hNC' : HasNonCircularSec5TrialStages P a (p59ShrinkTranscriptTubes E δ R) := fun p hp N =>
      c1b_nonCircular_transfer (hNC p hp N) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun i j => Set.inter_subset_left)
    refine ⟨?_, ?_, hNC', hRd, hChSub, hOvSub⟩
    · refine ⟨hV3.1, hV3.2.1, hV3.2.2.1, hV3.2.2.2.1, hV2', fun N => ?_⟩
      obtain ⟨rPt, rDir, δT, RT, η, hrPt, hrDir, hδT, hRT, hη, hRadT, hRawA, hDenA⟩ := hV3.2.2.2.2.2 N
      refine ⟨rPt, rDir, min δT (δ N), min RT (R N), η,
        hrPt, hrDir, lt_min hδT (hMono N).1, lt_min hRT (hMono N).2.1, hη, fun p hp => ?_, hRawA, hDenA⟩
      exact ⟨(hRadT p hp).1, (hRadT p hp).2.1, fun i z hz =>
        ⟨(hRadT p hp).2.2 i (c1b_tube_mono (min_le_left _ _) (min_le_left _ _) hz),
         c1b_tube_mono (min_le_right _ _) (min_le_right _ _) hz⟩⟩
    · refine ⟨hV2'.1, hV2'.2.1, hV2'.2.2.1, hSupp', fun p hp => ?_⟩
      have hfp := hFR.2.2.2.2 p hp
      refine ⟨fun i j hij z hz => hfp.1 i j hij z hz.1, fun N => ?_⟩
      have hfN := hfp.2 N
      exact ⟨hfN.1, hfN.2.1,
        fun i j => ⟨fun q l => ((hfN.2.2.1 i j).1 q l).mono Set.inter_subset_left,
          fun z hz => (hfN.2.2.1 i j).2 z hz.1⟩,
        fun i z hz => hfN.2.2.2 i z hz.1⟩


theorem S_5_9_fixed_rule_canonical_transcript_adjacent_v1_v1
    (h_famTr : T_5_9_fixed_rule_uniform_transcript_adjacent_v1)
    (h_trConst : T_4_2_tractor_const_data)
    (h_trLin : T_4_2_tractor_linear)
    (h_flatAn : T_5_1_flat_transition_analytic_at)
    (h_nineUniq : T_5_2_finite_nine_graph_readout)
    (h_trAffV2 : T_5_4_strict_step_tractor_affine_v2)
    (h_sMult : T_5_7_strict_contact_multiplier_v1)
    (h_holo : T_5_9_family_holo_tools_v1)
    (h_tubeShrink : T_5_9_stage_tube_shrink_v1)
    (h_coc : T_5_flat_charts_cocycle)
    (h_ct : T_5_flat_charts_contact)
    (h_linCurv : T_5_ft13_linearized_curvature_v1)
    (h_base : T_5_ft14_base_stage_v1)
    (h_hit : T_5_ft14_hit_landing_v1)
    (h_core : T_5_ft14_ray_core_v1)
    (h_jetCalc : T_5_ft14_step_jet_calculus_v1)
    (h_optOde : T_5_ft14_step_optical_ode_v1)
    (h_tz : T_5_ft14_time_zero_incidence_v1)
    (h_jcb : T_5_jet_coeff_basic)
    (h_nullSky : T_5_moser_generated_stage_null_sky_v1)
    (h_ampD : T_6_amp_coeff_spatial_deriv)
    (h_jct : T_6_jet_coeff_trunc_formula)
    (h_compCong : T_6_jet_multivariate_comp_congruent)
    (h_jtl : T_6_jet_trunc_lift)
    (h_hom : T_6_jet_trunc_ring_hom)
    (h_radEv : T_c_1_spatial_radial_eval)
    (h_osg : T_holo_osgood) :
    T_5_9_fixed_rule_canonical_transcript_adjacent_v1 := by
  let : C1bCtx :=
    ⟨h_tubeShrink, h_trConst, h_trLin, h_flatAn, h_nineUniq, h_trAffV2, h_sMult,
     h_holo, h_famTr, h_coc, h_ct, h_linCurv, h_base, h_hit, h_core, h_jetCalc,
     h_optOde, h_tz, h_jcb, h_nullSky, h_ampD, h_jct, h_compCong, h_jtl, h_hom,
     h_radEv, h_osg⟩
  exact c1b_fixedRule_canonical_impl

end ProjectiveTwistorEinsteinGerms.Cards

end
