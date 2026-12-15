module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_paired_aff_central_b2_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_aff_dir_builder_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_hit_flow_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

/-!
# Proof of S3.1b2b1b: Local Paired Holomorphic Calibrated-Affine Comparison Family
(`S_h_4c2d_lorentz_paired_aff_central_b2_v1_v1`)

Assembles `T_h_4c2d_lorentz_paired_aff_central_b2_v1` around every `p₀ ∈ Ω_cov` from:
- `T_4_2_family_hit_flow_data` (joint hit flow `(F_N, γ_N)` on `gN`),
- `T_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1` (`s3-1b2a`, hit-chart embeddings at `p₀` and `p₀bar`),
- `T_h_4c2d_lorentz_aff_dir_builder_v1` (`s3-1b2b1a`, one-direction builder for `J_aff_orig` and `J_aff_orig_bar`),
- `T_5_7_affine_recognition_v1` + `T_5_7_calibrated_affine_equivalence_v1` (`h4CompAffHom ~ id`, conjugation),
- `T_holo_osgood` (Schwarz reflection analyticity of the paired base map).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Conjugation, Atlas, and Schwarz-Reflection Micro-Helpers -/

private lemma s31b2b1b_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p := by
  ext i <;> simp [h4ConjParamV1, conjVec]

private lemma s31b2b1b_conjParam_add {k : ℕ} (p q : H1PassiveParameterV1 k) :
    h4ConjParamV1 (p + q) = h4ConjParamV1 p + h4ConjParamV1 q := by
  ext i <;> simp [h4ConjParamV1, conjVec]

private lemma s31b2b1b_conjParam_smul {k : ℕ} (a : ℂ) (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (a • p) = star a • h4ConjParamV1 p := by
  ext i <;> simp [h4ConjParamV1, conjVec]

private lemma s31b2b1b_conjParam_norm {k : ℕ} (p : H1PassiveParameterV1 k) :
    ‖h4ConjParamV1 p‖ = ‖p‖ := by
  simp only [Prod.norm_def, h4ConjParamV1, norm_star]
  congr 1; simp only [Pi.norm_def, conjVec, nnnorm_star]

private lemma s31b2b1b_conjParam_dist {k : ℕ} (p q : H1PassiveParameterV1 k) :
    dist (h4ConjParamV1 p) (h4ConjParamV1 q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : h4ConjParamV1 p - h4ConjParamV1 q = h4ConjParamV1 (p - q) := by
    ext i <;> simp [h4ConjParamV1, conjVec]
  rw [hsub, s31b2b1b_conjParam_norm]

private lemma s31b2b1b_sigma_invol (x : Point) :
    LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
  funext ⟨a, b⟩; simp [LorentzWavePair.sigma]

private lemma s31b2b1b_sigma_add (x y : Point) :
    LorentzWavePair.sigma (x + y) = LorentzWavePair.sigma x + LorentzWavePair.sigma y := by
  funext a; simp [LorentzWavePair.sigma]

private lemma s31b2b1b_sigma_smul (c : ℂ) (x : Point) :
    LorentzWavePair.sigma (c • x) = star c • LorentzWavePair.sigma x := by
  funext a; simp [LorentzWavePair.sigma]

private lemma s31b2b1b_sigma_norm (x : Point) : ‖LorentzWavePair.sigma x‖ = ‖x‖ := by
  simp only [Pi.norm_def]; congr 1
  refine le_antisymm (Finset.sup_le fun a _ => ?_) (Finset.sup_le fun a _ => ?_)
  · simpa [LorentzWavePair.sigma, nnnorm_star] using
      Finset.le_sup (f := fun b : Index => ‖x b‖₊) (Finset.mem_univ a.swap)
  · simpa [LorentzWavePair.sigma, nnnorm_star] using
      Finset.le_sup (f := fun b : Index => ‖LorentzWavePair.sigma x b‖₊) (Finset.mem_univ a.swap)

private lemma s31b2b1b_sigma_cont : Continuous LorentzWavePair.sigma :=
  continuous_pi fun a => continuous_star.comp (continuous_apply a.swap)

private lemma s31b2b1b_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_star.comp continuous_snd)

private lemma s31b2b1b_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s31b2b1b_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm, hc⟩ := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨hm, hc.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s31b2b1b_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma s31b2b1b_atlasSame_inChart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) (j : ι) :
    (AtlasInChart O p j ↔ AtlasInChart O q j) ∧
      (AtlasInChart O p j → atlasCoord φ p j = atlasCoord φ q j) := by
  constructor
  · exact ⟨fun hp => (hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 (s31b2b1b_atlasSame_symm hA h).1
        ((s31b2b1b_atlasSame_symm hA h).2.symm ▸ hp)).1,
      fun hq => (hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 h.1 (h.2.symm ▸ hq)).1⟩
  · intro hp
    have hq := (hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 (s31b2b1b_atlasSame_symm hA h).1
      ((s31b2b1b_atlasSame_symm hA h).2.symm ▸ hp)).1
    have h3 := hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 h.1 (h.2.symm ▸ hq)
    unfold atlasCoord; rw [← h3.2, h.2]

private lemma s31b2b1b_schwarz_analyticOnNhd
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hOsg : T_holo_osgood)
    (c : E → E) (hc_add : ∀ x y, c (x + y) = c x + c y)
    (hc_smul : ∀ (a : ℂ) (x : E), c (a • x) = star a • c x)
    (hc_norm : ∀ x, ‖c x‖ = ‖x‖)
    {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f (c '' U)) :
    AnalyticOnNhd ℂ (fun x => star (f (c x))) U := by
  have hc_sub : ∀ x y, c (x - y) = c x - c y := fun x y => by
    have h := hc_add (x - y) y; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
  have hc_cont : Continuous c := continuous_iff_continuousAt.mpr fun x =>
    Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε, hε, fun y hy => by simpa only [dist_eq_norm, ← hc_sub, hc_norm] using hy⟩
  refine hOsg E U (fun x => star (f (c x))) hU fun x hx => ?_
  have hfx : DifferentiableAt ℂ f (c x) := (hf (c x) ⟨x, hx, rfl⟩).differentiableAt
  let L : E →L[ℂ] ℂ := fderiv ℂ f (c x)
  let Lbar : E →L[ℂ] ℂ :=
    { toFun := fun v => star (L (c v))
      map_add' := fun u v => by simp [hc_add, map_add]
      map_smul' := fun a v => by simp [hc_smul, map_smul]
      cont := continuous_star.comp (L.continuous.comp hc_cont) }
  have hDiff : HasFDerivAt (fun y => star (f (c y))) Lbar x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hL := hasFDerivAt_iff_isLittleO_nhds_zero.mp hfx.hasFDerivAt
    have hc0 : c 0 = 0 := by simpa using hc_smul 0 0
    have hComp := hL.comp_tendsto (by simpa only [hc0] using hc_cont.continuousAt (x := (0 : E)).tendsto)
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [Asymptotics.isLittleO_iff.mp hComp hε] with h hh
    have hnormL : ‖star (f (c (x + h))) - star (f (c x)) - Lbar h‖ =
        ‖f (c x + c h) - f (c x) - L (c h)‖ := by
      change ‖star (f (c (x + h))) - star (f (c x)) - star (L (c h))‖ = _
      rw [hc_add, ← star_sub, ← star_sub, norm_star]
    rw [hnormL, ← hc_norm h]; exact hh
  exact hDiff.differentiableAt.differentiableWithinAt

/-! ### 2. Paired Base Map Analyticity & Mutual Inverse Germs -/

private lemma s31b2b1b_base_analytic_and_inv
    (hOsg : T_holo_osgood) {k : ℕ} {Ω_cov : Set (H1PassiveParameterV1 k)} {ρ_N : ℝ}
    {φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point}
    (hΩ_open : IsOpen Ω_cov) (hΩ_sym : ∀ p ∈ Ω_cov, h4ConjParamV1 p ∈ Ω_cov) (hρN_pos : 0 < ρ_N)
    (hφ_an : AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N))
    (hψ_an : AnalyticOnNhd ℂ ψ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N))
    (hPt_base : ∀ p ∈ Ω_cov,
      φ_exp (p, 0) = 0 ∧ ψ_exp (p, 0) = 0 ∧
      (fun x => ψ_exp (p, φ_exp (p, x))) =ᶠ[𝓝 (0 : Point)] id ∧
      (fun y => φ_exp (p, ψ_exp (p, y))) =ᶠ[𝓝 (0 : Point)] id) :
    (∀ p₀ ∈ Ω_cov, ∃ δ_b ρ_b : ℝ, 0 < δ_b ∧ 0 < ρ_b ∧ ρ_b ≤ ρ_N ∧
      Metric.ball p₀ δ_b ⊆ Ω_cov ∧
      AnalyticOnNhd ℂ
        (fun z : H1PassiveParameterV1 k × MPt =>
          conjBaseMap (fun y => φ_exp (h4ConjParamV1 z.1, y)) (ψ_exp (z.1, z.2)))
        (Metric.ball p₀ δ_b ×ˢ Metric.ball (0 : MPt) ρ_b)) ∧
    (∀ p ∈ Ω_cov,
      let F := fun x : MPt => conjBaseMap (fun y => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x))
      let Frev := conjBaseMap (fun x : MPt =>
        conjBaseMap (fun y => φ_exp (p, y)) (ψ_exp (h4ConjParamV1 p, x)))
      (fun x => Frev (F x)) =ᶠ[𝓝 (0 : MPt)] id ∧
      (fun y => F (Frev y)) =ᶠ[𝓝 (0 : MPt)] id) := by
  have hconjφ_an : AnalyticOnNhd ℂ
      (fun q : H1PassiveParameterV1 k × Point =>
        conjBaseMap (fun y => φ_exp (h4ConjParamV1 q.1, y)) q.2)
      (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) := by
    let c : H1PassiveParameterV1 k × Point → H1PassiveParameterV1 k × Point :=
      fun q => (h4ConjParamV1 q.1, LorentzWavePair.sigma q.2)
    have hc_img : c '' (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) ⊆ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N := by
      rintro _ ⟨⟨p, x⟩, ⟨hp, hx⟩, rfl⟩
      exact ⟨hΩ_sym p hp, by simpa [c, Metric.mem_ball, dist_zero_right, s31b2b1b_sigma_norm] using hx⟩
    have hcoord : ∀ a : Index, AnalyticOnNhd ℂ
        (fun q : H1PassiveParameterV1 k × Point =>
          star (φ_exp (c q) a.swap)) (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) := fun a =>
      s31b2b1b_schwarz_analyticOnNhd hOsg c
        (fun x y => Prod.ext (s31b2b1b_conjParam_add x.1 y.1) (s31b2b1b_sigma_add x.2 y.2))
        (fun t x => Prod.ext (s31b2b1b_conjParam_smul t x.1) (s31b2b1b_sigma_smul t x.2))
        (fun x => by
          have h1 : ‖c x‖ = max ‖h4ConjParamV1 x.1‖ ‖LorentzWavePair.sigma x.2‖ := Prod.norm_def _
          have h2 : ‖x‖ = max ‖x.1‖ ‖x.2‖ := Prod.norm_def x
          rw [h1, h2, s31b2b1b_conjParam_norm, s31b2b1b_sigma_norm])
        (hΩ_open.prod Metric.isOpen_ball)
        (fun q hq =>
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a.swap).analyticAt _).comp_of_eq
            (hφ_an q (hc_img hq)) rfl))
    intro q hq
    exact AnalyticAt.pi fun a => hcoord a q hq
  refine ⟨fun p₀ hp₀ => ?_, fun p hp => ?_⟩
  · have hmem : (p₀, (0 : Point)) ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N :=
      ⟨hp₀, Metric.mem_ball_self hρN_pos⟩
    have hev : ∀ᶠ q : H1PassiveParameterV1 k × Point in 𝓝 (p₀, (0 : Point)),
        q.1 ∈ Ω_cov ∧ q.2 ∈ Metric.ball (0 : Point) ρ_N ∧ ψ_exp q ∈ Metric.ball (0 : Point) ρ_N := by
      filter_upwards [(continuous_fst.continuousAt (x := (p₀, (0 : Point)))).preimage_mem_nhds (hΩ_open.mem_nhds hp₀),
        (continuous_snd.continuousAt (x := (p₀, (0 : Point)))).preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρN_pos)),
        (hψ_an _ hmem).continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (by rw [(hPt_base p₀ hp₀).2.1]; exact Metric.mem_ball_self hρN_pos))]
        with q h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨ε, min ε ρ_N, hε_pos, lt_min hε_pos hρN_pos, min_le_right _ _,
      fun p hp => (hε (y := (p, 0)) (by
        rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hp, by simpa using hε_pos⟩)).1,
      fun q hq => ?_⟩
    have hq_dist : dist q (p₀, (0 : Point)) < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hq.1, lt_of_lt_of_le (Metric.mem_ball.mp hq.2) (min_le_left _ _)⟩
    have hq_ok := hε hq_dist
    have hψ_q := hψ_an q ⟨hq_ok.1, hq_ok.2.1⟩
    exact (hconjφ_an (q.1, ψ_exp q) ⟨hq_ok.1, hq_ok.2.2⟩).comp_of_eq (analyticAt_fst.prod hψ_q) rfl
  · have hpbar : h4ConjParamV1 p ∈ Ω_cov := hΩ_sym p hp
    have hφ_c : ContinuousAt (fun x => φ_exp (p, x)) 0 :=
      (hφ_an (p, 0) ⟨hp, Metric.mem_ball_self hρN_pos⟩).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hψ_c : ContinuousAt (fun x => ψ_exp (p, x)) 0 :=
      (hψ_an (p, 0) ⟨hp, Metric.mem_ball_self hρN_pos⟩).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hφb_c : ContinuousAt (fun x => φ_exp (h4ConjParamV1 p, x)) 0 :=
      (hφ_an (h4ConjParamV1 p, 0) ⟨hpbar, Metric.mem_ball_self hρN_pos⟩).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    have hψb_c : ContinuousAt (fun x => ψ_exp (h4ConjParamV1 p, x)) 0 :=
      (hψ_an (h4ConjParamV1 p, 0) ⟨hpbar, Metric.mem_ball_self hρN_pos⟩).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    have hσ0 : LorentzWavePair.sigma (0 : Point) = 0 := by funext a; simp [LorentzWavePair.sigma]
    have h1_t : Tendsto (fun x => LorentzWavePair.sigma (ψ_exp (p, x))) (𝓝 0) (𝓝 0) := by
      have := s31b2b1b_sigma_cont.continuousAt.tendsto.comp hψ_c.tendsto
      simpa [Function.comp_def, (hPt_base p hp).2.1, hσ0] using this
    have h2_t : Tendsto (fun y => LorentzWavePair.sigma (ψ_exp (h4ConjParamV1 p, LorentzWavePair.sigma y)))
        (𝓝 0) (𝓝 0) := by
      have := (s31b2b1b_sigma_cont.continuousAt.tendsto.comp
        (hψb_c.tendsto.comp (by simpa [hσ0] using s31b2b1b_sigma_cont.continuousAt (x := (0 : Point)).tendsto)))
      simpa [Function.comp_def, (hPt_base _ hpbar).2.1, hσ0] using this
    have h3_t : Tendsto (fun y => LorentzWavePair.sigma y) (𝓝 0) (𝓝 0) := by
      simpa [hσ0] using s31b2b1b_sigma_cont.continuousAt (x := (0 : Point)).tendsto
    constructor
    · filter_upwards [h1_t.eventually (hPt_base _ hpbar).2.2.1, (hPt_base p hp).2.2.2] with x hx1 hx2
      change LorentzWavePair.sigma (LorentzWavePair.sigma
        (φ_exp (p, LorentzWavePair.sigma (ψ_exp (h4ConjParamV1 p,
          LorentzWavePair.sigma (LorentzWavePair.sigma (φ_exp (h4ConjParamV1 p, LorentzWavePair.sigma (ψ_exp (p, x)))))))))) = x
      rw [s31b2b1b_sigma_invol, s31b2b1b_sigma_invol]
      rw [show ψ_exp (h4ConjParamV1 p, φ_exp (h4ConjParamV1 p, LorentzWavePair.sigma (ψ_exp (p, x)))) =
          LorentzWavePair.sigma (ψ_exp (p, x)) from hx1, s31b2b1b_sigma_invol]
      exact hx2
    · filter_upwards [h2_t.eventually (hPt_base p hp).2.2.1, h3_t.eventually (hPt_base _ hpbar).2.2.2] with y hy1 hy2
      change LorentzWavePair.sigma (φ_exp (h4ConjParamV1 p, LorentzWavePair.sigma
        (ψ_exp (p, LorentzWavePair.sigma (LorentzWavePair.sigma
          (φ_exp (p, LorentzWavePair.sigma (ψ_exp (h4ConjParamV1 p, LorentzWavePair.sigma y))))))))) = y
      rw [s31b2b1b_sigma_invol]
      rw [show ψ_exp (p, φ_exp (p, LorentzWavePair.sigma (ψ_exp (h4ConjParamV1 p, LorentzWavePair.sigma y)))) =
          LorentzWavePair.sigma (ψ_exp (h4ConjParamV1 p, LorentzWavePair.sigma y)) from hy1, s31b2b1b_sigma_invol]
      rw [show φ_exp (h4ConjParamV1 p, ψ_exp (h4ConjParamV1 p, LorentzWavePair.sigma y)) =
          LorentzWavePair.sigma y from hy2, s31b2b1b_sigma_invol]

/-! ### 3. Universal `h4CompAffHom` Inverse Germ Identity -/

private lemma s31b2b1b_comp_inv_germEq
    (h57rec : T_5_7_affine_recognition_v1)
    {Λ : ℂ} {ι : Type} (C₁ C₂ : CalibratedAffineTuple ι) (g₁ g₂ : MetricField)
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂)
    (hRec₁ : CalibratedAffineRecovers C₁ g₁) (hRec₂ : CalibratedAffineRecovers C₂ g₂)
    (h₁ h₂ : CalibratedAffineHom ι ι)
    (hComp₁ : IsCalibratedAffineComparison C₁ C₂ h₁)
    (hComp₂ : IsCalibratedAffineComparison C₂ C₁ h₂)
    (hBaseInv : (fun x => h₂.base (h₁.base x)) =ᶠ[𝓝 (0 : MPt)] id) :
    CalibratedAffineComparisonGermEq C₁ C₁ (h4CompAffHom C₂ h₁ h₂) (idCalibratedAffineHom C₁) := by
  have hA₁ : IsHoloAtlas 5 C₁.U C₁.O C₁.phi := hObj₁.1.1
  have hA₂ : IsHoloAtlas 5 C₂.U C₂.O C₂.phi := hObj₂.1.1
  have hCon₁ := hObj₁.1.2.1; have hCon₂ := hObj₂.1.2.1
  have hTor₁ := hObj₁.2.2.2.1; have hTor₂ := hObj₂.2.2.2.1
  obtain ⟨h21, hh21_comp, hh21_l, hh21_r, _, hh21_Vsrc, _, hh21_f, _, hh21_inv⟩ :=
    h57rec.2.1.2.2 Λ ι ι C₁ C₂ hObj₁ hObj₂ h₁ hComp₁
  have hbase_eq : h₂.base =ᶠ[𝓝 (0 : MPt)] h21.base := by
    have ht : Tendsto h21.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
      simpa [hh21_comp.2.1] using hh21_comp.1.continuousAt.tendsto
    filter_upwards [ht.eventually hBaseInv, hh21_r] with y hy1 hy2
    simpa [hy2] using hy1
  obtain ⟨_, W₂, hW₂_nbhd, hW₂_sub, hW₂_maps, hW₂_us⟩ :=
    (h57rec.2.2.1 Λ ι ι C₂ C₁ hObj₂ hObj₁ g₂ g₁ hRec₂ hRec₁).2.2 h₂ h21 hComp₂ hh21_comp hbase_eq
  let hC := h4CompAffHom C₂ h₁ h₂
  let W₁ : ι → Set P9Pt := fun i =>
    {y ∈ h₁.Vsrc i | ∃ j : ι, AtlasInChart C₂.O (h₁.f (i, y)) j ∧
      atlasCoord C₂.phi (h₁.f (i, y)) j ∈ W₂ j}
  have hW₁_open : ∀ i, IsOpen (W₁ i) := fun i => by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyV, j, hj, hjW⟩
    obtain ⟨k0, hk0⟩ := hComp₁.2.2.2.2.2.1.2 (i, y) hyV
    have hsym1 := hA₂.2.2.2.2.1 _ k0 hk0.1.self_of_nhds
    have hsym2 := hA₂.2.2.2.2.2.1 _ k0 _ hk0.1.self_of_nhds
    have hk0j : atlasCoord C₂.phi (h₁.f (i, y)) k0 ∈ C₂.O k0 j :=
      (hA₂.2.2.2.2.2.2.1 k0 _ j _ hsym1 (by rwa [hsym2])).1
    have hφ_c : ContinuousAt (fun y' => C₂.phi k0 j (atlasCoord C₂.phi (h₁.f (i, y')) k0)) y :=
      ContinuousAt.comp (g := C₂.phi k0 j)
        ((hA₂.2.2.2.1 k0 j).differentiableAt ((hA₂.2.1 k0 j).1.mem_nhds hk0j)).continuousAt hk0.2.continuousAt
    have hφ_val : C₂.phi k0 j (atlasCoord C₂.phi (h₁.f (i, y)) k0) = atlasCoord C₂.phi (h₁.f (i, y)) j :=
      (hA₂.2.2.2.2.2.2.1 _ k0 j _ hk0.1.self_of_nhds hk0j).2
    filter_upwards [(hComp₁.2.2.2.1.1 i).1.mem_nhds hyV, hk0.1,
      hk0.2.continuousAt.preimage_mem_nhds ((hA₂.2.1 k0 j).1.mem_nhds hk0j),
      hφ_c.preimage_mem_nhds ((hW₂_nbhd.1 j).1.mem_nhds (by rw [hφ_val]; exact hjW))] with y' h1 h2 h3 h4
    have htr := hA₂.2.2.2.2.2.2.1 _ k0 j _ h2 h3
    exact ⟨h1, j, htr.1, by rw [show atlasCoord C₂.phi (h₁.f (i, y')) j =
        C₂.phi k0 j (atlasCoord C₂.phi (h₁.f (i, y')) k0) from htr.2.symm]; exact h4⟩
  have hW₁_nbhd : IsAtlasNbhd C₁.U C₁.O C₁.phi W₁ {p | ∃ ab1 ab2 z, p = C₁.Q 0 ab1 ab2 z} := by
    refine ⟨fun i => ⟨hW₁_open i, fun y hy => (hComp₁.2.2.2.1.1 i).2 hy.1⟩, ?_⟩
    rintro p ⟨ab1, ab2, z, rfl⟩
    obtain ⟨r1, r2, hr⟩ := hComp₁.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
    obtain ⟨p1, hp1_same, hp1_V, hp1_f⟩ := (hr ab1 ab2 z).1
    obtain ⟨q1, hq1_same, hq1_W⟩ := hW₂_nbhd.2 (C₂.Q 0 (r1 ab1 z.1).1 (r2 ab2 z.2).1
      ((r1 ab1 z.1).2, (r2 ab2 z.2).2)) ⟨_, _, _, rfl⟩
    rw [hComp₁.2.1] at hp1_f
    have hsame_q := s31b2b1b_atlasSame_trans hA₂ hp1_f hq1_same
    exact ⟨p1, hp1_same, hp1_V, q1.1, hsame_q.1, by change C₂.phi (h₁.f p1).1 q1.1 (h₁.f p1).2 ∈ W₂ q1.1; rw [hsame_q.2]; exact hq1_W⟩
  have hW₁_in_Vsrc : ∀ p, AtlasIn C₁.O C₁.phi W₁ p → AtlasIn C₁.O C₁.phi hC.Vsrc p := by
    intro p ⟨p1, hp1_same, hp1_V, j, hj, hjW⟩
    have hj_V2 : AtlasIn C₂.O C₂.phi h₂.Vsrc (j, atlasCoord C₂.phi (h₁.f p1) j) :=
      (hW₂_sub _ ⟨(j, atlasCoord C₂.phi (h₁.f p1) j),
        s31b2b1b_atlasSame_refl hA₂ ((hW₂_nbhd.1 j).2 hjW), hjW⟩).1
    obtain ⟨q2, hq2_same, hq2_V2⟩ := hj_V2
    have hfq2 := s31b2b1b_atlasSame_trans hA₂ (⟨hj, rfl⟩ : AtlasSame C₂.O C₂.phi (h₁.f p1) (j, atlasCoord C₂.phi (h₁.f p1) j)) hq2_same
    exact ⟨p1, hp1_same, hp1_V, q2.1, hfq2.1, by change C₂.phi (h₁.f p1).1 q2.1 (h₁.f p1).2 ∈ h₂.Vsrc q2.1; rw [hfq2.2]; exact hq2_V2⟩
  have hC_f_same : ∀ (i : ι) (y : P9Pt), y ∈ hC.Vsrc i → AtlasIn C₁.O C₁.phi W₁ (i, y) →
      AtlasSame C₁.O C₁.phi (hC.f (i, y)) (i, y) := by
    intro i y hyC ⟨p1, hp1_same, hp1_V, j₁, hj₁, hj₁W⟩
    have hex : ∃ j : ι, AtlasInChart C₂.O (h₁.f (i, y)) j ∧ atlasCoord C₂.phi (h₁.f (i, y)) j ∈ h₂.Vsrc j := hyC.2
    let j₀ := hex.choose
    have hj₀ := hex.choose_spec
    have hCf_eq : hC.f (i, y) = h₂.f (j₀, atlasCoord C₂.phi (h₁.f (i, y)) j₀) := by
      dsimp only [hC, h4CompAffHom]; simp only [hex, ↓reduceDIte]; rfl
    rw [hCf_eq]
    have hsame_f1 : AtlasSame C₂.O C₂.phi (h₁.f (i, y)) (h₁.f p1) :=
      hComp₁.2.2.2.2.2.1.1 (i, y) p1 hyC.1 hp1_V hp1_same
    have hsame_q : AtlasSame C₂.O C₂.phi (j₀, atlasCoord C₂.phi (h₁.f (i, y)) j₀)
        (j₁, atlasCoord C₂.phi (h₁.f p1) j₁) :=
      s31b2b1b_atlasSame_trans hA₂ (s31b2b1b_atlasSame_symm hA₂ (⟨hj₀.1, rfl⟩ : AtlasSame C₂.O C₂.phi (h₁.f (i, y)) (j₀, atlasCoord C₂.phi (h₁.f (i, y)) j₀)))
        (s31b2b1b_atlasSame_trans hA₂ hsame_f1 (⟨hj₁, rfl⟩ : AtlasSame C₂.O C₂.phi (h₁.f p1) (j₁, atlasCoord C₂.phi (h₁.f p1) j₁)))
    have hq1_W : AtlasIn C₂.O C₂.phi W₂ (j₁, atlasCoord C₂.phi (h₁.f p1) j₁) :=
      ⟨_, s31b2b1b_atlasSame_refl hA₂ ((hW₂_nbhd.1 j₁).2 hj₁W), hj₁W⟩
    have hq1_V21 : AtlasIn C₂.O C₂.phi h21.Vsrc (j₁, atlasCoord C₂.phi (h₁.f p1) j₁) :=
      (hW₂_sub _ hq1_W).2
    obtain ⟨q2, hq2_same, hq2_V21⟩ := hq1_V21
    have hq2_in_W : AtlasIn C₂.O C₂.phi W₂ q2 :=
      ⟨_, s31b2b1b_atlasSame_trans hA₂ (s31b2b1b_atlasSame_symm hA₂ hq2_same)
        (s31b2b1b_atlasSame_refl hA₂ ((hW₂_nbhd.1 j₁).2 hj₁W)), hj₁W⟩
    have hmaps21 : AtlasMapsTo C₂.O C₂.phi C₁.O C₁.phi h21.Vsrc h21.f q2 (h21.f q2) :=
      ⟨q2, s31b2b1b_atlasSame_refl hA₂ ((hh21_comp.2.2.2.1.1 q2.1).2 hq2_V21), hq2_V21,
        s31b2b1b_atlasSame_refl hA₁ (by
          obtain ⟨k0, hk0⟩ := hh21_comp.2.2.2.2.2.1.2 q2 hq2_V21
          exact (hA₁.2.1 _ k0).2 hk0.1.self_of_nhds)⟩
    obtain ⟨q3, hq3_same, hq3_V2, hq3_f2⟩ := (hW₂_maps q2 (h21.f q2) hq2_in_W).2 hmaps21
    have hsame_03 := s31b2b1b_atlasSame_trans hA₂ hsame_q (s31b2b1b_atlasSame_trans hA₂ hq2_same hq3_same)
    have hf2_eq := s31b2b1b_atlasSame_trans hA₁
      (hComp₂.2.2.2.2.2.1.1 _ q3 hj₀.2 hq3_V2 hsame_03) hq3_f2
    have hfq2_p1 := s31b2b1b_atlasSame_trans hA₂ hsame_f1 (s31b2b1b_atlasSame_trans hA₂ (⟨hj₁, rfl⟩ : AtlasSame C₂.O C₂.phi (h₁.f p1) (j₁, atlasCoord C₂.phi (h₁.f p1) j₁)) hq2_same)
    have hinv_q2 := (hh21_inv i q2.1 y hyC.1 hfq2_p1.1 (by
      rw [show atlasCoord C₂.phi (h₁.f (i, y)) q2.1 = q2.2 from hfq2_p1.2, ← hh21_Vsrc]; exact hq2_V21)).1
    rw [show atlasCoord C₂.phi (h₁.f (i, y)) q2.1 = q2.2 from hfq2_p1.2] at hinv_q2
    exact s31b2b1b_atlasSame_trans hA₁ hf2_eq hinv_q2
  refine ⟨hBaseInv, W₁, hW₁_nbhd, fun p hp => ⟨hW₁_in_Vsrc p hp, ?_⟩, fun p q hp => ?_, ?_⟩
  · obtain ⟨p1, hp1_same, hp1_W⟩ := hp
    exact ⟨p1, hp1_same, (hW₁_nbhd.1 p1.1).2 hp1_W⟩
  · constructor
    · rintro ⟨p1, hp1_same, hp1_V, hp1_f⟩
      have hp1_W : AtlasIn C₁.O C₁.phi W₁ p1 :=
        let ⟨p2, hp2_same, hp2_W⟩ := hp
        ⟨p2, s31b2b1b_atlasSame_trans hA₁ (s31b2b1b_atlasSame_symm hA₁ hp1_same) hp2_same, hp2_W⟩
      exact ⟨p1, hp1_same, (hComp₁.2.2.2.1.1 p1.1).2 hp1_V.1,
        s31b2b1b_atlasSame_trans hA₁ (s31b2b1b_atlasSame_symm hA₁ (hC_f_same p1.1 p1.2 hp1_V hp1_W)) hp1_f⟩
    · rintro ⟨p1, hp1_same, _, hp1_q⟩
      obtain ⟨p2, hp2_same, hp2_V⟩ := hW₁_in_Vsrc p hp
      have hp2_W : AtlasIn C₁.O C₁.phi W₁ p2 :=
        let ⟨p3, hp3_same, hp3_W⟩ := hp
        ⟨p3, s31b2b1b_atlasSame_trans hA₁ (s31b2b1b_atlasSame_symm hA₁ hp2_same) hp3_same, hp3_W⟩
      exact ⟨p2, hp2_same, hp2_V,
        s31b2b1b_atlasSame_trans hA₁ (hC_f_same p2.1 p2.2 hp2_V hp2_W)
          (s31b2b1b_atlasSame_trans hA₁ (s31b2b1b_atlasSame_symm hA₁ hp2_same)
            (s31b2b1b_atlasSame_trans hA₁ hp1_same hp1_q))⟩
  · intro i i₂ k y y₂ hyC hy₂U hW_iy hsame_12 hfk_1 hfk_2
    have hex : ∃ j : ι, AtlasInChart C₂.O (h₁.f (i, y)) j ∧ atlasCoord C₂.phi (h₁.f (i, y)) j ∈ h₂.Vsrc j := hyC.2
    let j₀ := hex.choose
    have hj₀ := hex.choose_spec
    set y'₀ := atlasCoord C₂.phi (h₁.f (i, y)) j₀
    have hCf_eq : hC.f (i, y) = h₂.f (j₀, y'₀) := by dsimp only [hC, h4CompAffHom]; simp only [hex, ↓reduceDIte]; rfl
    have hCu_eq : hC.unit i k y = h₂.unit j₀ k y'₀ * h₁.unit i j₀ y := by dsimp only [hC, h4CompAffHom]; simp only [hex, ↓reduceDIte]; rfl
    have hCs_eq : hC.shift i k y = (h₂.unit j₀ k y'₀)⁻¹ * h₁.shift i j₀ y + h₂.shift j₀ k y'₀ := by dsimp only [hC, h4CompAffHom]; simp only [hex, ↓reduceDIte]; rfl
    obtain ⟨p1, hp1_same, hp1_V, j_w, hj_w, hj_wW⟩ := hW_iy
    have hsame_f1 := hComp₁.2.2.2.2.2.1.1 (i, y) p1 hyC.1 hp1_V hp1_same
    have hq_W : AtlasIn C₂.O C₂.phi W₂ (j₀, y'₀) :=
      ⟨(j_w, atlasCoord C₂.phi (h₁.f p1) j_w),
        s31b2b1b_atlasSame_trans hA₂ (s31b2b1b_atlasSame_symm hA₂ (⟨hj₀.1, rfl⟩ : AtlasSame C₂.O C₂.phi (h₁.f (i, y)) (j₀, y'₀)))
          (s31b2b1b_atlasSame_trans hA₂ hsame_f1 (⟨hj_w, rfl⟩ : AtlasSame C₂.O C₂.phi (h₁.f p1) (j_w, atlasCoord C₂.phi (h₁.f p1) j_w))), hj_wW⟩
    obtain ⟨⟨j₁, y'₁⟩, hsame_01, hy'₁_V21⟩ := (hW₂_sub _ hq_W).2
    have hfq1 : AtlasSame C₂.O C₂.phi (h₁.f (i, y)) (j₁, y'₁) :=
      s31b2b1b_atlasSame_trans hA₂ (⟨hj₀.1, rfl⟩ : AtlasSame C₂.O C₂.phi (h₁.f (i, y)) (j₀, y'₀)) hsame_01
    have hy'₁_eq : atlasCoord C₂.phi (h₁.f (i, y)) j₁ = y'₁ := hfq1.2
    have hinv1 := hh21_inv i j₁ y hyC.1 hfq1.1 (by rw [hy'₁_eq, ← hh21_Vsrc]; exact hy'₁_V21)
    rw [hy'₁_eq] at hinv1
    have hik : AtlasInChart C₁.O (i, y) k :=
      ((s31b2b1b_atlasSame_inChart hA₁ (hC_f_same i y hyC ⟨p1, hp1_same, hp1_V, j_w, hj_w, hj_wW⟩) k).1).mp hfk_1
    have h21_k : AtlasInChart C₁.O (h21.f (j₁, y'₁)) k :=
      ((s31b2b1b_atlasSame_inChart hA₁ hinv1.1 k).1).mpr hik
    have h21_i : AtlasInChart C₁.O (h21.f (j₁, y'₁)) i :=
      ((s31b2b1b_atlasSame_inChart hA₁ hinv1.1 i).1).mpr (s31b2b1b_atlasSame_refl hA₁ ((hComp₁.2.2.2.1.1 i).2 hyC.1)).1
    have h2_k : AtlasInChart C₁.O (h₂.f (j₀, y'₀)) k := by rwa [← hCf_eq]
    have hus_eq := hW₂_us j₀ j₁ k y'₀ y'₁ hj₀.2 hy'₁_V21 hq_W hsame_01 h2_k h21_k
    have hcoc1 := hComp₁.2.2.2.2.2.2.2.2.2.2.2.1 i i j₀ j₁ y y hyC.1 hyC.1
      (s31b2b1b_atlasSame_refl hA₁ ((hComp₁.2.2.2.1.1 i).2 hyC.1)) hj₀.1 hfq1.1
    have hc_ii : C₁.c i i y = 1 := hCon₁.1.2.1 i y ((hComp₁.2.2.2.1.1 i).2 hyC.1)
    have ha_ii : C₁.a i i y = 0 := hTor₁.2.1 i y ((hComp₁.2.2.2.1.1 i).2 hyC.1)
    rw [hc_ii, mul_one, ha_ii, mul_zero, zero_add] at hcoc1
    have hcoc21 := hh21_comp.2.2.2.2.2.2.2.2.2.2.2.1 j₁ j₁ i k y'₁ y'₁ hy'₁_V21 hy'₁_V21
      (s31b2b1b_atlasSame_refl hA₂ ((hh21_comp.2.2.2.1.1 j₁).2 hy'₁_V21)) h21_i h21_k
    have hc_j1 : C₂.c j₁ j₁ y'₁ = 1 := hCon₂.1.2.1 j₁ y'₁ ((hh21_comp.2.2.2.1.1 j₁).2 hy'₁_V21)
    have ha_j1 : C₂.a j₁ j₁ y'₁ = 0 := hTor₂.2.1 j₁ y'₁ ((hh21_comp.2.2.2.1.1 j₁).2 hy'₁_V21)
    have hy_coord_eq : atlasCoord C₁.phi (h21.f (j₁, y'₁)) i = y := by
      have := (s31b2b1b_atlasSame_inChart hA₁ hinv1.1 i).2 h21_i
      rw [this]; exact (hA₁.2.2.1 i).2 y ((hComp₁.2.2.2.1.1 i).2 hyC.1)
    rw [hc_j1, mul_one, ha_j1, mul_zero, zero_add, hy_coord_eq] at hcoc21
    have hCu_c1 : hC.unit i k y = C₁.c i k y := by
      rw [hCu_eq, ← hus_eq.1, mul_assoc, ← hcoc1.1, hcoc21.1, mul_assoc, hinv1.2.1, mul_one]
    have hCs_a1 : hC.shift i k y = C₁.a i k y := by
      rw [hCs_eq, ← hus_eq.1, ← hus_eq.2, mul_inv, mul_assoc]
      calc (h21.unit j₁ k y'₁)⁻¹ * ((C₂.c j₀ j₁ y'₀)⁻¹ * h₁.shift i j₀ y) +
            ((h21.unit j₁ k y'₁)⁻¹ * C₂.a j₀ j₁ y'₀ + h21.shift j₁ k y'₁)
          = (h21.unit j₁ k y'₁)⁻¹ * ((C₂.c j₀ j₁ y'₀)⁻¹ * h₁.shift i j₀ y + C₂.a j₀ j₁ y'₀) + h21.shift j₁ k y'₁ := by ring
        _ = (h21.unit j₁ k y'₁)⁻¹ * h₁.shift i j₁ y + h21.shift j₁ k y'₁ := by rw [← hcoc1.2]
        _ = (C₁.c i k y)⁻¹ * ((h21.unit j₁ i y'₁)⁻¹ * h₁.shift i j₁ y + h21.shift j₁ i y'₁) + C₁.a i k y := by
            rw [hcoc21.1, hcoc21.2, mul_inv]; ring
        _ = C₁.a i k y := by rw [hinv1.2.2, mul_zero, zero_add]
    have hcoc_c1 := hCon₁.1.2.2 i i₂ k y hsame_12.1 (hsame_12.2.symm ▸ hfk_2)
    have hcoc_a1 := hTor₁.2.2 i i₂ k y hsame_12.1 (hsame_12.2.symm ▸ hfk_2)
    change C₁.c i₂ k y₂ * C₁.c i i₂ y = hC.unit i k y ∧
      (C₁.c i₂ k y₂)⁻¹ * C₁.a i i₂ y + C₁.a i₂ k y₂ = hC.shift i k y
    have hy2_eq : C₁.phi i i₂ y = y₂ := hsame_12.2
    rw [hCu_c1, hCs_a1, ← hy2_eq]
    exact ⟨hcoc_c1, by rw [hcoc_a1]; ring⟩

/-! ### 4. Compactness Lemma: Finite Sky-Covering Open Coordinate Cells -/

private lemma s31b2b1b_sky_cells
    {k : ℕ} {ι : Type} [Fintype ι]
    {B Ω_cov : Set (H1PassiveParameterV1 k)} {P_open : Set (H1PassivePointV1 k)}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {r_G δ_m r_v : ℝ} {p₀ : H1PassiveParameterV1 k}
    {H_A H_B : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt}
    {J_aff : H1PassiveParameterV1 k → CalibratedAffineHom ι ι}
    (hΩ_sub_B : Ω_cov ⊆ B)
    (hRelSky : H1RelativeContactSkyCoordinatesV1 B P_open
      (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O))
    (hrG_pos : 0 < r_G) (hΩrG_sub : Ω_cov ×ˢ Metric.ball (0 : Point) r_G ⊆ P_open)
    (hδm_pos : 0 < δ_m) (hball_sub : Metric.ball p₀ δ_m ⊆ Ω_cov)
    (hA0b : IsHoloAtlas 5
      (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2))).U
      (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2))).O
      (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2))).phi)
    (hHA_U : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
      (‖hitBase c w‖ < r_v ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) →
      (H_A p₀ c w).2 ∈ (opToCalibratedAffine (O p₀.1 p₀.2)).U (H_A p₀ c w).1)
    (hH_cov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
      (‖hitBase c w‖ < r_v ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) ∧
      AtlasSame (opToCalibratedAffine (O p₀.1 p₀.2)).O (opToCalibratedAffine (O p₀.1 p₀.2)).phi
        (H_A p₀ c w) ((opToCalibratedAffine (O p₀.1 p₀.2)).Q 0 ab1 ab2 z))
    (hHB_U : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
      (‖hitBase c w‖ < r_v ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) →
      (conjAtlasPt (H_B (h4ConjParamV1 p₀) c.swap (h4LorentzRayInvV1 w))).2 ∈
        (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p₀).1 (h4ConjParamV1 p₀).2))).U
          (conjAtlasPt (H_B (h4ConjParamV1 p₀) c.swap (h4LorentzRayInvV1 w))).1)
    (hJ_an : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
      (‖hitBase c w‖ < r_v ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) →
      let Cf := fun p => opToCalibratedAffine (O p.1 p.2)
      let CfBar := fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
      let H_B_c := conjAtlasPt (H_B (h4ConjParamV1 p₀) c.swap (h4LorentzRayInvV1 w))
      ∀ i j : ι, AtlasInChart (Cf p₀).O (H_A p₀ c w) i → AtlasInChart (CfBar p₀).O H_B_c j →
        let y₀ := atlasCoord (Cf p₀).phi (H_A p₀ c w) i
        (∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, y₀),
          q.2 ∈ (J_aff q.1).Vsrc i ∧ AtlasInChart (CfBar q.1).O ((J_aff q.1).f (i, q.2)) j) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt =>
          atlasCoord (CfBar q.1).phi ((J_aff q.1).f (i, q.2)) j) (p₀, y₀) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (J_aff q.1).unit i j q.2) (p₀, y₀) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (J_aff q.1).shift i j q.2) (p₀, y₀)) :
    ∃ (δ_c : ℝ) (n_c : ℕ) (srcIdx tgtIdx : Fin n_c → ι) (cell : Fin n_c → Set P9Pt),
      0 < δ_c ∧ δ_c ≤ δ_m ∧
      (∀ a, IsOpen (cell a)) ∧
      (∀ p ∈ Metric.ball p₀ δ_c, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : Fin n_c,
        AtlasInChart (opToCalibratedAffine (O p.1 p.2)).O ((opToCalibratedAffine (O p.1 p.2)).Q 0 ab1 ab2 z) (srcIdx a) ∧
        atlasCoord (opToCalibratedAffine (O p.1 p.2)).phi ((opToCalibratedAffine (O p.1 p.2)).Q 0 ab1 ab2 z) (srcIdx a) ∈ cell a) ∧
      (∀ a,
        let CfBar := fun p => conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))
        (∀ p ∈ Metric.ball p₀ δ_c, ∀ y ∈ cell a,
          y ∈ (J_aff p).Vsrc (srcIdx a) ∧ AtlasInChart (CfBar p).O ((J_aff p).f (srcIdx a, y)) (tgtIdx a)) ∧
        AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × P9Pt =>
          atlasCoord (CfBar z.1).phi ((J_aff z.1).f (srcIdx a, z.2)) (tgtIdx a)) (Metric.ball p₀ δ_c ×ˢ cell a) ∧
        AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × P9Pt =>
          (J_aff z.1).unit (srcIdx a) (tgtIdx a) z.2) (Metric.ball p₀ δ_c ×ˢ cell a) ∧
        AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × P9Pt =>
          (J_aff z.1).shift (srcIdx a) (tgtIdx a) z.2) (Metric.ball p₀ δ_c ×ˢ cell a)) := by
  let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => opToCalibratedAffine (O p.1 p.2)
  let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
  have hp₀Ω : p₀ ∈ Ω_cov := hball_sub (Metric.mem_ball_self hδm_pos)
  have hP0 : (p₀, (0 : Point)) ∈ P_open := hΩrG_sub ⟨hp₀Ω, Metric.mem_ball_self hrG_pos⟩
  have hA0 := hRelSky.atlas (p₀, 0) hP0
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hloc : ∀ (ab : Bool × Bool) (z₀ : ℂ × ℂ),
      ∃ (i j : ι) (y₀ : P9Pt) (r_y δ_z ε_z : ℝ),
        0 < r_y ∧ 0 < δ_z ∧ δ_z ≤ δ_m ∧ 0 < ε_z ∧
        (∀ p ∈ Metric.ball p₀ δ_z, ∀ z ∈ Metric.ball z₀ ε_z,
          AtlasInChart (Cf p).O ((Cf p).Q 0 ab.1 ab.2 z) i ∧
          atlasCoord (Cf p).phi ((Cf p).Q 0 ab.1 ab.2 z) i ∈ Metric.ball y₀ r_y) ∧
        (∀ p ∈ Metric.ball p₀ δ_z, ∀ y ∈ Metric.ball y₀ r_y,
          y ∈ (J_aff p).Vsrc i ∧ AtlasInChart (CfBar p).O ((J_aff p).f (i, y)) j) ∧
        AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt =>
          atlasCoord (CfBar q.1).phi ((J_aff q.1).f (i, q.2)) j) (Metric.ball p₀ δ_z ×ˢ Metric.ball y₀ r_y) ∧
        AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (J_aff q.1).unit i j q.2)
          (Metric.ball p₀ δ_z ×ˢ Metric.ball y₀ r_y) ∧
        AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (J_aff q.1).shift i j q.2)
          (Metric.ball p₀ δ_z ×ˢ Metric.ball y₀ r_y) := by
    intro ⟨ab1, ab2⟩ z₀
    obtain ⟨c, w, hw, hsame⟩ := hH_cov ab1 ab2 z₀
    set i : ι := (H_A p₀ c w).1
    set H_B_c := conjAtlasPt (H_B (h4ConjParamV1 p₀) c.swap (h4LorentzRayInvV1 w))
    set j : ι := H_B_c.1
    set y₀ : P9Pt := atlasCoord (Cf p₀).phi (H_A p₀ c w) i
    have hi : AtlasInChart (Cf p₀).O (H_A p₀ c w) i := (s31b2b1b_atlasSame_refl hA0 (hHA_U c w hw)).1
    have hj : AtlasInChart (CfBar p₀).O H_B_c j := (s31b2b1b_atlasSame_refl hA0b (hHB_U c w hw)).1
    obtain ⟨hev_J, hf_an, hu_an, hs_an⟩ := hJ_an c w hw i j hi hj
    obtain ⟨r_J, hrJ_pos, hrJ⟩ := Metric.eventually_nhds_iff.mp
      (hev_J.and (hf_an.eventually_analyticAt.and (hu_an.eventually_analyticAt.and hs_an.eventually_analyticAt)))
    let fHom : H1PassiveParameterV1 k × (ℂ × ℂ) → H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k) :=
      fun u => ((u.1, (0 : Point)), (p1Spinor ab1 u.2.1, p1Spinor ab2 u.2.2))
    have hfHom_cont : Continuous fHom := by
      refine (continuous_fst.prodMk continuous_const).prodMk
        ((continuous_pi fun s => by unfold p1Spinor; split_ifs; exact continuous_const; exact continuous_fst.comp continuous_snd).prodMk
          (continuous_pi fun s => by unfold p1Spinor; split_ifs; exact continuous_const; exact continuous_snd.comp continuous_snd))
    have hsp1_ne : p1Spinor ab1 z₀.1 ≠ 0 := fun h0 => by have := congrFun h0 (p1Hat ab1); simp [p1Spinor] at this
    have hsp2_ne : p1Spinor ab2 z₀.2 ≠ 0 := fun h0 => by have := congrFun h0 (p1Hat ab2); simp [p1Spinor] at this
    obtain ⟨j₀, hj₀_ev, hj₀_an⟩ := hRelSky.homogeneous_read (fHom (p₀, z₀)) hP0 hsp1_ne hsp2_ne
    have hsame_hom0 : AtlasSame (Cf p₀).O (Cf p₀).phi (h1CanonicalHomogeneousSkyV1 O (fHom (p₀, z₀))) (H_A p₀ c w) :=
      s31b2b1b_atlasSame_trans hA0 (hRelSky.same_sky (p₀, 0) hP0 ab1 ab2 z₀) (s31b2b1b_atlasSame_symm hA0 hsame)
    have hi_hom0 := (s31b2b1b_atlasSame_inChart hA0 (s31b2b1b_atlasSame_symm hA0 hsame_hom0) i).1.mp hi
    have hcoord_eq0 : atlasCoord (Cf p₀).phi (h1CanonicalHomogeneousSkyV1 O (fHom (p₀, z₀))) i = y₀ :=
      ((s31b2b1b_atlasSame_inChart hA0 hsame_hom0 i).2 hi_hom0)
    have hsym1 := hA0.2.2.2.2.1 _ j₀ hj₀_ev.self_of_nhds
    have hsym2 := hA0.2.2.2.2.2.1 _ j₀ _ hj₀_ev.self_of_nhds
    have hj₀_O : (p₀, atlasCoord (Cf p₀).phi (h1CanonicalHomogeneousSkyV1 O (fHom (p₀, z₀))) j₀) ∈
        h1RelativeContactOverlapV1 B Cf j₀ i :=
      ⟨hΩ_sub_B hp₀Ω, (hA0.2.2.2.2.2.2.1 j₀ _ i _ hsym1 (by rwa [hsym2])).1⟩
    have hpair_cont : ContinuousAt (fun u : H1PassiveParameterV1 k × (ℂ × ℂ) =>
        (u.1, atlasCoord (Cf u.1).phi (h1CanonicalHomogeneousSkyV1 O (fHom u)) j₀)) (p₀, z₀) :=
      (continuous_fst.continuousAt (x := (p₀, z₀))).prodMk (hj₀_an.continuousAt.comp hfHom_cont.continuousAt)
    have htr_at : AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (Cf q.1).phi j₀ i q.2)
        (p₀, atlasCoord (Cf p₀).phi (h1CanonicalHomogeneousSkyV1 O (fHom (p₀, z₀))) j₀) :=
      hRelSky.transition_an j₀ i _ hj₀_O
    have htr_cont : ContinuousAt (fun u : H1PassiveParameterV1 k × (ℂ × ℂ) =>
        (Cf u.1).phi j₀ i (atlasCoord (Cf u.1).phi (h1CanonicalHomogeneousSkyV1 O (fHom u)) j₀)) (p₀, z₀) :=
      ContinuousAt.comp
        (f := fun u : H1PassiveParameterV1 k × (ℂ × ℂ) =>
          (u.1, atlasCoord (Cf u.1).phi (h1CanonicalHomogeneousSkyV1 O (fHom u)) j₀))
        (g := fun q : H1PassiveParameterV1 k × P9Pt => (Cf q.1).phi j₀ i q.2)
        htr_at.continuousAt hpair_cont
    have htr_val : (Cf p₀).phi j₀ i (atlasCoord (Cf p₀).phi (h1CanonicalHomogeneousSkyV1 O (fHom (p₀, z₀))) j₀) = y₀ := by
      rw [← hcoord_eq0]; exact (hA0.2.2.2.2.2.2.1 _ j₀ i _ hj₀_ev.self_of_nhds hj₀_O.2).2
    have hev_sky : ∀ᶠ u : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p₀, z₀),
        AtlasInChart (Cf u.1).O ((Cf u.1).Q 0 ab1 ab2 u.2) i ∧
        atlasCoord (Cf u.1).phi ((Cf u.1).Q 0 ab1 ab2 u.2) i ∈ Metric.ball y₀ r_J := by
      filter_upwards [(continuous_fst.continuousAt (x := (p₀, z₀))).preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδm_pos)),
        hfHom_cont.continuousAt.tendsto.eventually hj₀_ev,
        hpair_cont.preimage_mem_nhds ((hRelSky.overlap_open j₀ i).mem_nhds hj₀_O),
        htr_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [htr_val]; exact Metric.mem_ball_self hrJ_pos))]
        with u hu1 hu2 hu3 hu4
      have huP : (u.1, (0 : Point)) ∈ P_open := hΩrG_sub ⟨hball_sub hu1, Metric.mem_ball_self hrG_pos⟩
      have hAu := hRelSky.atlas _ huP
      have htr := hAu.2.2.2.2.2.2.1 _ j₀ i _ hu2 hu3.2
      have hconv := s31b2b1b_atlasSame_inChart hAu (hRelSky.same_sky _ huP ab1 ab2 u.2) i
      exact ⟨hconv.1.mp htr.1, by rw [← hconv.2 htr.1]; change (Cf u.1).phi _ i _ ∈ _; rw [← htr.2]; exact hu4⟩
    obtain ⟨ε_s, hεs_pos, hεs⟩ := Metric.eventually_nhds_iff.mp hev_sky
    refine ⟨i, j, y₀, r_J, min (min δ_m r_J) ε_s, ε_s, hrJ_pos,
      lt_min (lt_min hδm_pos hrJ_pos) hεs_pos, le_trans (min_le_left _ _) (min_le_left _ _), hεs_pos,
      fun p hp z hz => hεs (y := (p, z)) (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _), Metric.mem_ball.mp hz⟩),
      fun p hp y hy => (hrJ (y := (p, y)) (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hp) (le_trans (min_le_left _ _) (min_le_right _ _)),
          Metric.mem_ball.mp hy⟩)).1,
      fun q hq => (hrJ (y := q) (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (le_trans (min_le_left _ _) (min_le_right _ _)),
          Metric.mem_ball.mp hq.2⟩)).2.1,
      fun q hq => (hrJ (y := q) (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (le_trans (min_le_left _ _) (min_le_right _ _)),
          Metric.mem_ball.mp hq.2⟩)).2.2.1,
      fun q hq => (hrJ (y := q) (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (le_trans (min_le_left _ _) (min_le_right _ _)),
          Metric.mem_ball.mp hq.2⟩)).2.2.2⟩
  choose idxI idxJ ptY radY radD radE hradY hradD hradD_le hradE hsky_cov hJ_mem hJ_f hJ_u hJ_s using hloc
  have hsub : ∀ ab : Bool × Bool, ∃ S : Finset (ℂ × ℂ), K ⊆ ⋃ z ∈ S, Metric.ball z (radE ab z) := fun ab => by
    obtain ⟨S, hS⟩ := hK_comp.elim_finite_subcover (fun z : ℂ × ℂ => Metric.ball z (radE ab z))
      (fun z => Metric.isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hradE ab z)⟩)
    exact ⟨S, hS⟩
  choose Sfin hSfin using hsub
  let Idx := Σ ab : Bool × Bool, {z // z ∈ Sfin ab}
  have hIdx_nonempty : Nonempty Idx := by
    have h0 : ((0 : ℂ), (0 : ℂ)) ∈ K := ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨z, hzS, _⟩ := mem_iUnion₂.mp (hSfin (false, false) h0)
    exact ⟨⟨(false, false), ⟨z, hzS⟩⟩⟩
  let eIdx := Fintype.equivFin Idx
  let n_c := Fintype.card Idx
  have hU_ne : (Finset.univ : Finset (Fin n_c)).Nonempty := by
    obtain ⟨x⟩ := hIdx_nonempty; exact ⟨eIdx x, Finset.mem_univ _⟩
  let δ_c : ℝ := (Finset.univ : Finset (Fin n_c)).inf' hU_ne fun a => radD (eIdx.symm a).1 (eIdx.symm a).2.1
  have hδc_pos : 0 < δ_c := (Finset.lt_inf'_iff hU_ne).mpr fun a _ => hradD _ _
  have hδc_le : ∀ a : Fin n_c, δ_c ≤ radD (eIdx.symm a).1 (eIdx.symm a).2.1 :=
    fun a => Finset.inf'_le _ (Finset.mem_univ a)
  have hδc_le_m : δ_c ≤ δ_m := by
    obtain ⟨a₀, _⟩ := hU_ne; exact le_trans (hδc_le a₀) (hradD_le _ _)
  refine ⟨δ_c, n_c,
    fun a => idxI (eIdx.symm a).1 (eIdx.symm a).2.1,
    fun a => idxJ (eIdx.symm a).1 (eIdx.symm a).2.1,
    fun a => Metric.ball (ptY (eIdx.symm a).1 (eIdx.symm a).2.1) (radY (eIdx.symm a).1 (eIdx.symm a).2.1),
    hδc_pos, hδc_le_m, fun _ => Metric.isOpen_ball, ?_, ?_⟩
  · intro p hp ab1 ab2 z
    have hpP : (p, (0 : Point)) ∈ P_open :=
      hΩrG_sub ⟨hball_sub (Metric.ball_subset_ball hδc_le_m hp), Metric.mem_ball_self hrG_pos⟩
    have hAp := hRelSky.atlas (p, 0) hpP
    have hSkyp := hRelSky.sky (p, 0) hpP
    let ab1' : Bool := if ‖z.1‖ ≤ 1 then ab1 else !ab1
    let z1' : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
    let ab2' : Bool := if ‖z.2‖ ≤ 1 then ab2 else !ab2
    let z2' : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
    have hz1'_le : ‖z1'‖ ≤ 1 := by
      dsimp only [z1']; split_ifs with h
      · exact h
      · push Not at h; rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
    have hz2'_le : ‖z2'‖ ≤ 1 := by
      dsimp only [z2']; split_ifs with h
      · exact h
      · push Not at h; rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
    have hsame_red : AtlasSame (Cf p).O (Cf p).phi ((Cf p).Q 0 ab1 ab2 z) ((Cf p).Q 0 ab1' ab2' (z1', z2')) := by
      refine hSkyp.1 ab1 ab2 z ab1' ab2' (z1', z2') ⟨?_, ?_⟩
      · dsimp only [ab1', z1']; split_ifs with h
        · exact Or.inl ⟨rfl, rfl⟩
        · push Not at h
          have hne : z.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
          exact Or.inr ⟨by cases ab1 <;> decide, hne, rfl⟩
      · dsimp only [ab2', z2']; split_ifs with h
        · exact Or.inl ⟨rfl, rfl⟩
        · push Not at h
          have hne : z.2 ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
          exact Or.inr ⟨by cases ab2 <;> decide, hne, rfl⟩
    have hK_mem : (z1', z2') ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz1'_le,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hz2'_le⟩
    obtain ⟨z₀, hz₀S, hz_ball⟩ := mem_iUnion₂.mp (hSfin (ab1', ab2') hK_mem)
    let a : Fin n_c := eIdx ⟨(ab1', ab2'), ⟨z₀, hz₀S⟩⟩
    have ha_symm : eIdx.symm a = ⟨(ab1', ab2'), ⟨z₀, hz₀S⟩⟩ := eIdx.symm_apply_apply _
    have hδ_a : δ_c ≤ radD (ab1', ab2') z₀ := by
      have h1 := hδc_le a; rw [ha_symm] at h1; exact h1
    have hcov := hsky_cov (ab1', ab2') z₀ p (Metric.ball_subset_ball hδ_a hp) (z1', z2') hz_ball
    have hconv := s31b2b1b_atlasSame_inChart hAp hsame_red (idxI (ab1', ab2') z₀)
    refine ⟨a, ?_, ?_⟩
    · dsimp only; rw [ha_symm]; exact hconv.1.mpr hcov.1
    · dsimp only; rw [ha_symm, hconv.2 (hconv.1.mpr hcov.1)]; exact hcov.2
  · intro a
    have hsub_p : Metric.ball p₀ δ_c ⊆ Metric.ball p₀ (radD (eIdx.symm a).1 (eIdx.symm a).2.1) :=
      Metric.ball_subset_ball (hδc_le a)
    exact ⟨fun p hp y hy => hJ_mem _ _ p (hsub_p hp) y hy,
      (hJ_f _ _).mono (Set.prod_mono hsub_p Subset.rfl),
      (hJ_u _ _).mono (Set.prod_mono hsub_p Subset.rfl),
      (hJ_s _ _).mono (Set.prod_mono hsub_p Subset.rfl)⟩

/-! ### 5. Main Theorem Assembly -/

theorem S_h_4c2d_lorentz_paired_aff_central_b2_v1_v1
    (hEmb : T_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1)
    (hDir : T_h_4c2d_lorentz_aff_dir_builder_v1)
    (hFlow : T_4_2_family_hit_flow_data)
    (h57rec : T_5_7_affine_recognition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hOsg : T_holo_osgood) :
    T_h_4c2d_lorentz_paired_aff_central_b2_v1 := by
  intro k ι _ B Ω_cov P_open L O r_G ρ_N B_N G gN φ_exp ψ_exp Cf
    hB_open hΩ_open hΩ_sub_B hΩ_sym hRelSky hΩrG_sub hIndOp hL_conj
    hrG_pos hρN_pos hBN_pos hG_an hG_sym hgN_an hgN_bd hφ_an hψ_an hφ_maps hPt p₀ hp₀ hRelHaus
  obtain ⟨r_N, Tm_N, hrN_pos, h3rN, hrN_lt, hFlow_mk⟩ := hFlow ρ_N B_N hρN_pos
  obtain ⟨F_N, γ_N, hF_an, hγ_an, hHit_all⟩ :=
    hFlow_mk (H1PassiveParameterV1 k) Ω_cov gN hΩ_open hgN_an hgN_bd (fun p hp => (hPt p hp).2.1)
  have hPt_emb : ∀ p ∈ Ω_cov,
      CalibratedAffineRecovers (Cf p) (fun x => G (p, x)) ∧
      IsMarkedEinsteinGerm (L p.1 p.2) (fun x => gN (p, x)) ∧
      φ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      IsFixedMarkIsometryVia (fun x => φ_exp (p, x)) (fun x => gN (p, x)) (fun x => G (p, x)) ∧
      IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
        (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N := fun p hp =>
    let h := hPt p hp
    ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, hHit_all p hp⟩
  have hPt_dir : ∀ p ∈ Ω_cov,
      CalibratedAffineRecovers (Cf p) (fun x => G (p, x)) ∧
      IsMarkedEinsteinGerm (L p.1 p.2) (fun x => gN (p, x)) ∧
      φ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      ψ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun y => ψ_exp (p, y)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      IsFixedMarkIsometryVia (fun x => φ_exp (p, x)) (fun x => gN (p, x)) (fun x => G (p, x)) ∧
      IsFixedMarkIsometryVia (fun y => ψ_exp (p, y)) (fun x => G (p, x)) (fun x => gN (p, x)) ∧
      (fun x => ψ_exp (p, φ_exp (p, x))) =ᶠ[𝓝 (0 : Point)] id ∧
      (fun y => φ_exp (p, ψ_exp (p, y))) =ᶠ[𝓝 (0 : Point)] id ∧
      IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
        (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N ∧
      ∀ x ∈ Metric.ball (0 : Point) ρ_N,
        gN (h4ConjParamV1 p, LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN (p, x)) :=
    fun p hp =>
      let h := hPt p hp
      ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
       h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
       h.2.2.2.2.2.2.2.2.2.2.1, hHit_all p hp, h.2.2.2.2.2.2.2.2.2.2.2⟩
  set p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
  have hp₀bar : p₀bar ∈ Ω_cov := hΩ_sym p₀ hp₀
  have hEmb_at := hEmb B Ω_cov P_open L O r_G ρ_N r_N Tm_N G gN F_N φ_exp γ_N
    hB_open hΩ_open hΩ_sub_B hRelSky hIndOp hrG_pos hρN_pos hrN_pos h3rN hrN_lt
    hΩrG_sub hG_an hG_sym hgN_an hF_an hφ_an hφ_maps hγ_an hPt_emb
  obtain ⟨δ_1, r_1, H_1, τH_1, hδ1_pos, hball1_sub, hr1_pos, hr1_lt, h20r1,
    hH1_an, hH1_tor, hH1_hit, hH1_rad, hH1_loc, hH1_cov⟩ := hEmb_at p₀ hp₀ (hRelHaus p₀ (Or.inl rfl))
  obtain ⟨δ_2, r_2, H_2, τH_2, hδ2_pos, hball2_sub, hr2_pos, hr2_lt, h20r2,
    hH2_an, hH2_tor, hH2_hit, hH2_rad, hH2_loc, hH2_cov⟩ :=
      hEmb_at p₀bar hp₀bar (hRelHaus p₀bar (Or.inr rfl))
  -- Choose common symmetric radii (reusing H_1 on the real slice p₀bar = p₀)
  let H_B : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt :=
    if p₀bar = p₀ then H_1 else H_2
  let τH_B : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι → ℂ :=
    if p₀bar = p₀ then τH_1 else τH_2
  let δ_0 : ℝ := if p₀bar = p₀ then δ_1 else min (min δ_1 δ_2) (dist p₀ p₀bar / 3)
  let r_e : ℝ := if p₀bar = p₀ then r_1 else min r_1 r_2
  have hδ0_pos : 0 < δ_0 := by
    dsimp only [δ_0]; split_ifs with h
    · exact hδ1_pos
    · exact lt_min (lt_min hδ1_pos hδ2_pos) (div_pos (dist_pos.mpr (Ne.symm h)) (by norm_num))
  have hre_pos : 0 < r_e := by dsimp only [r_e]; split_ifs; exact hr1_pos; exact lt_min hr1_pos hr2_pos
  have hre_le1 : r_e ≤ r_1 := by dsimp only [r_e]; split_ifs; exact le_rfl; exact min_le_left _ _
  have hre_le2 : p₀bar ≠ p₀ → r_e ≤ r_2 := fun h => by
    dsimp only [r_e]; simp only [h, ↓reduceIte]; exact min_le_right _ _
  have hδ0_le1 : δ_0 ≤ δ_1 := by dsimp only [δ_0]; split_ifs; exact le_rfl; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hre_lt : r_e < r_N / 200 := lt_of_le_of_lt hre_le1 hr1_lt
  have h20re : 20 * r_e < Tm_N := by linarith [h20r1, hre_le1]
  obtain ⟨r_v1, hrv1_pos, hrv1_le, hrad1⟩ := hH1_rad r_e hre_pos
  obtain ⟨r_v2, hrv2_pos, hrv2_le, hrad2⟩ := hH2_rad r_e hre_pos
  let r_v : ℝ := if p₀bar = p₀ then r_v1 else min r_v1 r_v2
  have hrv_pos : 0 < r_v := by dsimp only [r_v]; split_ifs; exact hrv1_pos; exact lt_min hrv1_pos hrv2_pos
  have hrv_le1 : r_v ≤ r_v1 := by dsimp only [r_v]; split_ifs; exact le_rfl; exact min_le_left _ _
  have hrv_le_re : r_v ≤ r_e := by
    dsimp only [r_v]; split_ifs with h
    · exact le_trans hrv1_le (min_le_right _ _)
    · exact le_trans (min_le_left _ _) (le_trans hrv1_le (min_le_right _ _))
  have hpre_ball : ∀ δ : ℝ, h4ConjParamV1 ⁻¹' Metric.ball p₀ δ = Metric.ball p₀bar δ := fun δ => by
    ext p; simp only [Set.mem_preimage, Metric.mem_ball]
    rw [← s31b2b1b_conjParam_dist p p₀bar, s31b2b1b_conjParam_invol]
  have hball0_sub1 : Metric.ball p₀ δ_0 ⊆ Metric.ball p₀ δ_1 := Metric.ball_subset_ball hδ0_le1
  have hball0_subΩ : Metric.ball p₀ δ_0 ⊆ Ω_cov := hball0_sub1.trans hball1_sub
  have hball0bar_subΩ : Metric.ball p₀bar δ_0 ⊆ Ω_cov := by
    intro p hp; rw [← hpre_ball δ_0] at hp
    simpa [s31b2b1b_conjParam_invol] using hΩ_sym (h4ConjParamV1 p) (hball0_subΩ hp)
  have hball0bar_subB : Metric.ball p₀bar δ_0 ⊆ Metric.ball p₀bar (if p₀bar = p₀ then δ_1 else δ_2) := by
    dsimp only [δ_0]; split_ifs with h
    · exact Subset.rfl
    · exact Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _))
  have hH_A_pkg :
      (∀ p ∈ Metric.ball p₀ δ_0, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
          (‖hitBase c w‖ < r_e ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2) →
          (H_1 p c w).2 ∈ (Cf p).U (H_1 p c w).1 ∧
          ∀ i : ι, AtlasInChart (Cf p).O (H_1 p c w) i →
            (∀ᶠ q in 𝓝 (p, w), AtlasInChart (Cf q.1).O (H_1 q.1 c q.2) i) ∧
            AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
              atlasCoord (Cf q.1).phi (H_1 q.1 c q.2) i) (p, w) ∧
            AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) => τH_1 q.1 c q.2 i) (p, w) ∧
            ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
              HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H_1 p c w') i) (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) ∧
      (∀ p ∈ Metric.ball p₀ δ_0, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
          (‖hitBase c w‖ < r_e ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2) →
          ∀ i j : ι, AtlasInChart (Cf p).O (H_1 p c w) i → AtlasInChart (Cf p).O (H_1 p c w) j →
            let y := atlasCoord (Cf p).phi (H_1 p c w) i
            τH_1 p c w j = ((Cf p).c i j y)⁻¹ * τH_1 p c w i + (Cf p).a i j y) ∧
      (∀ p ∈ Metric.ball p₀ δ_0, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
          (‖hitBase c w‖ < r_e ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2) →
          (‖hitBase d w'‖ < r_e ∧ ‖w' 3‖ < 3 / 2 ∧ ‖w' 4‖ < 3 / 2) →
          (AtlasSame (Cf p).O (Cf p).phi (H_1 p c w) (H_1 p d w') ↔
            ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
              (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ)) ∧
      (∀ p ∈ Metric.ball p₀ δ_0, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
          (‖hitBase c w‖ < r_v ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) →
          (‖hitBase d w'‖ < r_v ∧ ‖w' 3‖ < 5 / 4 ∧ ‖w' 4‖ < 5 / 4) →
          (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
            (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ) →
          ∃ w_path : ℂ → (Fin 5 → ℂ),
            AnalyticOnNhd ℂ w_path (Metric.closedBall (0 : ℂ) 1) ∧ w_path 1 = w' ∧
            ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
              (‖hitBase d (w_path t)‖ < r_e ∧ ‖w_path t 3‖ < 3 / 2 ∧ ‖w_path t 4‖ < 3 / 2) ∧
              ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
                (hitBase c (![t * w 0, t * w 1, t * w 2, w 3, w 4]))
                (canonDir (fun x => F_N (p, x)) c (![t * w 0, t * w 1, t * w 2, w 3, w 4])) d (w_path t) s τ) ∧
      (∀ p ∈ Metric.ball p₀ δ_0, ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_e ∧
          ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
            (‖hitBase c w‖ < r_loc ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2) →
            let x := hitBase c w; let y := φ_exp (p, x)
            ∃ (a b : Bool) (z : ℂ × ℂ),
              AtlasSame (Cf p).O (Cf p).phi (H_1 p c w) ((Cf p).Q y a b z) ∧
              (∀ i : ι, AtlasInChart (Cf p).O (H_1 p c w) i → τH_1 p c w i = (Cf p).tau y a b z i) ∧
              (∀ i : ι, AtlasInChart (Cf p).O ((Cf p).Q y a b z) i →
                ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
                  metricPair (G (p, y)) (fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z' => F_N (p, z')) c w)) u =
                    μ * skyKod (Cf p).phi (Cf p).alpha (Cf p).Q y u a b z i)) ∧
      (∀ p ∈ Metric.ball p₀ δ_0, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
            (‖hitBase c w‖ < r_e ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) ∧
            hitBase c w = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1 ∧
            AtlasSame (Cf p).O (Cf p).phi (H_1 p c w) ((Cf p).Q 0 ab1 ab2 z)) := by
    refine ⟨fun p hp c w hw => hH1_an p (hball0_sub1 hp) c w ⟨lt_of_lt_of_le hw.1 hre_le1, hw.2.1, hw.2.2⟩,
      fun p hp c w hw => hH1_tor p (hball0_sub1 hp) c w ⟨lt_of_lt_of_le hw.1 hre_le1, hw.2.1, hw.2.2⟩,
      fun p hp c d w w' hw hw' => hH1_hit p (hball0_sub1 hp) c d w w'
        ⟨lt_of_lt_of_le hw.1 hre_le1, hw.2.1, hw.2.2⟩ ⟨lt_of_lt_of_le hw'.1 hre_le1, hw'.2.1, hw'.2.2⟩,
      fun p hp c d w w' hw hw' hh => ?_,
      fun p hp => ?_,
      fun p hp ab1 ab2 z => ?_⟩
    · obtain ⟨wp, han, hone, hsp⟩ := hrad1 p (hball0_sub1 hp) c d w w'
        ⟨lt_of_lt_of_le hw.1 hrv_le1, hw.2.1, hw.2.2⟩ ⟨lt_of_lt_of_le hw'.1 hrv_le1, hw'.2.1, hw'.2.2⟩ hh
      exact ⟨wp, han, hone, fun t ht => ⟨⟨lt_of_lt_of_le (hsp t ht).1.1 (min_le_right _ _),
        (hsp t ht).1.2.1, (hsp t ht).1.2.2⟩, (hsp t ht).2⟩⟩
    · obtain ⟨rl, hrl_pos, _, hrl⟩ := hH1_loc p (hball0_sub1 hp)
      exact ⟨min rl r_e, lt_min hrl_pos hre_pos, min_le_right _ _, fun c w hw =>
        hrl c w ⟨lt_of_lt_of_le hw.1 (min_le_left _ _), hw.2.1, hw.2.2⟩⟩
    · obtain ⟨c, w, _, hhb, h3, h4, hsame⟩ := hH1_cov p (hball0_sub1 hp) ab1 ab2 z
      exact ⟨c, w, ⟨by rw [hhb, norm_zero]; exact hre_pos, by linarith, by linarith⟩, hhb, h3, h4, hsame⟩
  have hH_B_pkg :
      (∀ p ∈ h4ConjParamV1 ⁻¹' Metric.ball p₀ δ_0, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
          (‖hitBase c w‖ < r_e ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2) →
          (H_B p c w).2 ∈ (Cf p).U (H_B p c w).1 ∧
          ∀ i : ι, AtlasInChart (Cf p).O (H_B p c w) i →
            (∀ᶠ q in 𝓝 (p, w), AtlasInChart (Cf q.1).O (H_B q.1 c q.2) i) ∧
            AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
              atlasCoord (Cf q.1).phi (H_B q.1 c q.2) i) (p, w) ∧
            AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) => τH_B q.1 c q.2 i) (p, w) ∧
            ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
              HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H_B p c w') i) (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) ∧
      (∀ p ∈ h4ConjParamV1 ⁻¹' Metric.ball p₀ δ_0, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
          (‖hitBase c w‖ < r_e ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2) →
          ∀ i j : ι, AtlasInChart (Cf p).O (H_B p c w) i → AtlasInChart (Cf p).O (H_B p c w) j →
            let y := atlasCoord (Cf p).phi (H_B p c w) i
            τH_B p c w j = ((Cf p).c i j y)⁻¹ * τH_B p c w i + (Cf p).a i j y) ∧
      (∀ p ∈ h4ConjParamV1 ⁻¹' Metric.ball p₀ δ_0, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
          (‖hitBase c w‖ < r_e ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2) →
          (‖hitBase d w'‖ < r_e ∧ ‖w' 3‖ < 3 / 2 ∧ ‖w' 4‖ < 3 / 2) →
          (AtlasSame (Cf p).O (Cf p).phi (H_B p c w) (H_B p d w') ↔
            ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
              (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ)) ∧
      (∀ p ∈ h4ConjParamV1 ⁻¹' Metric.ball p₀ δ_0, ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_e ∧
          ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
            (‖hitBase c w‖ < r_loc ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2) →
            let x := hitBase c w; let y := φ_exp (p, x)
            ∃ (a b : Bool) (z : ℂ × ℂ),
              AtlasSame (Cf p).O (Cf p).phi (H_B p c w) ((Cf p).Q y a b z) ∧
              (∀ i : ι, AtlasInChart (Cf p).O (H_B p c w) i → τH_B p c w i = (Cf p).tau y a b z i) ∧
              (∀ i : ι, AtlasInChart (Cf p).O ((Cf p).Q y a b z) i →
                ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
                  metricPair (G (p, y)) (fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z' => F_N (p, z')) c w)) u =
                    μ * skyKod (Cf p).phi (Cf p).alpha (Cf p).Q y u a b z i)) ∧
      (∀ p ∈ h4ConjParamV1 ⁻¹' Metric.ball p₀ δ_0, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
            (‖hitBase c w‖ < r_e ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) ∧
            hitBase c w = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1 ∧
            AtlasSame (Cf p).O (Cf p).phi (H_B p c w) ((Cf p).Q 0 ab1 ab2 z)) := by
    rw [hpre_ball δ_0]
    by_cases hreal : p₀bar = p₀
    · simp only [H_B, τH_B, hreal, ↓reduceIte]
      exact ⟨hH_A_pkg.1, hH_A_pkg.2.1, hH_A_pkg.2.2.1, hH_A_pkg.2.2.2.2.1, hH_A_pkg.2.2.2.2.2⟩
    · simp only [H_B, τH_B, hreal, ↓reduceIte]
      have hsub2 : Metric.ball p₀bar δ_0 ⊆ Metric.ball p₀bar δ_2 := by
        simpa [hreal] using hball0bar_subB
      refine ⟨fun p hp c w hw => hH2_an p (hsub2 hp) c w ⟨lt_of_lt_of_le hw.1 (hre_le2 hreal), hw.2.1, hw.2.2⟩,
        fun p hp c w hw => hH2_tor p (hsub2 hp) c w ⟨lt_of_lt_of_le hw.1 (hre_le2 hreal), hw.2.1, hw.2.2⟩,
        fun p hp c d w w' hw hw' => hH2_hit p (hsub2 hp) c d w w'
          ⟨lt_of_lt_of_le hw.1 (hre_le2 hreal), hw.2.1, hw.2.2⟩ ⟨lt_of_lt_of_le hw'.1 (hre_le2 hreal), hw'.2.1, hw'.2.2⟩,
        fun p hp => ?_, fun p hp ab1 ab2 z => ?_⟩
      · obtain ⟨rl, hrl_pos, _, hrl⟩ := hH2_loc p (hsub2 hp)
        exact ⟨min rl r_e, lt_min hrl_pos hre_pos, min_le_right _ _, fun c w hw =>
          hrl c w ⟨lt_of_lt_of_le hw.1 (min_le_left _ _), hw.2.1, hw.2.2⟩⟩
      · obtain ⟨c, w, _, hhb, h3, h4, hsame⟩ := hH2_cov p (hsub2 hp) ab1 ab2 z
        exact ⟨c, w, ⟨by rw [hhb, norm_zero]; exact hre_pos, by linarith, by linarith⟩, hhb, h3, h4, hsame⟩
  -- Build forward J_aff_orig on ball p₀ δ_0
  obtain ⟨J_aff_orig, hJ1_pt, hJ1_an⟩ :=
    hDir Ω_cov (Metric.ball p₀ δ_0) L O r_G ρ_N r_N Tm_N r_e r_v G gN F_N φ_exp ψ_exp γ_N H_1 H_B τH_1 τH_B
      hΩ_open Metric.isOpen_ball hball0_subΩ (by rw [hpre_ball]; exact hball0bar_subΩ)
      hIndOp (fun p hp => hL_conj p (hball0_subΩ hp))
      hrG_pos hρN_pos hrN_pos h3rN hrN_lt hre_pos hre_lt h20re hrv_pos hrv_le_re
      hgN_an hφ_an hψ_an hφ_maps hPt_dir hH_A_pkg hH_B_pkg
  -- Build partner J_aff_orig_bar on ball p₀bar δ_0 (equal to J_aff_orig when p₀bar = p₀!)
  have hJ2_exists : ∃ J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι,
      (p₀bar = p₀ → J_aff_orig_bar = J_aff_orig) ∧
      (∀ p ∈ Metric.ball p₀bar δ_0,
        (J_aff_orig_bar p).base = (fun x => conjBaseMap (fun y => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x))) ∧
        IsCalibratedAffineComparison (Cf p) (conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))) (J_aff_orig_bar p)) ∧
      (∀ p ∈ Metric.ball p₀bar δ_0, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
        (‖hitBase c w‖ < r_v ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) →
        let H_A_c := conjAtlasPt (H_1 (h4ConjParamV1 p) c.swap (h4LorentzRayInvV1 w))
        ∀ i j : ι, AtlasInChart (Cf p).O (H_B p c w) i →
          AtlasInChart (conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))).O H_A_c j →
          let y₀ := atlasCoord (Cf p).phi (H_B p c w) i
          (∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p, y₀),
            q.2 ∈ (J_aff_orig_bar q.1).Vsrc i ∧
            AtlasInChart (conjCalibratedAffineTuple (Cf (h4ConjParamV1 q.1))).O ((J_aff_orig_bar q.1).f (i, q.2)) j) ∧
          AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt =>
            atlasCoord (conjCalibratedAffineTuple (Cf (h4ConjParamV1 q.1))).phi ((J_aff_orig_bar q.1).f (i, q.2)) j) (p, y₀) ∧
          AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (J_aff_orig_bar q.1).unit i j q.2) (p, y₀) ∧
          AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (J_aff_orig_bar q.1).shift i j q.2) (p, y₀)) := by
    by_cases hreal : p₀bar = p₀
    · refine ⟨J_aff_orig, fun _ => rfl, ?_, ?_⟩
      · simpa [hreal] using hJ1_pt
      · simpa [hreal, H_B] using hJ1_an
    · have hpre_bar : h4ConjParamV1 ⁻¹' Metric.ball p₀bar δ_0 = Metric.ball p₀ δ_0 := by
        ext p; simp only [Set.mem_preimage, Metric.mem_ball]
        change dist (h4ConjParamV1 p) (h4ConjParamV1 p₀) < δ_0 ↔ dist p p₀ < δ_0
        rw [s31b2b1b_conjParam_dist]
      have hsub2 : Metric.ball p₀bar δ_0 ⊆ Metric.ball p₀bar δ_2 := by simpa [hreal] using hball0bar_subB
      have hrv_le2 : r_v ≤ r_v2 := by dsimp only [r_v]; simp only [hreal, ↓reduceIte]; exact min_le_right _ _
      have hHB_rad : ∀ p ∈ Metric.ball p₀bar δ_0, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
          (‖hitBase c w‖ < r_v ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) →
          (‖hitBase d w'‖ < r_v ∧ ‖w' 3‖ < 5 / 4 ∧ ‖w' 4‖ < 5 / 4) →
          (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
            (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ) →
          ∃ w_path : ℂ → (Fin 5 → ℂ),
            AnalyticOnNhd ℂ w_path (Metric.closedBall (0 : ℂ) 1) ∧ w_path 1 = w' ∧
            ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
              (‖hitBase d (w_path t)‖ < r_e ∧ ‖w_path t 3‖ < 3 / 2 ∧ ‖w_path t 4‖ < 3 / 2) ∧
              ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
                (hitBase c (![t * w 0, t * w 1, t * w 2, w 3, w 4]))
                (canonDir (fun x => F_N (p, x)) c (![t * w 0, t * w 1, t * w 2, w 3, w 4])) d (w_path t) s τ := by
        intro p hp c d w w' hw hw' hh
        obtain ⟨wp, han, hone, hsp⟩ := hrad2 p (hsub2 hp) c d w w'
          ⟨lt_of_lt_of_le hw.1 hrv_le2, hw.2.1, hw.2.2⟩ ⟨lt_of_lt_of_le hw'.1 hrv_le2, hw'.2.1, hw'.2.2⟩ hh
        exact ⟨wp, han, hone, fun t ht => ⟨⟨lt_of_lt_of_le (hsp t ht).1.1 (min_le_right _ _),
          (hsp t ht).1.2.1, (hsp t ht).1.2.2⟩, (hsp t ht).2⟩⟩
      obtain ⟨J2, hJ2_pt, hJ2_an⟩ :=
        hDir Ω_cov (Metric.ball p₀bar δ_0) L O r_G ρ_N r_N Tm_N r_e r_v G gN F_N φ_exp ψ_exp γ_N H_B H_1 τH_B τH_1
          hΩ_open Metric.isOpen_ball hball0bar_subΩ (by rw [hpre_bar]; exact hball0_subΩ)
          hIndOp (fun p hp => hL_conj p (hball0bar_subΩ hp))
          hrG_pos hρN_pos hrN_pos h3rN hrN_lt hre_pos hre_lt h20re hrv_pos hrv_le_re
          hgN_an hφ_an hψ_an hφ_maps hPt_dir
          ⟨fun p hp => hH_B_pkg.1 p (by rw [hpre_ball]; exact hp),
           fun p hp => hH_B_pkg.2.1 p (by rw [hpre_ball]; exact hp),
           fun p hp => hH_B_pkg.2.2.1 p (by rw [hpre_ball]; exact hp), hHB_rad,
           fun p hp => hH_B_pkg.2.2.2.1 p (by rw [hpre_ball]; exact hp),
           fun p hp => hH_B_pkg.2.2.2.2 p (by rw [hpre_ball]; exact hp)⟩
          ⟨fun p hp => hH_A_pkg.1 p (by rw [← hpre_bar]; exact hp),
           fun p hp => hH_A_pkg.2.1 p (by rw [← hpre_bar]; exact hp),
           fun p hp => hH_A_pkg.2.2.1 p (by rw [← hpre_bar]; exact hp),
           fun p hp => hH_A_pkg.2.2.2.2.1 p (by rw [← hpre_bar]; exact hp),
           fun p hp => hH_A_pkg.2.2.2.2.2 p (by rw [← hpre_bar]; exact hp)⟩
      exact ⟨J2, fun hc => absurd hc hreal, hJ2_pt, hJ2_an⟩
  obtain ⟨J_aff_orig_bar, hJbar_real, hJ2_pt, hJ2_an⟩ := hJ2_exists
  -- Base analyticity & sky-covering finite cells on both sides
  obtain ⟨hBase_an, hBase_inv⟩ := s31b2b1b_base_analytic_and_inv hOsg hΩ_open hΩ_sym hρN_pos hφ_an hψ_an
    (fun p hp => let h := hPt p hp; ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩)
  obtain ⟨δ_b1, ρ_b1, hδb1_pos, hρb1_pos, _, _, hBase1_an⟩ := hBase_an p₀ hp₀
  obtain ⟨δ_b2, ρ_b2, hδb2_pos, hρb2_pos, _, _, hBase2_an⟩ := hBase_an p₀bar hp₀bar
  have hObj_all : ∀ p ∈ Ω_cov, IsCalibratedAffineObject (L p.1 p.2) (Cf p) :=
    fun p hp => (hIndOp p hp).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcv : ∀ v : P9Pt, conjVec (conjVec v) = v := fun v => by funext r; simp [conjVec]
  have hA0b1 : IsHoloAtlas 5 (conjCalibratedAffineTuple (Cf p₀bar)).U (conjCalibratedAffineTuple (Cf p₀bar)).O
      (conjCalibratedAffineTuple (Cf p₀bar)).phi :=
    (h57.2.2.2.2.1 _ _ (Cf p₀bar) (hObj_all p₀bar hp₀bar)).1.1
  have hA0b2 : IsHoloAtlas 5 (conjCalibratedAffineTuple (Cf p₀)).U (conjCalibratedAffineTuple (Cf p₀)).O
      (conjCalibratedAffineTuple (Cf p₀)).phi :=
    (h57.2.2.2.2.1 _ _ (Cf p₀) (hObj_all p₀ hp₀)).1.1
  obtain ⟨δ_c1, n_c1, src1, tgt1, cell1, hδc1_pos, hδc1_le, hcell1_open, hcell1_cov, hcell1_an⟩ :=
    s31b2b1b_sky_cells hΩ_sub_B hRelSky hrG_pos hΩrG_sub hδ0_pos hball0_subΩ hA0b1
      (fun c w hw => (hH_A_pkg.1 p₀ (Metric.mem_ball_self hδ0_pos) c w
        ⟨lt_of_lt_of_le hw.1 hrv_le_re, by linarith [hw.2.1], by linarith [hw.2.2]⟩).1)
      (fun ab1 ab2 z => by
        obtain ⟨c, w, _, hhb, h3, h4, hs⟩ := hH_A_pkg.2.2.2.2.2 p₀ (Metric.mem_ball_self hδ0_pos) ab1 ab2 z
        exact ⟨c, w, ⟨by rw [hhb, norm_zero]; exact hrv_pos, by linarith, by linarith⟩, hs⟩)
      (fun c w hw => by
        have h1 := (hH_B_pkg.1 p₀bar (by rw [hpre_ball]; exact Metric.mem_ball_self hδ0_pos) c.swap (h4LorentzRayInvV1 w)
          ⟨by rw [show ‖hitBase c.swap (h4LorentzRayInvV1 w)‖ = ‖hitBase c w‖ by
                have heq : hitBase c.swap (h4LorentzRayInvV1 w) = LorentzWavePair.sigma (hitBase c w) := by
                  funext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
                  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
                    simp [hitBase, h4LorentzRayInvV1, LorentzWavePair.sigma, p1Hat, p1Other]
                rw [heq, s31b2b1b_sigma_norm]]
              exact lt_of_lt_of_le hw.1 hrv_le_re,
           by simpa [h4LorentzRayInvV1] using lt_trans hw.2.2 (by norm_num : (5 / 4 : ℝ) < 3 / 2),
           by simpa [h4LorentzRayInvV1] using lt_trans hw.2.1 (by norm_num : (5 / 4 : ℝ) < 3 / 2)⟩).1
        simpa [conjCalibratedAffineTuple, conjAtlasSets, conjAtlasPt, Set.mem_preimage, hcv] using h1)
      (fun c w hw => hJ1_an p₀ (Metric.mem_ball_self hδ0_pos) c w hw)
  obtain ⟨δ_c2, n_c2, src2, tgt2, cell2, hδc2_pos, hδc2_le, hcell2_open, hcell2_cov, hcell2_an⟩ :=
    s31b2b1b_sky_cells hΩ_sub_B hRelSky hrG_pos hΩrG_sub hδ0_pos hball0bar_subΩ
      (by simpa [p₀bar, s31b2b1b_conjParam_invol] using hA0b2)
      (fun c w hw => (hH_B_pkg.1 p₀bar (by rw [hpre_ball]; exact Metric.mem_ball_self hδ0_pos) c w
        ⟨lt_of_lt_of_le hw.1 hrv_le_re, by linarith [hw.2.1], by linarith [hw.2.2]⟩).1)
      (fun ab1 ab2 z => by
        obtain ⟨c, w, _, hhb, h3, h4, hs⟩ := hH_B_pkg.2.2.2.2 p₀bar (by rw [hpre_ball]; exact Metric.mem_ball_self hδ0_pos) ab1 ab2 z
        exact ⟨c, w, ⟨by rw [hhb, norm_zero]; exact hrv_pos, by linarith, by linarith⟩, hs⟩)
      (fun c w hw => by
        have h1 := (hH_A_pkg.1 p₀ (Metric.mem_ball_self hδ0_pos) c.swap (h4LorentzRayInvV1 w)
          ⟨by rw [show ‖hitBase c.swap (h4LorentzRayInvV1 w)‖ = ‖hitBase c w‖ by
                have heq : hitBase c.swap (h4LorentzRayInvV1 w) = LorentzWavePair.sigma (hitBase c w) := by
                  funext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
                  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
                    simp [hitBase, h4LorentzRayInvV1, LorentzWavePair.sigma, p1Hat, p1Other]
                rw [heq, s31b2b1b_sigma_norm]]
              exact lt_of_lt_of_le hw.1 hrv_le_re,
           by simpa [h4LorentzRayInvV1] using lt_trans hw.2.2 (by norm_num : (5 / 4 : ℝ) < 3 / 2),
           by simpa [h4LorentzRayInvV1] using lt_trans hw.2.1 (by norm_num : (5 / 4 : ℝ) < 3 / 2)⟩).1
        simpa [p₀bar, s31b2b1b_conjParam_invol, conjCalibratedAffineTuple, conjAtlasSets, conjAtlasPt,
          Set.mem_preimage, hcv] using h1)
      (fun c w hw => hJ2_an p₀bar (Metric.mem_ball_self hδ0_pos) c w hw)
  -- Final paired chart radius
  let δ_fin : ℝ := min (min δ_0 (min δ_b1 δ_b2)) (min δ_c1 δ_c2)
  let ρ_base : ℝ := min ρ_b1 ρ_b2
  have hδfin_pos : 0 < δ_fin := lt_min (lt_min hδ0_pos (lt_min hδb1_pos hδb2_pos)) (lt_min hδc1_pos hδc2_pos)
  have hρbase_pos : 0 < ρ_base := lt_min hρb1_pos hρb2_pos
  have hδfin_le0 : δ_fin ≤ δ_0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδfin_leb1 : δ_fin ≤ δ_b1 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδfin_leb2 : δ_fin ≤ δ_b2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδfin_lec1 : δ_fin ≤ δ_c1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδfin_lec2 : δ_fin ≤ δ_c2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hPaired_side : ∀ (q₀ : H1PassiveParameterV1 k) (J_a J_b : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
      (n_c : ℕ) (src tgt : Fin n_c → ι) (cell : Fin n_c → Set P9Pt),
      Metric.ball q₀ δ_fin ⊆ Ω_cov →
      (∀ p ∈ Metric.ball q₀ δ_fin,
        (J_a p).base = (fun x => conjBaseMap (fun y => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x))) ∧
        IsCalibratedAffineComparison (Cf p) (conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))) (J_a p)) →
      (∀ p ∈ Metric.ball q₀ δ_fin,
        let pbar := h4ConjParamV1 p
        (J_b pbar).base = (fun x => conjBaseMap (fun y => φ_exp (p, y)) (ψ_exp (pbar, x))) ∧
        IsCalibratedAffineComparison (Cf pbar) (conjCalibratedAffineTuple (Cf p)) (J_b pbar)) →
      AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × MPt => (J_a z.1).base z.2)
        (Metric.ball q₀ δ_fin ×ˢ Metric.ball (0 : MPt) ρ_base) →
      (∀ a, IsOpen (cell a)) →
      (∀ p ∈ Metric.ball q₀ δ_fin, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : Fin n_c,
        AtlasInChart (Cf p).O ((Cf p).Q 0 ab1 ab2 z) (src a) ∧
        atlasCoord (Cf p).phi ((Cf p).Q 0 ab1 ab2 z) (src a) ∈ cell a) →
      (∀ a,
        let CfBar := fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
        (∀ p ∈ Metric.ball q₀ δ_fin, ∀ y ∈ cell a,
          y ∈ (J_a p).Vsrc (src a) ∧ AtlasInChart (CfBar p).O ((J_a p).f (src a, y)) (tgt a)) ∧
        AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × P9Pt =>
          atlasCoord (CfBar z.1).phi ((J_a z.1).f (src a, z.2)) (tgt a)) (Metric.ball q₀ δ_fin ×ˢ cell a) ∧
        AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × P9Pt => (J_a z.1).unit (src a) (tgt a) z.2)
          (Metric.ball q₀ δ_fin ×ˢ cell a) ∧
        AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × P9Pt => (J_a z.1).shift (src a) (tgt a) z.2)
          (Metric.ball q₀ δ_fin ×ˢ cell a)) →
      IsPairedCalibratedAffineRealFamilyV1 O (Metric.ball q₀ δ_fin) ρ_base J_a J_b := by
    intro q₀ J_a J_b n_c src tgt cell hsubΩ hJa hJb hBa hco hcc hca
    refine ⟨Metric.isOpen_ball, hρbase_pos, hBa, fun p hp => ?_, n_c, src, tgt, cell, hco, hcc, hca⟩
    set pbar := h4ConjParamV1 p
    have hpΩ : p ∈ Ω_cov := hsubΩ hp
    have hpbarΩ : pbar ∈ Ω_cov := hΩ_sym p hpΩ
    have hJa_p := hJa p hp
    have hJb_p := hJb p hp
    have hJrev_comp : IsCalibratedAffineComparison (conjCalibratedAffineTuple (Cf pbar)) (Cf p)
        (conjCalibratedAffineHom (J_b pbar)) := by
      have h := h57.2.2.2.2.2.2.1 _ _ (Cf pbar) (conjCalibratedAffineTuple (Cf p)) (J_b pbar) hJb_p.2
      rwa [h57.2.2.1 _ (Cf p)] at h
    have hbinv := hBase_inv p hpΩ
    have hinv1 : (fun x : MPt => (conjCalibratedAffineHom (J_b pbar)).base ((J_a p).base x)) =ᶠ[𝓝 (0 : MPt)] id := by
      dsimp only [conjCalibratedAffineHom, pbar]; rw [hJa_p.1, hJb_p.1]; exact hbinv.1
    have hinv2 : (fun y : MPt => (J_a p).base ((conjCalibratedAffineHom (J_b pbar)).base y)) =ᶠ[𝓝 (0 : MPt)] id := by
      dsimp only [conjCalibratedAffineHom, pbar]; rw [hJa_p.1, hJb_p.1]; exact hbinv.2
    have hObjBar : IsCalibratedAffineObject (L p.1 p.2) (conjCalibratedAffineTuple (Cf pbar)) := by
      have h := h57.2.2.2.2.1 (L pbar.1 pbar.2) _ (Cf pbar) (hObj_all pbar hpbarΩ)
      rwa [hL_conj p hpΩ, star_star] at h
    have hRecBar : CalibratedAffineRecovers (conjCalibratedAffineTuple (Cf pbar)) (conjMetric (fun x => G (pbar, x))) :=
      h57.2.2.2.2.2.1 _ (Cf pbar) (fun x => G (pbar, x)) (hPt pbar hpbarΩ).1
    have hGerm := s31b2b1b_comp_inv_germEq h57rec (Cf p) (conjCalibratedAffineTuple (Cf pbar))
      (fun x => G (p, x)) (conjMetric (fun x => G (pbar, x)))
      (hObj_all p hpΩ) hObjBar (hPt p hpΩ).1 hRecBar (J_a p) (conjCalibratedAffineHom (J_b pbar))
      hJa_p.2 hJrev_comp hinv1
    rcases hJa_p with ⟨_, hJa_comp⟩
    refine ⟨hJa_comp, hJrev_comp, hinv1, hinv2, hGerm, fun hpbar_eq hJ_eq => ?_⟩
    have hpbar_eq' : h4ConjParamV1 p = p := hpbar_eq
    exact ⟨by rwa [hpbar_eq'] at hJa_comp, by rwa [hpbar_eq, hJ_eq] at hJrev_comp,
      by rwa [hpbar_eq, hJ_eq] at hinv1, by rwa [hpbar_eq, hJ_eq] at hinv2⟩
  refine ⟨Metric.ball p₀ δ_fin, ρ_base, J_aff_orig, J_aff_orig_bar,
    Metric.isOpen_ball, Metric.mem_ball_self hδfin_pos, (Metric.ball_subset_ball hδfin_le0).trans hball0_subΩ,
    fun hreal => ⟨by rw [hpre_ball, hreal], hJbar_real hreal⟩,
    fun hne => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpre_ball, Set.disjoint_iff]
    rintro p ⟨hp1, hp2⟩
    have hd1 : dist p p₀ < dist p₀ p₀bar / 3 :=
      lt_of_lt_of_le (Metric.mem_ball.mp hp1)
        (le_trans hδfin_le0 (by dsimp only [δ_0]; simp only [hne, ↓reduceIte]; exact min_le_right _ _))
    have hd2 : dist p p₀bar < dist p₀ p₀bar / 3 :=
      lt_of_lt_of_le (Metric.mem_ball.mp hp2)
        (le_trans hδfin_le0 (by dsimp only [δ_0]; simp only [hne, ↓reduceIte]; exact min_le_right _ _))
    have htri := dist_triangle_left p₀ p₀bar p
    linarith [dist_pos.mpr (Ne.symm hne)]
  · refine hPaired_side p₀ J_aff_orig J_aff_orig_bar n_c1 src1 tgt1 cell1
      ((Metric.ball_subset_ball hδfin_le0).trans hball0_subΩ)
      (fun p hp => hJ1_pt p (Metric.ball_subset_ball hδfin_le0 hp))
      (fun p hp => by
        have hpb : h4ConjParamV1 p ∈ Metric.ball p₀bar δ_0 := by
          rw [← hpre_ball, Set.mem_preimage, s31b2b1b_conjParam_invol]
          exact Metric.ball_subset_ball hδfin_le0 hp
        simpa [s31b2b1b_conjParam_invol] using hJ2_pt (h4ConjParamV1 p) hpb)
      (fun z hz => (hBase1_an z ⟨Metric.ball_subset_ball hδfin_leb1 hz.1,
        Metric.ball_subset_ball (min_le_left _ _) hz.2⟩).congr
        (Filter.eventually_of_mem ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hz) fun q hq => by
          dsimp only; rw [(hJ1_pt q.1 (Metric.ball_subset_ball hδfin_le0 hq.1)).1]))
      hcell1_open (fun p hp => hcell1_cov p (Metric.ball_subset_ball hδfin_lec1 hp))
      (fun a => ⟨fun p hp y hy => (hcell1_an a).1 p (Metric.ball_subset_ball hδfin_lec1 hp) y hy,
        (hcell1_an a).2.1.mono (Set.prod_mono (Metric.ball_subset_ball hδfin_lec1) Subset.rfl),
        (hcell1_an a).2.2.1.mono (Set.prod_mono (Metric.ball_subset_ball hδfin_lec1) Subset.rfl),
        (hcell1_an a).2.2.2.mono (Set.prod_mono (Metric.ball_subset_ball hδfin_lec1) Subset.rfl)⟩)
  · rw [hpre_ball]
    refine hPaired_side p₀bar J_aff_orig_bar J_aff_orig n_c2 src2 tgt2 cell2
      ((Metric.ball_subset_ball hδfin_le0).trans hball0bar_subΩ)
      (fun p hp => hJ2_pt p (Metric.ball_subset_ball hδfin_le0 hp))
      (fun p hp => by
        have hpb : h4ConjParamV1 p ∈ Metric.ball p₀ δ_0 := by
          have := Metric.ball_subset_ball hδfin_le0 hp
          rwa [← hpre_ball] at this
        simpa [s31b2b1b_conjParam_invol] using hJ1_pt (h4ConjParamV1 p) hpb)
      (fun z hz => (hBase2_an z ⟨Metric.ball_subset_ball hδfin_leb2 hz.1,
        Metric.ball_subset_ball (min_le_right _ _) hz.2⟩).congr
        (Filter.eventually_of_mem ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hz) fun q hq => by
          dsimp only; rw [(hJ2_pt q.1 (Metric.ball_subset_ball hδfin_le0 hq.1)).1]))
      hcell2_open (fun p hp => hcell2_cov p (Metric.ball_subset_ball hδfin_lec2 hp))
      (fun a => ⟨fun p hp y hy => (hcell2_an a).1 p (Metric.ball_subset_ball hδfin_lec2 hp) y hy,
        (hcell2_an a).2.1.mono (Set.prod_mono (Metric.ball_subset_ball hδfin_lec2) Subset.rfl),
        (hcell2_an a).2.2.1.mono (Set.prod_mono (Metric.ball_subset_ball hδfin_lec2) Subset.rfl),
        (hcell2_an a).2.2.2.mono (Set.prod_mono (Metric.ball_subset_ball hδfin_lec2) Subset.rfl)⟩)
  · intro p hp; exact Filter.EventuallyEq.of_eq (hJ1_pt p (Metric.ball_subset_ball hδfin_le0 hp)).1
  · intro p hp; rw [hpre_ball] at hp; exact Filter.EventuallyEq.of_eq (hJ2_pt p (Metric.ball_subset_ball hδfin_le0 hp)).1

end ProjectiveTwistorEinsteinGerms.Cards

end

