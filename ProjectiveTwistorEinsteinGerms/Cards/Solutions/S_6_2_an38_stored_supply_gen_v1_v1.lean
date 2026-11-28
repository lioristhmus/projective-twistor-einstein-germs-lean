module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an38_stored_supply_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an30_chart_supply_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_moser_overlap_atlas_same
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith

/-!
# Proof card: stored supply on `an11Domains` with quantitative nearness (Section 6.2, AN38)

Proves `T_6_2_an38_stored_supply_v2` (`AN38StoredSupplyOnM an11Domains`) from
`T_6_2_an30_chart_supply_v2`, `T_4_2_sky_branch`, `T_4_2_sky_glue`, `T_4_2_hit_estimates`, and
`T_6_2_moser_overlap_atlas_same`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1247, L1249–1277.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology BigOperators

/-! ### Domain and Moser-field helpers -/

private theorem an38s_launchTube_isOpen (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem an38s_launchPhysicalTube_isOpen (δ R : ℝ) : IsOpen (launchPhysicalTube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem an38s_launchOverlapCore_isOpen (δ R η : ℝ) (i j : K5Chart) :
    IsOpen (launchOverlapCore δ R η i j) := by
  have h2 : IsOpen {x : P9Pt | i.2 ≠ j.2 → η < ‖x 2‖} := by
    by_cases h : i.2 = j.2
    · simp [h]
    · simpa [h] using isOpen_lt continuous_const (continuous_apply (2 : Fin 5)).norm
  have h4 : IsOpen {x : P9Pt | i.1 ≠ j.1 → η < ‖x 4‖} := by
    by_cases h : i.1 = j.1
    · simp [h]
    · simpa [h] using isOpen_lt continuous_const (continuous_apply (4 : Fin 5)).norm
  show IsOpen (k5Tube δ R ∩ ({x : P9Pt | i.2 ≠ j.2 → η < ‖x 2‖} ∩
    {x : P9Pt | i.1 ≠ j.1 → η < ‖x 4‖}))
  exact (an38s_launchTube_isOpen δ R).inter (h2.inter h4)

private theorem an38s_launchCompactModelSky_mem_tube {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {z : P9Pt} (hz : CompactModelSky z) : z ∈ k5Tube δ R := by
  obtain ⟨⟨h0, h1, h3⟩, h2, h4⟩ := hz
  refine ⟨?_, ?_, ?_, h2.trans_lt hR, h4.trans_lt hR⟩
  · rw [h0, norm_zero]
    exact hδ
  · rw [h1, norm_zero]
    exact hδ
  · rw [h3, norm_zero]
    exact hδ

private theorem an38s_launchTransition_two {i j : K5Chart} (h : i.2 ≠ j.2) (z : P9Pt) :
    k5Transition i j z 2 = (z 2)⁻¹ := by
  by_cases h1 : i.1 = j.1 <;> simp [k5Transition, k5FlipKappa, k5FlipPi, h, h1]

private theorem an38s_launchTransition_four {i j : K5Chart} (h : i.1 ≠ j.1) (z : P9Pt) :
    k5Transition i j z 4 = (z 4)⁻¹ := by
  by_cases h2 : i.2 = j.2 <;> simp [k5Transition, k5FlipKappa, k5FlipPi, h, h2]

private theorem an38s_launchOneLeNorm {w : ℂ} (hw : w ≠ 0) (h : ‖w⁻¹‖ ≤ 1) : 1 ≤ ‖w‖ := by
  rw [norm_inv] at h
  exact (inv_le_one₀ (norm_pos_iff.mpr hw)).mp h

private theorem an38s_launchCompactOverlap_mem {δ R η : ℝ} (hδ : 0 < δ) (hR : 1 < R) (hη : η < 1)
    {i j : K5Chart} {z : P9Pt} (hz : CompactModelSkyOverlap i j z) :
    z ∈ launchOverlapCore δ R η i j := by
  obtain ⟨hsky, ⟨o4, o2⟩, htr⟩ := hz
  refine ⟨an38s_launchCompactModelSky_mem_tube hδ hR hsky, fun h => ?_, fun h => ?_⟩
  · have hle : ‖(z 2)⁻¹‖ ≤ 1 := by
      rw [← an38s_launchTransition_two h z]
      exact htr.2.1
    exact hη.trans_le (an38s_launchOneLeNorm (o2 h) hle)
  · have hle : ‖(z 4)⁻¹‖ ≤ 1 := by
      rw [← an38s_launchTransition_four h z]
      exact htr.2.2
    exact hη.trans_le (an38s_launchOneLeNorm (o4 h) hle)

private theorem an38s_an11DomainCore_isOpen (δ Rd r rg a δ₁ R₁ η : ℝ) (s : StoredRayComponent) :
    IsOpen (an11DomainCore δ Rd r rg a δ₁ R₁ η s) := by
  cases s with
  | moser i inv q =>
    cases inv
    · exact an38s_launchTube_isOpen δ Rd
    · exact an38s_launchPhysicalTube_isOpen δ₁ R₁
  | moserMultiplier i inv => exact an38s_launchTube_isOpen δ Rd
  | contact i j q => exact an38s_launchOverlapCore_isOpen δ Rd η i j
  | multiplier i j inv => exact an38s_launchOverlapCore_isOpen δ Rd η i j
  | graph i => exact isOpen_ball.prod isOpen_ball
  | graphBeforeEvaluation i => exact isOpen_ball.prod isOpen_ball
  | graphDirectionInverse i q => exact isOpen_ball.prod isOpen_ball
  | evaluation inv q => exact isOpen_ball
  | density inv => exact isOpen_ball
  | cauchy i q => exact an38s_launchTube_isOpen δ Rd
  | hit i j q => exact an38s_launchOverlapCore_isOpen δ Rd η i j
  | hitTime i j => exact an38s_launchOverlapCore_isOpen δ Rd η i j
  | optical i j inv b c => exact an38s_launchOverlapCore_isOpen δ Rd η i j
  | affine i j q => exact (an38s_launchOverlapCore_isOpen δ Rd η i j).prod isOpen_ball

private theorem an38s_an11Domains_hasCommonSkyBuffer {δ Rd r rg a δ₁ R₁ η m : ℝ}
    (hδ : 0 < δ) (hRd : 1 < Rd) (hr : 0 < r) (hrg : r ≤ rg) (ha : 0 < a) (hm : 0 < m) :
    HasCommonSkyBuffer (an11Domains δ Rd r rg a δ₁ R₁ η m) := by
  refine ⟨hr, hRd, ha, fun _ => an38s_launchTube_isOpen δ Rd, ⟨δ, hδ, fun _ _ h => h⟩,
    fun _ _ _ h => h, fun _ _ _ h => h, ?_, ⟨m, hm, fun s => ⟨isOpen_thickening,
      an38s_an11DomainCore_isOpen δ Rd r rg a δ₁ R₁ η s, self_subset_thickening hm _,
      fun _ hx => ball_subset_thickening hx m⟩⟩⟩
  intro x hx
  refine ⟨fun _ _ => hx, fun _ => hx, fun _ q hq => ⟨⟨hx, mem_ball_zero_iff.mpr hq⟩,
    ⟨ball_subset_ball hrg hx, mem_ball_zero_iff.mpr hq⟩,
    fun _ => ⟨hx, mem_ball_zero_iff.mpr hq⟩⟩⟩

private theorem an38s_an11Domains_storedSkyCore {δ Rd r rg a δ₁ R₁ η m : ℝ}
    (hδ : 0 < δ) (hRd : 1 < Rd) (hr : 0 < r) (hrg : r ≤ rg) (ha : 0 < a) (hδ₁ : 0 < δ₁)
    (hR₁ : 1 < R₁) (hη : η < 1) (s : StoredRayComponent) :
    StoredSkyCore s ⊆ (an11Domains δ Rd r rg a δ₁ R₁ η m).core s := by
  have center : (0 : MPt) ∈ ball (0 : MPt) r := mem_ball_self hr
  cases s with
  | moser i inv q =>
    cases inv
    · exact fun _ hz => an38s_launchCompactModelSky_mem_tube hδ hRd hz
    · rintro z ⟨h0, h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, h3.trans_lt hR₁, h4.trans_lt hR₁⟩
      · change ‖z 0‖ < δ₁
        rw [h0, norm_zero]
        exact hδ₁
      · change ‖z 1‖ < δ₁
        rw [h1, norm_zero]
        exact hδ₁
      · change ‖z 2‖ < δ₁
        rw [h2, norm_zero]
        exact hδ₁
  | moserMultiplier i inv => exact fun _ hz => an38s_launchCompactModelSky_mem_tube hδ hRd hz
  | contact i j q => exact fun _ hz => an38s_launchCompactOverlap_mem hδ hRd hη hz
  | multiplier i j inv => exact fun _ hz => an38s_launchCompactOverlap_mem hδ hRd hη hz
  | graph i =>
    rintro z ⟨h1, h2⟩
    exact ⟨mem_ball_zero_iff.mpr (by rw [h1, norm_zero]; exact hr),
      mem_ball_zero_iff.mpr (h2.trans_lt hRd)⟩
  | graphBeforeEvaluation i =>
    rintro z ⟨h1, h2⟩
    exact ⟨mem_ball_zero_iff.mpr (by rw [h1, norm_zero]; exact hr.trans_le hrg),
      mem_ball_zero_iff.mpr (h2.trans_lt hRd)⟩
  | graphDirectionInverse i q =>
    rintro z ⟨h1, h2⟩
    exact ⟨mem_ball_zero_iff.mpr (by rw [h1, norm_zero]; exact hr),
      mem_ball_zero_iff.mpr (h2.trans_lt hRd)⟩
  | evaluation inv q =>
    intro z hz
    change z = 0 at hz
    subst hz
    exact center
  | density inv =>
    intro z hz
    change z = 0 at hz
    subst hz
    exact center
  | cauchy i q => exact fun _ hz => an38s_launchCompactModelSky_mem_tube hδ hRd hz
  | hit i j q => exact fun _ hz => an38s_launchCompactOverlap_mem hδ hRd hη hz
  | hitTime i j => exact fun _ hz => an38s_launchCompactOverlap_mem hδ hRd hη hz
  | optical i j inv b c => exact fun _ hz => an38s_launchCompactOverlap_mem hδ hRd hη hz
  | affine i j q =>
    rintro z ⟨h1, h2⟩
    exact ⟨an38s_launchCompactOverlap_mem hδ hRd hη h1,
      mem_ball_zero_iff.mpr (by rw [h2, norm_zero]; exact ha)⟩

private theorem an38s_an11Domains_modelSkyIn_chart {δ Rd r rg a δ₁ R₁ η m : ℝ} (hδ : 0 < δ)
    (i : K5Chart) (z : P9Pt) (hz : ModelSkyIn (an11Domains δ Rd r rg a δ₁ R₁ η m) z) :
    z ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).chart i := by
  obtain ⟨⟨z0, z1, z3⟩, h2, h4⟩ := hz
  change ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ ‖z 3‖ < δ ∧ ‖z 2‖ < Rd ∧ ‖z 4‖ < Rd
  rw [z0, z1, z3, norm_zero]
  exact ⟨hδ, hδ, hδ, h2, h4⟩

private theorem an38s_launchMoserFields_forward {E : Type}
    (M J : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E)
    (i : K5Chart) (z : P9Pt) :
    storedMoser (launchMoserFields M J μ φ₀ rest p) i false z = M i (p, z) := by
  funext q
  rfl

private theorem an38s_launchMoserFields_inverse {E : Type}
    (M J : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E)
    (i : K5Chart) (w : P9Pt) :
    storedMoser (launchMoserFields M J μ φ₀ rest p) i true w = J i (p, w) := by
  funext q
  rfl

private theorem an38s_storedMoser_forward {E : Type}
    (M J : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E)
    (i : K5Chart) :
    storedMoser (launchMoserFields M J μ φ₀ rest p) i false = fun z => M i (p, z) :=
  funext (an38s_launchMoserFields_forward M J μ φ₀ rest p i)

private theorem an38s_moserInputs_flat {E : Type}
    (M J : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E)
    {δ Rd r rg a δ₁ R₁ η m nR dR : ℝ} (hn : 0 < nR) (hdR : Rd ≤ dR)
    (marked : ∀ i, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
      M i (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun y => M i (p, y)) z = fderiv ℂ generationFlatToPhysical z) :
    ∀ i, ∀ z ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).chart i,
      ModelSkyIn (an11Domains δ Rd r rg a δ₁ R₁ η m) z →
      storedMoser (launchMoserFields M J μ φ₀ rest p) i false z = generationFlatToPhysical z ∧
      fderiv ℂ (storedMoser (launchMoserFields M J μ φ₀ rest p) i false) z =
        fderiv ℂ generationFlatToPhysical z := by
  intro i z _ hz
  obtain ⟨⟨z0, z1, z3⟩, z2, z4⟩ := hz
  have mem : z ∈ k5Tube nR dR ∩ k5Sky := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, z0, z1, z3⟩
    · rw [z0, norm_zero]
      exact hn
    · rw [z1, norm_zero]
      exact hn
    · rw [z3, norm_zero]
      exact hn
    · exact z2.trans_le hdR
    · exact z4.trans_le hdR
  rw [an38s_storedMoser_forward]
  exact marked i z mem

private theorem an38s_reassoc_analyticAt {k : ℕ} {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (v : GenerationParam k × ℂ × X) :
    AnalyticAt ℂ (fun v : GenerationParam k × ℂ × X => ((v.1, v.2.1), v.2.2)) v :=
  (analyticAt_fst.prod (analyticAt_fst.comp (f := Prod.snd) analyticAt_snd)).prod
    (analyticAt_snd.comp (f := Prod.snd) analyticAt_snd)

private theorem an38s_componentAnalytic {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {S : Set P9Pt} {G : (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {U : Set ((GenerationParam k × ℂ) × P9Pt)} (an : AnalyticOnNhd ℂ G U)
    (sub : ∀ p ∈ base, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ z ∈ S, ((p, ε), z) ∈ U) (q : Fin 5) :
    AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × P9Pt => G ((v.1, v.2.1), v.2.2) q)
      (base ×ˢ (closedBall (0 : ℂ) Tc ×ˢ S)) := by
  intro v hv
  have h := (an _ (sub v.1 hv.1 v.2.1 hv.2.1 v.2.2 hv.2.2)).comp
    (f := fun v : GenerationParam k × ℂ × P9Pt => ((v.1, v.2.1), v.2.2))
    (an38s_reassoc_analyticAt v)
  exact analyticAt_pi_iff.mp h q

private theorem an38s_scalarComponentAnalytic {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {S : Set P9Pt} {g : (GenerationParam k × ℂ) × P9Pt → ℂ}
    {U : Set ((GenerationParam k × ℂ) × P9Pt)} (an : AnalyticOnNhd ℂ g U)
    (sub : ∀ p ∈ base, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ z ∈ S, ((p, ε), z) ∈ U) :
    AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × P9Pt => g ((v.1, v.2.1), v.2.2))
      (base ×ˢ (closedBall (0 : ℂ) Tc ×ˢ S)) := fun v hv =>
  (an _ (sub v.1 hv.1 v.2.1 hv.2.1 v.2.2 hv.2.2)).comp
    (f := fun v : GenerationParam k × ℂ × P9Pt => ((v.1, v.2.1), v.2.2))
    (an38s_reassoc_analyticAt v)

private theorem an38s_scalarInvAnalytic {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {S : Set P9Pt} {g : (GenerationParam k × ℂ) × P9Pt → ℂ}
    {U : Set ((GenerationParam k × ℂ) × P9Pt)} (an : AnalyticOnNhd ℂ g U)
    (ne : ∀ w ∈ U, g w ≠ 0)
    (sub : ∀ p ∈ base, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ z ∈ S, ((p, ε), z) ∈ U) :
    AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × P9Pt => (g ((v.1, v.2.1), v.2.2))⁻¹)
      (base ×ˢ (closedBall (0 : ℂ) Tc ×ˢ S)) := fun v hv =>
  (an38s_scalarComponentAnalytic an sub v hv).inv
    (ne _ (sub v.1 hv.1 v.2.1 hv.2.1 v.2.2 hv.2.2))

private theorem an38s_prescribedMoser {E : Type} (P : GenerationPresentation)
    (α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)) (D : GenerationDomains)
    (M J : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ) (p : E)
    (flow field : K5Chart → ℝ → P9Pt → P9Pt)
    (hflow : ∀ i, ∀ z ∈ D.chart i, flow i 0 z = z ∧ P.toPhysical i (flow i 1 z) = M i (p, z))
    (left : ∀ i, ∀ z ∈ D.chart i, J i (p, M i (p, z)) = z)
    (contact : ∀ i, ∀ z ∈ D.chart i, μ i (p, z) ≠ 0 ∧ ∀ v : P9Pt,
      generationHilbertFrameSign i * α i (M i (p, z)) (fderiv ℂ (fun w => M i (p, w)) z v) =
        μ i (p, z) * k5AlphaCLM z v)
    (core : ∀ i, ∀ z ∈ D.chart i, ∀ s, M i (p, z) ∈ D.core (.moser i true s))
    (path : ∀ i, ∀ z ∈ D.chart i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let u := flow i t z
      let physicalForm := fun w =>
        (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp (fderiv ℂ (P.toPhysical i) w)
      let form := fun w => k5AlphaCLM w + (t : ℂ) • (physicalForm w - k5AlphaCLM w)
      P.fromPhysical i (P.toPhysical i u) = u ∧
      HasDerivAt (fun s => flow i s z) (field i t u) t ∧
      form u (field i t u) = 0 ∧
      ∀ v : P9Pt, form u v = 0 →
        formDeriv form u (field i t u) v = -(physicalForm u - k5AlphaCLM u) v) :
    IsPrescribedMoser P α D (launchMoserFields M J μ φ₀ rest p) := by
  refine ⟨flow, field, fun i z hz => ?_⟩
  obtain ⟨h0, h1⟩ := hflow i z hz
  obtain ⟨hne, hα⟩ := contact i z hz
  exact ⟨h0, h1, left i z hz, hα, mul_inv_cancel₀ hne, core i z hz, path i z hz⟩

private theorem an38s_moserLeft {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    (moser : IsPrescribedMoser P α D Y) :
    AN49MoserLeftOnCharts Y D.chart := by
  obtain ⟨_, _, hm⟩ := moser
  exact fun j v hv => (hm j v hv).2.2.1

private theorem an38s_storedInputs_withOptics {k : ℕ} {P : GenerationPresentation}
    {W : CartanGenerationWitness k} {p : GenerationParam k} {ε : ℂ} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} (opt : StoredRayTuple ℂ) (h : AN49StoredInputs P W p ε D Y) :
    AN49StoredInputs P W p ε D (an49WithOptics Y opt) :=
  h

/-! ### Physical model overlap and marked central sky helpers -/

private def an38s_rechartHitAngle (a b : Bool) (s : ℂ) : ℂ := if a = b then s else s⁻¹

private def an38s_rechartHitDirection (c d : Bool × Bool) (w : P9Pt) : ℂ × ℂ :=
  (an38s_rechartHitAngle c.1 d.1 (w 3), an38s_rechartHitAngle c.2 d.2 (w 4))

private def an38s_physicalSkyOverlapBuffer (r : ℝ) (c d : Bool × Bool) (w : P9Pt) : Prop :=
  ‖hitBase c w‖ < r / 5 ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4 ∧
  (c.1 ≠ d.1 → w 3 ≠ 0) ∧ (c.2 ≠ d.2 → w 4 ≠ 0) ∧
  ‖(an38s_rechartHitDirection c d w).1‖ < 5 / 4 ∧ ‖(an38s_rechartHitDirection c d w).2‖ < 5 / 4

private theorem an38s_sameRechartedHitAngle (a b : Bool) (s : ℂ) (unit : a ≠ b → s ≠ 0) :
    P1Same a s b (an38s_rechartHitAngle a b s) := by
  by_cases h : a = b
  · exact Or.inl ⟨h, by simp [an38s_rechartHitAngle, h]⟩
  · exact Or.inr ⟨h, unit h, by simp [an38s_rechartHitAngle, h]⟩

private theorem an38s_physicalTransitionFromSkyGluing (branch : T_4_2_sky_branch)
    (glue : T_4_2_sky_glue)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T : ℝ} (e : K5Chart ≃ Bool × Bool) (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (data : IsHitFlowData g F γ ρ R K T) (choice : IsHitTransition F γ T R e φ)
    (i j : K5Chart) (w : P9Pt) (inside : an38s_physicalSkyOverlapBuffer R (e i) (e j) w) :
    w ∈ hitOverlap F γ T R (e i) (e j) ∧
      φ i j w = (skyBranch F γ T R (hitBase (e i) w) (e j)
        (an38s_rechartHitDirection (e i) (e j) w)).1 := by
  obtain ⟨hx, h3, h4, u3, u4, d3, d4⟩ := inside
  have r := data.1
  have hr : ‖hitBase (e i) w‖ < R := by linarith
  have ht : 0 < T := by linarith [data.2.1]
  have bound := data.2.2.2.2.2.2.2.1 (e i) _ (hitDir w) hr
    (show ‖w 3‖ < 2 by linarith) (show ‖w 4‖ < 2 by linarith)
  have init := data.2.2.2.2.2.2.1.2 _ _ hr bound
  have hits : skyHits F γ T R (hitBase (e i) w) (e i) (hitDir w) w 1 0 := by
    refine ⟨⟨hr, by linarith, by linarith⟩, one_ne_zero, by simpa using ht, init.1, ?_⟩
    simpa only [one_smul, canonDir] using init.2.1
  have src := ((branch g F γ ρ R K T R T data r le_rfl data.2.1 le_rfl).1
    _ _ (hitDir w) hx h3 h4).2 w 1 0 hits
  have eqang : P1P1Same (e i).1 (e i).2 (hitDir w) (e j).1 (e j).2
      (an38s_rechartHitDirection (e i) (e j) w) :=
    ⟨an38s_sameRechartedHitAngle _ _ _ u3, an38s_sameRechartedHitAngle _ _ _ u4⟩
  have both := glue g F γ ρ R K T R T K5Chart e φ data r le_rfl data.2.1 le_rfl choice
    _ _ _ _ _ hx h3 h4 d3 d4 eqang
  simpa only [AtlasSame, Equiv.symm_apply_apply, ← src.1] using both

private theorem an38s_compactPhysicalHitAngles (P : GenerationPresentation)
    (present : IsGenerationPresentation P) (i j : K5Chart) (z : P9Pt) :
    an38s_rechartHitDirection (P.physicalChart i) (P.physicalChart j) (generationFlatToPhysical z) =
      (-(k5Transition i j z 2), -(k5Transition i j z 4)) := by
  rw [present.2.2.2.1 i, present.2.2.2.1 j]
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [an38s_rechartHitDirection, an38s_rechartHitAngle, generationFlatToPhysical,
      k5Transition, k5FlipPi, k5FlipKappa]

private theorem an38s_launchModelOrigin (c : Bool × Bool) (z : P9Pt) (hz : z ∈ k5Sky) :
    hitBase c (generationFlatToPhysical z) = 0 := by
  funext t
  obtain ⟨h₀, h₁, h₃⟩ := hz
  simp [hitBase, generationFlatToPhysical, h₀, h₁, h₃]

private theorem an38s_launchModelsInPhysicalBuffer (P : GenerationPresentation)
    (present : IsGenerationPresentation P) (D : GenerationDomains)
    (hRd : D.directionRadius ≤ 5 / 4) (i j : K5Chart) (z : P9Pt) (h : ModelSkyOverlap D i j z)
    {r : ℝ} (hr : 0 < r) :
    an38s_physicalSkyOverlapBuffer r (P.physicalChart i) (P.physicalChart j)
      (generationFlatToPhysical z) := by
  obtain ⟨⟨flat, h₂, h₄⟩, over, ⟨_, k₂, k₄⟩⟩ := h
  have origin : hitBase (P.physicalChart i) (generationFlatToPhysical z) = 0 :=
    an38s_launchModelOrigin (P.physicalChart i) z flat
  have unit₃ : (P.physicalChart i).1 ≠ (P.physicalChart j).1 → z 2 ≠ 0 := by
    intro ne
    apply over.2
    intro eq
    apply ne
    rw [present.2.2.2.1 i, present.2.2.2.1 j]
    exact congrArg Bool.not eq
  have unit₄ : (P.physicalChart i).2 ≠ (P.physicalChart j).2 → z 4 ≠ 0 := by
    intro ne
    apply over.1
    intro eq
    apply ne
    rw [present.2.2.2.1 i, present.2.2.2.1 j]
    exact congrArg Bool.not eq
  unfold an38s_physicalSkyOverlapBuffer
  rw [origin, an38s_compactPhysicalHitAngles P present i j z]
  refine ⟨by simpa using (div_pos hr (by norm_num : (0 : ℝ) < 5)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [generationFlatToPhysical] using h₂.trans_le hRd
  · simpa [generationFlatToPhysical] using h₄.trans_le hRd
  · simpa [generationFlatToPhysical] using unit₃
  · simpa [generationFlatToPhysical] using unit₄
  · simpa using k₂.trans_le hRd
  · simpa using k₄.trans_le hRd

private theorem an38s_launchModelPhysicalTransition (branch : T_4_2_sky_branch)
    (glue : T_4_2_sky_glue)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T : ℝ} (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (φ : K5Chart → K5Chart → P9Pt → P9Pt) (data : IsHitFlowData g F γ ρ R K T)
    (choice : IsHitTransition F γ T R P.physicalChart φ) (D : GenerationDomains)
    (hRd : D.directionRadius ≤ 5 / 4) (i j : K5Chart) (z : P9Pt)
    (hz : ModelSkyOverlap D i j z) :
    generationFlatToPhysical z ∈ hitOverlap F γ T R (P.physicalChart i) (P.physicalChart j) ∧
      φ i j (generationFlatToPhysical z) = generationFlatToPhysical (k5Transition i j z) := by
  let w := generationFlatToPhysical z
  let v := generationFlatToPhysical (k5Transition i j z)
  let d := P.physicalChart j
  have both := an38s_physicalTransitionFromSkyGluing branch glue P.physicalChart φ data choice
    i j w (an38s_launchModelsInPhysicalBuffer P present D hRd i j z hz data.1)
  have f := both.2
  have ang : an38s_rechartHitDirection (P.physicalChart i) d w = hitDir v := by
    simpa [hitDir, v, w, d, generationFlatToPhysical] using
      an38s_compactPhysicalHitAngles P present i j z
  have x0 := an38s_launchModelOrigin (P.physicalChart i) z hz.1.1
  have y0 := an38s_launchModelOrigin d (k5Transition i j z) hz.2.2.1
  have xeq : hitBase (P.physicalChart i) w = hitBase d v := x0.trans y0.symm
  rw [ang, xeq] at f
  have h3 : ‖v 3‖ < 5 / 4 := by
    simpa [v, generationFlatToPhysical] using hz.2.2.2.1.trans_le hRd
  have h4 : ‖v 4‖ < 5 / 4 := by
    simpa [v, generationFlatToPhysical] using hz.2.2.2.2.trans_le hRd
  have hx : ‖hitBase d v‖ < R / 5 := by rw [y0, norm_zero]; exact div_pos data.1 (by norm_num)
  have hr : ‖hitBase d v‖ < R := by rw [y0, norm_zero]; exact data.1
  have ht : 0 < T := by linarith [data.1, data.2.1]
  have bound := data.2.2.2.2.2.2.2.1 d _ (hitDir v) hr
    (show ‖v 3‖ < 2 by linarith) (show ‖v 4‖ < 2 by linarith)
  have init := data.2.2.2.2.2.2.1.2 _ _ hr bound
  have hits : skyHits F γ T R (hitBase d v) d (hitDir v) v 1 0 := by
    refine ⟨⟨hr, by linarith, by linarith⟩, one_ne_zero, by simpa using ht, init.1, ?_⟩
    simpa only [one_smul, canonDir] using init.2.1
  have uniq := ((branch g F γ ρ R K T R T data data.1 le_rfl data.2.1 le_rfl).1
    _ _ (hitDir v) hx h3 h4).2 v 1 0 hits
  exact ⟨both.1, f.trans uniq.1.symm⟩

private theorem an38s_centralBaseZero (c : Bool × Bool) (z : ℂ × ℂ) :
    hitBase c ![0, 0, 0, z.1, z.2] = 0 := by
  funext j
  unfold hitBase
  split_ifs <;> rfl

private theorem an38s_centralAngleNorm (a : Bool) (z : ℂ) : ‖(p1Normal a z).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

private theorem an38s_centralOther (a : Bool) : p1Other a ≠ p1Hat a := by
  cases a <;> decide

private theorem an38s_centralSpinNormalization (a : Bool) (z : ℂ) (p : SpinIndex) :
    p1Spinor a z p = (if ‖z‖ ≤ 1 then 1 else z) *
      p1Spinor (p1Normal a z).1 (p1Normal a z).2 p := by
  unfold p1Normal
  by_cases h : ‖z‖ ≤ 1
  · simp [h]
  · have hn : z ≠ 0 := by
      intro hz
      exact h (by simp [hz])
    simp only [h, ↓reduceIte]
    cases a <;> fin_cases p <;> simp [p1Spinor, p1Hat, hn]

private theorem an38s_centralDirectionNormalization (a b : Bool) (u : ℂ × ℂ) :
    nullDir (a, b) u = skyMult u • nullDir (skyChart a b u) (skyCoord a b u) := by
  funext p
  simp only [nullDir, Pi.smul_apply, smul_eq_mul, skyMult, skyChart, skyCoord]
  rw [an38s_centralSpinNormalization a u.1 p.1, an38s_centralSpinNormalization b u.2 p.2]
  ring

private theorem an38s_skyMult_ne_zero (u : ℂ × ℂ) : skyMult u ≠ 0 := by
  unfold skyMult
  apply mul_ne_zero
  · split_ifs with h
    · exact one_ne_zero
    · intro hz
      exact h (by simp [hz])
  · split_ifs with h
    · exact one_ne_zero
    · intro hz
      exact h (by simp [hz])

private theorem an38s_hitBaseZero_coords (c : Bool × Bool) (w : Fin 5 → ℂ)
    (h : hitBase c w = 0) : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
  have h0 := congrFun h (p1Other c.1, p1Hat c.2)
  have h1 := congrFun h (p1Hat c.1, p1Other c.2)
  have h2 := congrFun h (p1Other c.1, p1Other c.2)
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;> simp [hitBase, p1Hat, p1Other] at h0 h1 h2 <;> exact ⟨h0, h1, h2⟩

private theorem an38s_centralSkyBranchValue (branch : T_4_2_sky_branch)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T) (c : Bool × Bool) (q : ℂ × ℂ)
    (hq₁ : ‖q.1‖ < 5 / 4) (hq₂ : ‖q.2‖ < 5 / 4) :
    skyBranch F γ T R 0 c q = (![0, 0, 0, q.1, q.2], 1, 0) := by
  have data' := data
  obtain ⟨hR, hRT, _, _, _, _, hγ, hdir, _, _, _, _, _⟩ := data'
  have hzero : ‖(0 : Point)‖ < R := by simpa using hR
  have hT : 0 < T := by linarith
  let w : Fin 5 → ℂ := ![0, 0, 0, q.1, q.2]
  let k := (F 0).mulVec (nullDir c q)
  have hbase : hitBase c w = 0 := an38s_centralBaseZero c q
  have hk : ‖k‖ < K := hdir c 0 q hzero (by linarith) (by linarith)
  have hc : canonDir F c w = k := by simp [canonDir, hbase, hitDir, w, k]
  have hw : w ∈ canonChart R c := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [hbase] using hR
    · change ‖q.1‖ < 2
      linarith
    · change ‖q.2‖ < 2
      linarith
  obtain ⟨hΓ0, hΓt, _⟩ := hγ.2 0 k hzero hk
  have hh : skyHits F γ T R 0 c q w 1 0 :=
    ⟨hw, one_ne_zero, by simpa using hT, hΓ0.trans hbase.symm, by simpa [hc] using hΓt⟩
  have hx : ‖(0 : Point)‖ < R / 5 := by simp; linarith
  obtain ⟨e₁, e₂, e₃⟩ := ((branch g F γ ρ R K T R T data hR le_rfl hRT le_rfl).1
    0 c q hx hq₁ hq₂).2 w 1 0 hh
  exact Prod.ext e₁.symm (Prod.ext e₂.symm e₃.symm)

private theorem an38s_centralMarkedSkyAngle (branch : T_4_2_sky_branch)
    (est : T_4_2_hit_estimates)
    {ι : Type} (e : ι ≃ Bool × Bool) (j : ι)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (transitions : IsHitTransition F γ T R e φ)
    (u : ℂ × ℂ)
    (inside : AtlasInChart (fun i l => hitOverlap F γ T R (e i) (e l))
      (skyFamily F γ T R e 0 (e j).1 (e j).2 u) j) :
    let w := atlasCoord φ (skyFamily F γ T R e 0 (e j).1 (e j).2 u) j
    hitBase (e j) w = 0 ∧ u = hitDir w := by
  let a := (e j).1
  let b := (e j).2
  let c := skyChart a b u
  let q := skyCoord a b u
  let i := e.symm c
  let w : Fin 5 → ℂ := ![0, 0, 0, q.1, q.2]
  let w' := φ i j w
  let k := canonDir F (e i) w
  let p : Index := (p1Hat (e j).1, p1Hat (e j).2)
  have hei : e i = c := e.apply_symm_apply c
  have hq₁ : ‖q.1‖ < 5 / 4 := (an38s_centralAngleNorm a u.1).trans_lt (by norm_num)
  have hq₂ : ‖q.2‖ < 5 / 4 := (an38s_centralAngleNorm b u.2).trans_lt (by norm_num)
  have old : skyFamily F γ T R e 0 a b u = (i, w) := by
    unfold skyFamily
    rw [an38s_centralSkyBranchValue branch g F γ ρ R K T data c q hq₁ hq₂]
  dsimp only
  rw [old] at inside ⊢
  change w ∈ hitOverlap F γ T R (e i) (e j) at inside
  change hitBase (e j) w' = 0 ∧ u = hitDir w'
  obtain ⟨hwTarget, s, τ, hit, _⟩ := transitions i j w inside
  have hw : w ∈ canonChart R (e i) := inside.1
  have hx : hitBase (e i) w = 0 := an38s_centralBaseZero (e i) q
  have data' := data
  obtain ⟨hR, hRT, _, _, _, hF, hγ, _, _, _, _, _, inj⟩ := data'
  have hT : 0 < T := by linarith
  have hE := est g F γ ρ R K T data
  have hk : ‖k‖ < K := (hE.1 (e i) w hw.1 hw.2.1 hw.2.2).2.2
  obtain ⟨_, _, _, hp⟩ := hE.2.2 R T le_rfl le_rfl
    (e i) (e j) w w' s τ hw hwTarget hit
  obtain ⟨start, speed, _⟩ := hγ.2 (hitBase (e i) w) k hw.1 hk
  have atPivot : γ (hitBase (e i) w) k τ p = γ (hitBase (e i) w) k 0 p := by
    rw [hit.2.1, start, hx]
    simp [p, hitBase]
  have τzero : τ = 0 := inj p (hitBase (e i) w) k hw.1 hk
    (lt_trans (by norm_num : (1 : ℝ) / 50 < 1 / 8) hp)
    τ 0 hit.1 (by simpa using hT) atPivot
  have atMark : hitBase (e j) w' = 0 := by rw [← hit.2.1, τzero, start, hx]
  have hvel := hit.2.2
  rw [τzero, speed] at hvel
  have sourceDir : k = nullDir c q := by
    change (F (hitBase (e i) w)).mulVec (nullDir (e i) (hitDir w)) = _
    rw [hx, hF.1, Matrix.one_mulVec, hei]
    rfl
  have targetDir : canonDir F (e j) w' = nullDir (e j) (hitDir w') := by
    unfold canonDir
    rw [atMark, hF.1, Matrix.one_mulVec]
  have hprojective : nullDir c q = s • nullDir (e j) (hitDir w') := by
    rwa [sourceDir, targetDir] at hvel
  have hup : nullDir (e j) u = (skyMult u * s) • nullDir (e j) (hitDir w') := by
    change nullDir (a, b) u = _
    rw [an38s_centralDirectionNormalization a b u, ← show c = skyChart a b u from rfl,
      ← show q = skyCoord a b u from rfl, hprojective, smul_smul]
  have hunit : skyMult u * s = 1 := by
    have he := congrFun hup p
    simpa [p, nullDir, p1Spinor, Pi.smul_apply, smul_eq_mul] using he.symm
  rw [hunit, one_smul] at hup
  refine ⟨atMark, ?_⟩
  apply Prod.ext
  · simpa [nullDir, p1Spinor, an38s_centralOther] using
      congrFun hup (p1Other (e j).1, p1Hat (e j).2)
  · simpa [nullDir, p1Spinor, an38s_centralOther] using
      congrFun hup (p1Hat (e j).1, p1Other (e j).2)

private theorem an38s_centralPhysicalInChart (branch : T_4_2_sky_branch)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T) (e : K5Chart ≃ Bool × Bool) (d : K5Chart)
    (u : ℂ × ℂ) (hu₁ : ‖u.1‖ < 2) (hu₂ : ‖u.2‖ < 2) :
    AtlasInChart (fun i l => hitOverlap F γ T R (e i) (e l))
      (skyFamily F γ T R e 0 (e d).1 (e d).2 u) d := by
  let a := (e d).1
  let b := (e d).2
  let c := skyChart a b u
  let qc := skyCoord a b u
  have hq₁ : ‖qc.1‖ ≤ 1 := an38s_centralAngleNorm a u.1
  have hq₂ : ‖qc.2‖ ≤ 1 := an38s_centralAngleNorm b u.2
  have old : skyFamily F γ T R e 0 a b u = (e.symm c, ![0, 0, 0, qc.1, qc.2]) := by
    unfold skyFamily
    rw [an38s_centralSkyBranchValue branch g F γ ρ R K T data c qc
      (hq₁.trans_lt (by norm_num)) (hq₂.trans_lt (by norm_num))]
  have data' := data
  obtain ⟨hR, hRT, _, _, _, hF, hγ, hdir, _, _, _, _, _⟩ := data'
  have hT : 0 < T := by linarith
  have hzero : ‖(0 : Point)‖ < R := by simpa using hR
  let w : Fin 5 → ℂ := ![0, 0, 0, qc.1, qc.2]
  let w' : Fin 5 → ℂ := ![0, 0, 0, u.1, u.2]
  let k := (F 0).mulVec (nullDir c qc)
  have hbase : hitBase c w = 0 := an38s_centralBaseZero c qc
  have hbase' : hitBase (e d) w' = 0 := an38s_centralBaseZero (e d) u
  have hk : ‖k‖ < K := hdir c 0 qc hzero (by linarith) (by linarith)
  have hc : canonDir F c w = k := by simp [canonDir, hbase, hitDir, w, k]
  obtain ⟨hΓ0, hΓt, _⟩ := hγ.2 0 k hzero hk
  have hlabel : nullDir (e d) u = skyMult u • nullDir c qc :=
    an38s_centralDirectionNormalization a b u
  have htarget : canonDir F (e d) w' = skyMult u • k := by
    change (F (hitBase (e d) w')).mulVec (nullDir (e d) u) =
      skyMult u • (F 0).mulVec (nullDir c qc)
    rw [hbase', hF.1, Matrix.one_mulVec, Matrix.one_mulVec]
    exact hlabel
  rw [show skyFamily F γ T R e 0 (e d).1 (e d).2 u = (e.symm c, w) from old]
  change w ∈ hitOverlap F γ T R (e (e.symm c)) (e d)
  rw [Equiv.apply_symm_apply]
  refine ⟨⟨by simpa [hbase] using hR, ?_, ?_⟩, w', ⟨by simpa [hbase'] using hR, hu₁, hu₂⟩,
    (skyMult u)⁻¹, 0, by simpa using hT, ?_, ?_⟩
  · change ‖qc.1‖ < 2
    linarith
  · change ‖qc.2‖ < 2
    linarith
  · rw [hbase, hc, hbase']
    exact hΓ0
  · rw [hbase, hc, hΓt, htarget, smul_smul, inv_mul_cancel₀ (an38s_skyMult_ne_zero u), one_smul]

private theorem an38s_centralPhysicalCoordinates (branch : T_4_2_sky_branch)
    (est : T_4_2_hit_estimates)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T) (e : K5Chart ≃ Bool × Bool)
    (φ : K5Chart → K5Chart → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (transitions : IsHitTransition F γ T R e φ)
    (d : K5Chart) (u : ℂ × ℂ) (hu₁ : ‖u.1‖ < 2) (hu₂ : ‖u.2‖ < 2) :
    atlasCoord φ (skyFamily F γ T R e 0 (e d).1 (e d).2 u) d = ![0, 0, 0, u.1, u.2] := by
  have inside := an38s_centralPhysicalInChart branch g F γ ρ R K T data e d u hu₁ hu₂
  obtain ⟨hb, hd⟩ := an38s_centralMarkedSkyAngle branch est e d g F γ ρ R K T data φ transitions
    u inside
  obtain ⟨h0, h1, h2⟩ := an38s_hitBaseZero_coords _ _ hb
  have h3 : atlasCoord φ (skyFamily F γ T R e 0 (e d).1 (e d).2 u) d 3 = u.1 :=
    (congrArg Prod.fst hd).symm
  have h4 : atlasCoord φ (skyFamily F γ T R e 0 (e d).1 (e d).2 u) d 4 = u.2 :=
    (congrArg Prod.snd hd).symm
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem an38s_launchConjugate_atlasSame_of_point
    (atlasSame : T_6_2_moser_overlap_atlas_same)
    (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (left : ∀ i, ∀ z ∈ V i, storedMoser Y i true (storedMoser Y i false z) = z)
    (old : K5Chart × P9Pt) (i : K5Chart) (hin : AtlasInChart O₀ old i)
    (hsrc : ∃ v ∈ V old.1, storedMoser Y old.1 false v = old.2)
    (htgt : ∃ v ∈ V i, storedMoser Y i false v = atlasCoord φ₀ old i) :
    AtlasSame (launchConjugateOverlap Y V O₀ φ₀) (launchConjugateTransition Y φ₀)
      (old.1, storedMoser Y old.1 true old.2)
      (i, storedMoser Y i true (atlasCoord φ₀ old i)) := by
  obtain ⟨v, hv, hMv⟩ := hsrc
  obtain ⟨v', hv', hMv'⟩ := htgt
  have e1 : storedMoser Y old.1 true old.2 = v := by
    rw [← hMv]
    exact left old.1 v hv
  have e2 : storedMoser Y i true (atlasCoord φ₀ old i) = v' := by
    rw [← hMv']
    exact left i v' hv'
  rw [e1, e2]
  refine (atlasSame K5Chart V O₀ φ₀ (fun i => storedMoser Y i false)
    (fun i => storedMoser Y i true) left (old.1, v) (i, v') hv hv').2 ⟨?_, ?_⟩
  · change storedMoser Y old.1 false v ∈ O₀ old.1 i
    rw [hMv]
    exact hin
  · change φ₀ old.1 i (storedMoser Y old.1 false v) = storedMoser Y i false v'
    rw [hMv, hMv']
    rfl

private theorem an38s_launchCentralSky_of_conjugate
    (atlasSame : T_6_2_moser_overlap_atlas_same)
    (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (left : ∀ i, ∀ z ∈ V i, storedMoser Y i true (storedMoser Y i false z) = z)
    (hE : storedEval Y true 0 = 0) (i : K5Chart) (q : K5Dir)
    (hin : AtlasInChart O₀ (Q₀ 0 (!i.2) (!i.1) (-q 0, -q 1)) i)
    (hsrc : ∃ v ∈ V (Q₀ 0 (!i.2) (!i.1) (-q 0, -q 1)).1,
      storedMoser Y (Q₀ 0 (!i.2) (!i.1) (-q 0, -q 1)).1 false v =
        (Q₀ 0 (!i.2) (!i.1) (-q 0, -q 1)).2)
    (hmark : atlasCoord φ₀ (Q₀ 0 (!i.2) (!i.1) (-q 0, -q 1)) i =
      storedMoser Y i false ![0, 0, q 0, 0, q 1])
    (hV : ![0, 0, q 0, 0, q 1] ∈ V i) :
    AtlasInChart (launchConjugateOverlap Y V O₀ φ₀) (launchPulledSky Y Q₀ 0 i.2 i.1 (q 0, q 1)) i ∧
      atlasCoord (launchConjugateTransition Y φ₀) (launchPulledSky Y Q₀ 0 i.2 i.1 (q 0, q 1)) i =
        ![0, 0, q 0, 0, q 1] := by
  have hsky : launchPulledSky Y Q₀ 0 i.2 i.1 (q 0, q 1) =
      ((Q₀ 0 (!i.2) (!i.1) (-q 0, -q 1)).1,
        storedMoser Y (Q₀ 0 (!i.2) (!i.1) (-q 0, -q 1)).1 true
          (Q₀ 0 (!i.2) (!i.1) (-q 0, -q 1)).2) := by
    simp only [launchPulledSky, hE]
  have same := an38s_launchConjugate_atlasSame_of_point atlasSame Y V O₀ φ₀ left
    (Q₀ 0 (!i.2) (!i.1) (-q 0, -q 1)) i hin hsrc ⟨_, hV, hmark.symm⟩
  rw [hmark, left i _ hV] at same
  rw [hsky]
  exact same

private theorem an38s_launchCentralSkyClauseOfPhysical
    (atlasSame : T_6_2_moser_overlap_atlas_same) {P : GenerationPresentation}
    (present : IsGenerationPresentation P) (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T)
    (transitions : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (D : GenerationDomains) (hRd : D.directionRadius ≤ 2)
    (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt) (left : AN49MoserLeftOnCharts Y V)
    (hE : storedEval Y true 0 = 0)
    (hflat : ∀ i (z : P9Pt), z ∈ k5Sky → ‖z 2‖ < D.directionRadius → ‖z 4‖ < D.directionRadius →
      z ∈ V i ∧ storedMoser Y i false z = generationFlatToPhysical z)
    (hone : 1 < D.directionRadius) :
    AN49CentralSkyClause D Y V
      (fun i l => hitOverlap F γ T R (P.physicalChart i) (P.physicalChart l))
      (hitTransition F γ T R P.physicalChart) (skyFamily F γ T R P.physicalChart) := by
  unfold AN49CentralSkyClause
  intro i q hq
  have hl : P.physicalChart i = (!i.2, !i.1) := present.2.2.2.1 i
  have hq0 : ‖q 0‖ < D.directionRadius := (norm_le_pi_norm q 0).trans_lt hq
  have hq1 : ‖q 1‖ < D.directionRadius := (norm_le_pi_norm q 1).trans_lt hq
  have hu₁ : ‖(-q 0, -q 1).1‖ < 2 := by
    change ‖-q 0‖ < 2
    rw [norm_neg]
    linarith
  have hu₂ : ‖(-q 0, -q 1).2‖ < 2 := by
    change ‖-q 1‖ < 2
    rw [norm_neg]
    linarith
  have inside := an38s_centralPhysicalInChart branch g F γ ρ R K T data P.physicalChart i
    (-q 0, -q 1) hu₁ hu₂
  have coords := an38s_centralPhysicalCoordinates branch est g F γ ρ R K T data P.physicalChart
    (hitTransition F γ T R P.physicalChart) transitions i (-q 0, -q 1) hu₁ hu₂
  rw [hl] at inside coords
  let qc := skyCoord (!i.2) (!i.1) (-q 0, -q 1)
  have hc₁ : ‖qc.1‖ ≤ 1 := an38s_centralAngleNorm (!i.2) (-q 0)
  have hc₂ : ‖qc.2‖ ≤ 1 := an38s_centralAngleNorm (!i.1) (-q 1)
  have hs2 : (skyFamily F γ T R P.physicalChart 0 (!i.2) (!i.1) (-q 0, -q 1)).2 =
      ![0, 0, 0, qc.1, qc.2] := by
    change (skyBranch F γ T R 0 (skyChart (!i.2) (!i.1) (-q 0, -q 1)) qc).1 = _
    rw [an38s_centralSkyBranchValue branch g F γ ρ R K T data _ qc
      (hc₁.trans_lt (by norm_num)) (hc₂.trans_lt (by norm_num))]
  let v : P9Pt := ![0, 0, -qc.1, 0, -qc.2]
  have hvsky : v ∈ k5Sky := ⟨rfl, rfl, rfl⟩
  have hv2 : ‖v 2‖ < D.directionRadius := by
    change ‖-qc.1‖ < _
    rw [norm_neg]
    linarith
  have hv4 : ‖v 4‖ < D.directionRadius := by
    change ‖-qc.2‖ < _
    rw [norm_neg]
    linarith
  obtain ⟨hvV, hvM⟩ := hflat (skyFamily F γ T R P.physicalChart 0 (!i.2) (!i.1) (-q 0, -q 1)).1
    v hvsky hv2 hv4
  have hsrc : ∃ v ∈ V (skyFamily F γ T R P.physicalChart 0 (!i.2) (!i.1) (-q 0, -q 1)).1,
      storedMoser Y (skyFamily F γ T R P.physicalChart 0 (!i.2) (!i.1) (-q 0, -q 1)).1 false v =
        (skyFamily F γ T R P.physicalChart 0 (!i.2) (!i.1) (-q 0, -q 1)).2 := by
    refine ⟨v, hvV, ?_⟩
    rw [hvM, hs2]
    funext j
    fin_cases j <;> simp [v, generationFlatToPhysical]
  let z : P9Pt := ![0, 0, q 0, 0, q 1]
  have hzsky : z ∈ k5Sky := ⟨rfl, rfl, rfl⟩
  obtain ⟨hzV, hzM⟩ := hflat i z hzsky hq0 hq1
  have hmark : atlasCoord (hitTransition F γ T R P.physicalChart)
      (skyFamily F γ T R P.physicalChart 0 (!i.2) (!i.1) (-q 0, -q 1)) i =
        storedMoser Y i false z := by
    rw [hzM]
    refine coords.trans ?_
    funext j
    fin_cases j <;> simp [z, generationFlatToPhysical]
  exact an38s_launchCentralSky_of_conjugate atlasSame Y V
    (fun i l => hitOverlap F γ T R (P.physicalChart i) (P.physicalChart l))
    (hitTransition F γ T R P.physicalChart) (skyFamily F γ T R P.physicalChart)
    left hE i q inside hsrc hmark hzV

/-! ### Quantitative nearness to the identity (AN38AuxNear) -/

private def an33PullDet {Q : Type} (I : Q × MPt → MPt) (gf : Q → MetricField) (w : Q × MPt) : ℂ :=
  (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2).det

private def an33Trace {Q : Type} (I : Q × MPt → MPt) (gf : Q → MetricField) (w : Q × MPt) : ℂ :=
  ∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
    ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2)⁻¹) i j

private def an33PartialDev {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] (F : Q × MPt → MPt)
    (w : Q × MPt) : MPt →L[ℂ] MPt :=
  (fderiv ℂ F w).comp (ContinuousLinearMap.inr ℂ Q MPt) - ContinuousLinearMap.id ℂ MPt

private def an33Good {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] (I E4 : Q × MPt → MPt)
    (gf : Q → MetricField) (A : Set Q) (c : ℝ) : Set (Q × MPt) :=
  {w | AnalyticAt ℂ (an33PullDet I gf) w ∧ AnalyticAt ℂ (an33Trace I gf) w ∧
    AnalyticAt ℂ I w ∧ AnalyticAt ℂ E4 w ∧ w.1 ∈ A ∧ an33PullDet I gf w ≠ 0 ∧
    ‖an33Trace I gf w - 4‖ < 2 ∧ ‖I w‖ < c ∧ ‖an33PartialDev E4 w‖ < 1}

private theorem an33_partial {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F : Q × MPt → MPt) (q : Q) (y : MPt) (h : DifferentiableAt ℂ F (q, y)) :
    HasFDerivAt (fun x => F (q, x))
      ((fderiv ℂ F (q, y)).comp (ContinuousLinearMap.inr ℂ Q MPt)) y := by
  have hg : HasFDerivAt F (fderiv ℂ F (q, y)) (q, y) := h.hasFDerivAt
  have hf : HasFDerivAt (fun x : MPt => ((q, x) : Q × MPt)) (ContinuousLinearMap.inr ℂ Q MPt) y :=
    hasFDerivAt_prodMk_right q y
  exact HasFDerivAt.comp (f := fun x : MPt => ((q, x) : Q × MPt)) y hg hf

private theorem an33_partial_fderiv {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F : Q × MPt → MPt) (q : Q) (y : MPt) (h : DifferentiableAt ℂ F (q, y)) :
    fderiv ℂ (fun x => F (q, x)) y =
      (fderiv ℂ F (q, y)).comp (ContinuousLinearMap.inr ℂ Q MPt) :=
  (an33_partial F q y h).fderiv

private theorem an33_jac {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F : Q × MPt → MPt) {w₀ : Q × MPt} (hF : AnalyticAt ℂ F w₀) (a b : Index) :
    AnalyticAt ℂ (fun w : Q × MPt =>
      ActualNonlinearMetricPullback.jacobian (fun x => F (w.1, x)) w.2 a b) w₀ := by
  have hL : AnalyticAt ℂ (fun w : Q × MPt =>
      fderiv ℂ F w (((0 : Q), (Pi.single b (1 : ℂ) : MPt)) : Q × MPt) a) w₀ := by
    have h1 : AnalyticAt ℂ (fderiv ℂ F) w₀ := hF.fderiv
    have h2 : AnalyticAt ℂ (((ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).comp
        (ContinuousLinearMap.apply ℂ MPt
          (((0 : Q), (Pi.single b (1 : ℂ) : MPt)) : Q × MPt))))
        (fderiv ℂ F w₀) := ContinuousLinearMap.analyticAt _ _
    exact h2.comp h1
  refine hL.congr ?_
  filter_upwards [hF.eventually_analyticAt] with w hw
  obtain ⟨q, y⟩ := w
  show fderiv ℂ F (q, y) (((0 : Q), (Pi.single b (1 : ℂ) : MPt)) : Q × MPt) a =
    fderiv ℂ (fun x => F (q, x)) y (Pi.single b (1 : ℂ)) a
  rw [an33_partial_fderiv F q y hw.differentiableAt]
  rfl

private theorem an33_mul_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → Matrix Index Index ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) (i j : Index) :
    AnalyticAt ℂ (fun y => (A y * B y) i j) x := by
  simp only [Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (hA i l).fun_mul (hB l j)

private theorem an33_pull_entries {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (I : Q × MPt → MPt) (gf : Q → MetricField) {w₀ : Q × MPt} (hI : AnalyticAt ℂ I w₀)
    (hg : ∀ i j, AnalyticAt ℂ (fun v : Q × MPt => gf v.1 v.2 i j) (w₀.1, I w₀)) (a b : Index) :
    AnalyticAt ℂ (fun w : Q × MPt =>
      ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2 a b) w₀ := by
  have hJ : ∀ a b, AnalyticAt ℂ (fun w : Q × MPt =>
      ActualNonlinearMetricPullback.jacobian (fun x => I (w.1, x)) w.2 a b) w₀ := an33_jac I hI
  have hG : ∀ a b, AnalyticAt ℂ (fun w : Q × MPt => gf w.1 (I (w.1, w.2)) a b) w₀ := by
    intro a b
    have hin : AnalyticAt ℂ (fun w : Q × MPt => ((w.1, I w) : Q × MPt)) w₀ :=
      analyticAt_fst.prod hI
    have hgg : AnalyticAt ℂ (fun v : Q × MPt => gf v.1 v.2 a b)
        ((fun w : Q × MPt => ((w.1, I w) : Q × MPt)) w₀) := hg a b
    exact hgg.comp (f := fun w : Q × MPt => ((w.1, I w) : Q × MPt)) (x := w₀) hin
  have hT : ∀ a b, AnalyticAt ℂ (fun w : Q × MPt =>
      (ActualNonlinearMetricPullback.jacobian (fun x => I (w.1, x)) w.2).transpose a b) w₀ :=
    fun a b => hJ b a
  have h1 := an33_mul_entries
    (A := fun w : Q × MPt =>
      (ActualNonlinearMetricPullback.jacobian (fun x => I (w.1, x)) w.2).transpose)
    (B := fun w : Q × MPt => gf w.1 (I (w.1, w.2))) hT hG
  exact an33_mul_entries
    (A := fun w : Q × MPt =>
      (ActualNonlinearMetricPullback.jacobian (fun x => I (w.1, x)) w.2).transpose *
        gf w.1 (I (w.1, w.2)))
    (B := fun w : Q × MPt => ActualNonlinearMetricPullback.jacobian (fun x => I (w.1, x)) w.2)
    h1 hJ a b

private theorem an33_det_analyticAt {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (I : Q × MPt → MPt) (gf : Q → MetricField) {w₀ : Q × MPt} (hI : AnalyticAt ℂ I w₀)
    (hg : ∀ i j, AnalyticAt ℂ (fun v : Q × MPt => gf v.1 v.2 i j) (w₀.1, I w₀)) :
    AnalyticAt ℂ (an33PullDet I gf) w₀ :=
  AnalyticMatrixInverse.analyticAt_det
    (fun w : Q × MPt => ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2)
    (an33_pull_entries I gf hI hg)

private theorem an33_trace_analyticAt {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (I : Q × MPt → MPt) (gf : Q → MetricField) {w₀ : Q × MPt} (hI : AnalyticAt ℂ I w₀)
    (hg : ∀ i j, AnalyticAt ℂ (fun v : Q × MPt => gf v.1 v.2 i j) (w₀.1, I w₀))
    (hd : an33PullDet I gf w₀ ≠ 0) :
    AnalyticAt ℂ (an33Trace I gf) w₀ := by
  have hent := an33_pull_entries I gf hI hg
  show AnalyticAt ℂ (fun w : Q × MPt => ∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
    ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2)⁻¹) i j) w₀
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_const.fun_mul (AnalyticMatrixInverse.analyticAt_inverse_component
    (fun w : Q × MPt => ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2)
    hent hd i j)

private theorem an33_assocAnalyticAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g : P × ℂ × MPt → ℂ) (q : P × ℂ) (y : MPt) (h : AnalyticAt ℂ g (q.1, q.2, y)) :
    AnalyticAt ℂ (fun v : (P × ℂ) × MPt => g (v.1.1, v.1.2, v.2)) (q, y) := by
  have h11 : AnalyticAt ℂ (fun v : (P × ℂ) × MPt => v.1.1) (q, y) :=
    ((ContinuousLinearMap.fst ℂ P ℂ).comp (ContinuousLinearMap.fst ℂ (P × ℂ) MPt)).analyticAt (q, y)
  have h12 : AnalyticAt ℂ (fun v : (P × ℂ) × MPt => v.1.2) (q, y) :=
    ((ContinuousLinearMap.snd ℂ P ℂ).comp (ContinuousLinearMap.fst ℂ (P × ℂ) MPt)).analyticAt (q, y)
  have h2 : AnalyticAt ℂ (fun v : (P × ℂ) × MPt => v.2) (q, y) :=
    (ContinuousLinearMap.snd ℂ (P × ℂ) MPt).analyticAt (q, y)
  have hin : AnalyticAt ℂ (fun v : (P × ℂ) × MPt => ((v.1.1, v.1.2, v.2) : P × ℂ × MPt)) (q, y) :=
    h11.prod (h12.prod h2)
  have hg : AnalyticAt ℂ g
      ((fun v : (P × ℂ) × MPt => ((v.1.1, v.1.2, v.2) : P × ℂ × MPt)) (q, y)) := h
  exact hg.comp (f := fun v : (P × ℂ) × MPt => ((v.1.1, v.1.2, v.2) : P × ℂ × MPt)) (x := (q, y))
    hin

private theorem an33_jacobian_mark (χ : MPt → MPt)
    (hdχ : HasFDerivAt χ (ContinuousLinearMap.id ℂ MPt) 0) :
    ActualNonlinearMetricPullback.jacobian χ 0 = 1 := by
  unfold ActualNonlinearMetricPullback.jacobian
  rw [hdχ.fderiv]
  exact LinearMap.toMatrix'_id

private theorem an33_pullback_mark (χ : MPt → MPt) (g : MetricField) (h0 : χ 0 = 0)
    (hdχ : HasFDerivAt χ (ContinuousLinearMap.id ℂ MPt) 0) (hg : g 0 = FixedTangent.metric) :
    ActualNonlinearMetricPullback.pullback χ g 0 = FixedTangent.metric := by
  show (ActualNonlinearMetricPullback.jacobian χ 0).transpose * g (χ 0) *
      ActualNonlinearMetricPullback.jacobian χ 0 = _
  rw [an33_jacobian_mark χ hdχ, h0, hg, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private theorem an33_metric_inv : (FixedTangent.metric)⁻¹ = FixedTangent.metric :=
  Matrix.inv_eq_left_inv FixedTangent.metric_mul_self

private theorem an33_metric_trace : (∑ i : Index, ∑ j : Index,
    FixedTangent.metric i j * FixedTangent.metric i j) = 4 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower]
  norm_num

private theorem an33_metric_det : (FixedTangent.metric).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

private theorem an33Good_isOpen {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (I E4 : Q × MPt → MPt) (gf : Q → MetricField) {A : Set Q} (hA : IsOpen A) (c : ℝ) :
    IsOpen (an33Good I E4 gf A c) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hw
  have e5 : ∀ᶠ v in 𝓝 w, v.1 ∈ A :=
    continuous_fst.continuousAt.preimage_mem_nhds (hA.mem_nhds h5)
  have e6 : ∀ᶠ v in 𝓝 w, an33PullDet I gf v ≠ 0 := h1.continuousAt.eventually_ne h6
  have e7 : ∀ᶠ v in 𝓝 w, ‖an33Trace I gf v - 4‖ < 2 :=
    (h2.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const h7
  have e8 : ∀ᶠ v in 𝓝 w, ‖I v‖ < c := h3.continuousAt.norm.eventually_lt continuousAt_const h8
  have hP : ContinuousAt (an33PartialDev E4) w :=
    (h4.fderiv.continuousAt.clm_comp continuousAt_const).sub continuousAt_const
  have e9 : ∀ᶠ v in 𝓝 w, ‖an33PartialDev E4 v‖ < 1 :=
    hP.norm.eventually_lt continuousAt_const h9
  filter_upwards [h1.eventually_analyticAt, h2.eventually_analyticAt, h3.eventually_analyticAt,
    h4.eventually_analyticAt, e5, e6, e7, e8, e9] with v a1 a2 a3 a4 a5 a6 a7 a8 a9
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

private theorem an33_auxNear_aux {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {C A : Set Q} (hC : IsCompact C) (hA : IsOpen A) (hCA : C ⊆ A)
    (I E4 : Q × MPt → MPt) (gf : Q → MetricField) {c : ℝ} (hc : 0 < c)
    (hI : ∀ q ∈ A, AnalyticAt ℂ I (q, 0)) (hE : ∀ q ∈ A, AnalyticAt ℂ E4 (q, 0))
    (hg : ∀ q ∈ A, ∀ i j, AnalyticAt ℂ (fun v : Q × MPt => gf v.1 v.2 i j) (q, 0))
    (hI0 : ∀ q ∈ A, I (q, 0) = 0) (hE0 : ∀ q ∈ A, E4 (q, 0) = 0)
    (hdI : ∀ q ∈ A, HasFDerivAt (fun x => I (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hdE : ∀ q ∈ A, HasFDerivAt (fun x => E4 (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hg0 : ∀ q ∈ A, gf q 0 = FixedTangent.metric) :
    ∃ (A₆ : Set Q) (S : Set (Q × MPt)) (r₆ : ℝ), IsOpen A₆ ∧ C ⊆ A₆ ∧ A₆ ⊆ A ∧ 0 < r₆ ∧
      IsOpen S ∧ A₆ ×ˢ ball (0 : MPt) r₆ ⊆ S ∧
      AnalyticOnNhd ℂ (an33Trace I gf) S ∧
      (∀ w ∈ S, ‖an33Trace I gf w / 4 - 1‖ < 1 / 2) ∧
      (∀ w ∈ S, an33PullDet I gf w ≠ 0) ∧
      (∀ w ∈ S, w.2 = 0 → an33Trace I gf w = 4) ∧
      ∀ q ∈ A₆, ∀ y ∈ ball (0 : MPt) r₆, ‖I (q, y)‖ < c ∧ ‖E4 (q, y)‖ ≤ 2 * ‖y‖ := by
  have hpm : ∀ q ∈ A, ActualNonlinearMetricPullback.pullback (fun x => I (q, x)) (gf q) 0 =
      FixedTangent.metric := fun q hq =>
    an33_pullback_mark (fun x => I (q, x)) (gf q) (hI0 q hq) (hdI q hq) (hg0 q hq)
  have hT4 : ∀ q ∈ A, an33Trace I gf (q, 0) = 4 := by
    intro q hq
    show (∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
      ((ActualNonlinearMetricPullback.pullback (fun x => I (q, x)) (gf q) 0)⁻¹) i j) = 4
    rw [hpm q hq, an33_metric_inv, an33_metric_trace]
  have hD0 : ∀ q ∈ A, an33PullDet I gf (q, 0) ≠ 0 := by
    intro q hq
    show (ActualNonlinearMetricPullback.pullback (fun x => I (q, x)) (gf q) 0).det ≠ 0
    rw [hpm q hq]
    exact an33_metric_det
  have hgq : ∀ q ∈ A, ∀ i j, AnalyticAt ℂ (fun v : Q × MPt => gf v.1 v.2 i j)
      (((q, 0) : Q × MPt).1, I (q, 0)) := by
    intro q hq i j
    rw [hI0 q hq]
    exact hg q hq i j
  have hPE0 : ∀ q ∈ A, an33PartialDev E4 (q, 0) = 0 := by
    intro q hq
    show (fderiv ℂ E4 (q, 0)).comp (ContinuousLinearMap.inr ℂ Q MPt) -
      ContinuousLinearMap.id ℂ MPt = 0
    rw [← an33_partial_fderiv E4 q 0 (hE q hq).differentiableAt, (hdE q hq).fderiv, sub_self]
  have hcen : ∀ q ∈ A, ((q, 0) : Q × MPt) ∈ an33Good I E4 gf A c := by
    intro q hq
    refine ⟨an33_det_analyticAt I gf (hI q hq) (hgq q hq),
      an33_trace_analyticAt I gf (hI q hq) (hgq q hq) (hD0 q hq), hI q hq, hE q hq, hq,
      hD0 q hq, ?_, ?_, ?_⟩
    · rw [hT4 q hq, sub_self, norm_zero]
      norm_num
    · rw [hI0 q hq, norm_zero]
      exact hc
    · rw [hPE0 q hq, norm_zero]
      norm_num
  have hO := an33Good_isOpen I E4 gf hA c
  have hsub : C ×ˢ ({0} : Set MPt) ⊆ an33Good I E4 gf A c := by
    rintro ⟨q, y⟩ ⟨hq, hy⟩
    have hy0 : y = 0 := hy
    subst hy0
    exact hcen q (hCA hq)
  obtain ⟨u, v, hu, hv, hCu, h0v, huv⟩ := generalized_tube_lemma hC isCompact_singleton hO hsub
  obtain ⟨r₆, hr₆, hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v (mem_singleton 0))
  refine ⟨u ∩ A, an33Good I E4 gf A c, r₆, hu.inter hA, fun q hq => ⟨hCu hq, hCA hq⟩,
    inter_subset_right, hr₆, hO, fun w hw => huv ⟨hw.1.1, hball hw.2⟩, fun w hw => hw.2.1,
    ?_, fun w hw => hw.2.2.2.2.2.1, ?_, ?_⟩
  · intro w hw
    have h7 : ‖an33Trace I gf w - 4‖ < 2 := hw.2.2.2.2.2.2.1
    have e : an33Trace I gf w / 4 - 1 = (an33Trace I gf w - 4) / 4 := by ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [e, norm_div, h4]
    linarith
  · rintro ⟨q, y⟩ hw hy
    have hy0 : y = 0 := hy
    subst hy0
    exact hT4 q hw.2.2.2.2.1
  · intro q hq y hy
    have hmem : ∀ x ∈ ball (0 : MPt) r₆, ((q, x) : Q × MPt) ∈ an33Good I E4 gf A c :=
      fun x hx => huv ⟨hq.1, hball hx⟩
    refine ⟨(hmem y hy).2.2.2.2.2.2.2.1, ?_⟩
    have hqA : q ∈ A := hq.2
    have hf : ∀ x ∈ ball (0 : MPt) r₆, HasFDerivWithinAt (fun x => E4 (q, x))
        ((fderiv ℂ E4 (q, x)).comp (ContinuousLinearMap.inr ℂ Q MPt)) (ball (0 : MPt) r₆) x :=
      fun x hx => (an33_partial E4 q x (hmem x hx).2.2.2.1.differentiableAt).hasFDerivWithinAt
    have hbd : ∀ x ∈ ball (0 : MPt) r₆,
        ‖(fderiv ℂ E4 (q, x)).comp (ContinuousLinearMap.inr ℂ Q MPt) -
          ContinuousLinearMap.id ℂ MPt‖ ≤ 1 :=
      fun x hx => le_of_lt (hmem x hx).2.2.2.2.2.2.2.2
    have hmv : ‖E4 (q, y) - E4 (q, 0) - ContinuousLinearMap.id ℂ MPt (y - 0)‖ ≤ 1 * ‖y - 0‖ :=
      (convex_ball (0 : MPt) r₆).norm_image_sub_le_of_norm_hasFDerivWithin_le' hf hbd
        (mem_ball_self hr₆) hy
    rw [hE0 q hqA, sub_zero, sub_zero, ContinuousLinearMap.id_apply, one_mul] at hmv
    have htri := norm_sub_norm_le (E4 (q, y)) y
    linarith

private theorem an33_auxNear {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {C A : Set (P × ℂ)} (hC : IsCompact C) (hA : IsOpen A) (hCA : C ⊆ A)
    (I E4 : (P × ℂ) × MPt → MPt) (g : P → ℂ → MetricField) {c : ℝ} (hc : 0 < c)
    (hI : ∀ q ∈ A, AnalyticAt ℂ I (q, 0)) (hE : ∀ q ∈ A, AnalyticAt ℂ E4 (q, 0))
    (hg : ∀ q ∈ A, ∀ i j, AnalyticAt ℂ (fun u : P × ℂ × MPt => g u.1 u.2.1 u.2.2 i j)
      (q.1, q.2, 0))
    (hI0 : ∀ q ∈ A, I (q, 0) = 0) (hE0 : ∀ q ∈ A, E4 (q, 0) = 0)
    (hdI : ∀ q ∈ A, HasFDerivAt (fun x => I (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hdE : ∀ q ∈ A, HasFDerivAt (fun x => E4 (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hg0 : ∀ q ∈ A, g q.1 q.2 0 = FixedTangent.metric) :
    ∃ (A₆ : Set (P × ℂ)) (S : Set ((P × ℂ) × MPt)) (r₆ : ℝ), IsOpen A₆ ∧ C ⊆ A₆ ∧ A₆ ⊆ A ∧
      0 < r₆ ∧ IsOpen S ∧ A₆ ×ˢ ball (0 : MPt) r₆ ⊆ S ∧
      AnalyticOnNhd ℂ (fun w : (P × ℂ) × MPt =>
        ∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
          ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1.1 w.1.2) w.2)⁻¹) i j) S ∧
      (∀ w ∈ S, ‖(∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
          ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1.1 w.1.2) w.2)⁻¹) i j) / 4 - 1‖ < 1 / 2) ∧
      (∀ w ∈ S, (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
        (g w.1.1 w.1.2) w.2).det ≠ 0) ∧
      (∀ w ∈ S, w.2 = 0 → (∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
          ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1.1 w.1.2) w.2)⁻¹) i j) = 4) ∧
      ∀ q ∈ A₆, ∀ y ∈ ball (0 : MPt) r₆, ‖I (q, y)‖ < c ∧ ‖E4 (q, y)‖ ≤ 2 * ‖y‖ := by
  have hg' : ∀ q ∈ A, ∀ i j, AnalyticAt ℂ (fun v : (P × ℂ) × MPt =>
      (fun q : P × ℂ => g q.1 q.2) v.1 v.2 i j) (q, 0) := fun q hq i j =>
    an33_assocAnalyticAt (fun u : P × ℂ × MPt => g u.1 u.2.1 u.2.2 i j) q 0 (hg q hq i j)
  exact an33_auxNear_aux hC hA hCA I E4 (fun q : P × ℂ => g q.1 q.2) hc hI hE hg' hI0 hE0 hdI hdE
    hg0

private theorem an38_partialV {Q V : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : Q × MPt → V) (q : Q) (y : MPt) (h : DifferentiableAt ℂ F (q, y)) :
    HasFDerivAt (fun x => F (q, x))
      ((fderiv ℂ F (q, y)).comp (ContinuousLinearMap.inr ℂ Q MPt)) y := by
  have hg : HasFDerivAt F (fderiv ℂ F (q, y)) (q, y) := h.hasFDerivAt
  have hf : HasFDerivAt (fun x : MPt => ((q, x) : Q × MPt)) (ContinuousLinearMap.inr ℂ Q MPt) y :=
    hasFDerivAt_prodMk_right q y
  exact HasFDerivAt.comp (f := fun x : MPt => ((q, x) : Q × MPt)) y hg hf

private theorem an38_linBound {Q V : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set Q} (hK : IsCompact K)
    (F : Q × MPt → V) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ∀ q ∈ K, ∀ y ∈ closedBall (0 : MPt) ρ, AnalyticAt ℂ F (q, y))
    (h0 : ∀ q ∈ K, F (q, 0) = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ K, ∀ y : MPt, ‖y‖ ≤ ρ → ‖F (q, y)‖ ≤ B * ‖y‖ := by
  have hKρ : IsCompact (K ×ˢ closedBall (0 : MPt) ρ) := hK.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fderiv ℂ F) (K ×ˢ closedBall (0 : MPt) ρ) := fun w hw =>
    (hF w.1 hw.1 w.2 hw.2).fderiv.continuousAt.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hKρ.exists_bound_of_continuousOn hcont
  refine ⟨max B₀ 0, le_max_right _ _, ?_⟩
  intro q hq y hy
  have hyb : y ∈ closedBall (0 : MPt) ρ := mem_closedBall_zero_iff.mpr hy
  have hf : ∀ x ∈ closedBall (0 : MPt) ρ, HasFDerivWithinAt (fun x => F (q, x))
      ((fderiv ℂ F (q, x)).comp (ContinuousLinearMap.inr ℂ Q MPt)) (closedBall (0 : MPt) ρ) x :=
    fun x hx => (an38_partialV F q x (hF q hq x hx).differentiableAt).hasFDerivWithinAt
  have hbd : ∀ x ∈ closedBall (0 : MPt) ρ,
      ‖(fderiv ℂ F (q, x)).comp (ContinuousLinearMap.inr ℂ Q MPt)‖ ≤ max B₀ 0 := by
    intro x hx
    have h1 : ‖fderiv ℂ F (q, x)‖ ≤ max B₀ 0 := (hB₀ (q, x) ⟨hq, hx⟩).trans (le_max_left _ _)
    calc ‖(fderiv ℂ F (q, x)).comp (ContinuousLinearMap.inr ℂ Q MPt)‖
        ≤ ‖fderiv ℂ F (q, x)‖ * ‖ContinuousLinearMap.inr ℂ Q MPt‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max B₀ 0 * 1 :=
          mul_le_mul h1 (ContinuousLinearMap.norm_inr_le_one ℂ Q MPt) (norm_nonneg _)
            (le_max_right _ _)
      _ = max B₀ 0 := mul_one _
  have hmv := (convex_closedBall (0 : MPt) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hf hbd
    (mem_closedBall_self hρ) hyb
  rw [h0 q hq, sub_zero, sub_zero] at hmv
  exact hmv

private def an38Pre (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] :
    (Q × MPt →L[ℂ] MPt) →L[ℂ] (MPt →L[ℂ] MPt) :=
  (ContinuousLinearMap.compL ℂ MPt (Q × MPt) MPt).flip (ContinuousLinearMap.inr ℂ Q MPt)

private def an38Dev {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] (F : Q × MPt → MPt)
    (w : Q × MPt) : MPt →L[ℂ] MPt :=
  an38Pre Q (fderiv ℂ F w) - ContinuousLinearMap.id ℂ MPt

private theorem an38Dev_eq {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] (F : Q × MPt → MPt)
    (w : Q × MPt) : an38Dev F w =
      (fderiv ℂ F w).comp (ContinuousLinearMap.inr ℂ Q MPt) - ContinuousLinearMap.id ℂ MPt :=
  rfl

private theorem an38Dev_analyticAt {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F : Q × MPt → MPt) {w : Q × MPt} (hF : AnalyticAt ℂ F w) :
    AnalyticAt ℂ (an38Dev F) w := by
  have h1 : AnalyticAt ℂ (fderiv ℂ F) w := hF.fderiv
  have h2 : AnalyticAt ℂ (an38Pre Q) (fderiv ℂ F w) := (an38Pre Q).analyticAt _
  have h3 : AnalyticAt ℂ (fun v : Q × MPt => an38Pre Q (fderiv ℂ F v)) w :=
    AnalyticAt.comp (g := an38Pre Q) (f := fderiv ℂ F) (x := w) h2 h1
  have h4 : AnalyticAt ℂ (fun v : Q × MPt => an38Pre Q (fderiv ℂ F v) -
      ContinuousLinearMap.id ℂ MPt) w := h3.fun_sub analyticAt_const
  exact h4

private theorem an38Dev_zero {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F : Q × MPt → MPt) (q : Q) (hF : DifferentiableAt ℂ F (q, 0))
    (hd : HasFDerivAt (fun x => F (q, x)) (ContinuousLinearMap.id ℂ MPt) 0) :
    an38Dev F (q, 0) = 0 := by
  rw [an38Dev_eq, ← (an38_partialV F q 0 hF).fderiv, hd.fderiv, sub_self]

private theorem an38_meanQuad {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F : Q × MPt → MPt) (q : Q) {ρ B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ y ∈ closedBall (0 : MPt) ρ, DifferentiableAt ℂ F (q, y)) (hF0 : F (q, 0) = 0)
    (hb : ∀ y : MPt, ‖y‖ ≤ ρ → ‖an38Dev F (q, y)‖ ≤ B * ‖y‖) (y : MPt) (hy : ‖y‖ ≤ ρ) :
    ‖F (q, y) - y‖ ≤ B * ‖y‖ ^ 2 := by
  have hs : closedBall (0 : MPt) ‖y‖ ⊆ closedBall (0 : MPt) ρ := closedBall_subset_closedBall hy
  have hf : ∀ x ∈ closedBall (0 : MPt) ‖y‖, HasFDerivWithinAt (fun x => F (q, x))
      ((fderiv ℂ F (q, x)).comp (ContinuousLinearMap.inr ℂ Q MPt)) (closedBall (0 : MPt) ‖y‖) x :=
    fun x hx => (an38_partialV F q x (hF x (hs hx))).hasFDerivWithinAt
  have hbd : ∀ x ∈ closedBall (0 : MPt) ‖y‖,
      ‖(fderiv ℂ F (q, x)).comp (ContinuousLinearMap.inr ℂ Q MPt) - ContinuousLinearMap.id ℂ MPt‖ ≤
        B * ‖y‖ := by
    intro x hx
    have hx' : ‖x‖ ≤ ‖y‖ := mem_closedBall_zero_iff.mp hx
    rw [← an38Dev_eq]
    exact (hb x (hx'.trans hy)).trans (mul_le_mul_of_nonneg_left hx' hB)
  have hmv := (convex_closedBall (0 : MPt) ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' hf hbd
    (mem_closedBall_self (norm_nonneg y)) (mem_closedBall_zero_iff.mpr le_rfl)
  rw [hF0, sub_zero, sub_zero, ContinuousLinearMap.id_apply] at hmv
  calc ‖F (q, y) - y‖ ≤ B * ‖y‖ * ‖y‖ := hmv
    _ = B * ‖y‖ ^ 2 := by ring

private theorem an38_quad {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [ProperSpace Q]
    {C A : Set Q} (hC : IsCompact C) (hA : IsOpen A) (hCA : C ⊆ A)
    (I E4 : Q × MPt → MPt) (t : Q × MPt → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hIb : ∀ q ∈ A, ∀ y ∈ ball (0 : MPt) ρ, AnalyticAt ℂ I (q, y))
    (hEb : ∀ q ∈ A, ∀ y ∈ ball (0 : MPt) ρ, AnalyticAt ℂ E4 (q, y))
    (htb : ∀ q ∈ A, ∀ y ∈ ball (0 : MPt) ρ, AnalyticAt ℂ t (q, y))
    (hI0 : ∀ q ∈ A, I (q, 0) = 0) (hE0 : ∀ q ∈ A, E4 (q, 0) = 0)
    (hdI : ∀ q ∈ A, HasFDerivAt (fun x => I (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hdE : ∀ q ∈ A, HasFDerivAt (fun x => E4 (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (ht0 : ∀ q ∈ A, t (q, 0) = 4) :
    ∃ (A₈ : Set Q) (ρ₉ : ℝ), IsOpen A₈ ∧ C ⊆ A₈ ∧ A₈ ⊆ A ∧ 0 < ρ₉ ∧
      ∀ q ∈ A₈, ∀ y : MPt, ‖y‖ < ρ₉ →
        ‖E4 (q, y) - y‖ ≤ ‖y‖ ^ 2 / ρ₉ ∧ ‖I (q, y) - y‖ ≤ ‖y‖ ^ 2 / ρ₉ ∧
        ‖t (q, y) / 4 - 1‖ ≤ ‖y‖ / ρ₉ := by
  obtain ⟨δa, hδa, hKc⟩ := hC.exists_isCompact_cthickening
  obtain ⟨δb, hδb, hKA⟩ := hC.exists_cthickening_subset_open hA hCA
  have hδ : 0 < min δa δb := lt_min hδa hδb
  have hK : IsCompact (cthickening (min δa δb) C) :=
    hKc.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_left _ _) C)
  have hKA' : cthickening (min δa δb) C ⊆ A :=
    (cthickening_mono (min_le_right _ _) C).trans hKA
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hcl : ∀ y ∈ closedBall (0 : MPt) (ρ / 2), y ∈ ball (0 : MPt) ρ := fun y hy =>
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hy) (half_lt_self hρ))
  obtain ⟨B₁, hB₁, hb₁⟩ := an38_linBound hK (an38Dev E4) hρ2.le
    (fun q hq y hy => an38Dev_analyticAt E4 (hEb q (hKA' hq) y (hcl y hy)))
    (fun q hq => an38Dev_zero E4 q (hEb q (hKA' hq) 0 (mem_ball_self hρ)).differentiableAt
      (hdE q (hKA' hq)))
  obtain ⟨B₂, hB₂, hb₂⟩ := an38_linBound hK (an38Dev I) hρ2.le
    (fun q hq y hy => an38Dev_analyticAt I (hIb q (hKA' hq) y (hcl y hy)))
    (fun q hq => an38Dev_zero I q (hIb q (hKA' hq) 0 (mem_ball_self hρ)).differentiableAt
      (hdI q (hKA' hq)))
  obtain ⟨B₃, hB₃, hb₃⟩ := an38_linBound hK (fun w => t w - 4) hρ2.le
    (fun q hq y hy => (htb q (hKA' hq) y (hcl y hy)).fun_sub analyticAt_const)
    (fun q hq => by
      show t (q, 0) - 4 = 0
      rw [ht0 q (hKA' hq), sub_self])
  have hBs : 0 < B₁ + B₂ + B₃ + 1 := by linarith
  have hρ₉ : 0 < min (ρ / 2) (1 / (B₁ + B₂ + B₃ + 1)) := lt_min hρ2 (one_div_pos.mpr hBs)
  refine ⟨thickening (min δa δb) C, min (ρ / 2) (1 / (B₁ + B₂ + B₃ + 1)), isOpen_thickening,
    self_subset_thickening hδ C, (thickening_subset_cthickening _ C).trans hKA', hρ₉, ?_⟩
  intro q hq y hy
  have hqK : q ∈ cthickening (min δa δb) C := thickening_subset_cthickening _ C hq
  have hqA : q ∈ A := hKA' hqK
  have hyρ : ‖y‖ ≤ ρ / 2 := (lt_of_lt_of_le hy (min_le_left _ _)).le
  have hinv : B₁ + B₂ + B₃ + 1 ≤ 1 / min (ρ / 2) (1 / (B₁ + B₂ + B₃ + 1)) :=
    (le_one_div hBs hρ₉).mpr (min_le_right _ _)
  have key : ∀ (B s : ℝ), 0 ≤ s → B ≤ B₁ + B₂ + B₃ + 1 →
      B * s ≤ s / min (ρ / 2) (1 / (B₁ + B₂ + B₃ + 1)) := by
    intro B s hs hB
    calc B * s ≤ (B₁ + B₂ + B₃ + 1) * s := mul_le_mul_of_nonneg_right hB hs
      _ ≤ (1 / min (ρ / 2) (1 / (B₁ + B₂ + B₃ + 1))) * s := mul_le_mul_of_nonneg_right hinv hs
      _ = s / min (ρ / 2) (1 / (B₁ + B₂ + B₃ + 1)) := by ring
  have hdE' : ∀ y ∈ closedBall (0 : MPt) (ρ / 2), DifferentiableAt ℂ E4 (q, y) := fun y hy =>
    (hEb q hqA y (hcl y hy)).differentiableAt
  have hdI' : ∀ y ∈ closedBall (0 : MPt) (ρ / 2), DifferentiableAt ℂ I (q, y) := fun y hy =>
    (hIb q hqA y (hcl y hy)).differentiableAt
  have hE := an38_meanQuad E4 q hB₁ hdE' (hE0 q hqA) (fun y hy => hb₁ q hqK y hy) y hyρ
  have hI := an38_meanQuad I q hB₂ hdI' (hI0 q hqA) (fun y hy => hb₂ q hqK y hy) y hyρ
  have ht : ‖t (q, y) - 4‖ ≤ B₃ * ‖y‖ := hb₃ q hqK y hyρ
  have hsq : 0 ≤ ‖y‖ ^ 2 := by positivity
  refine ⟨hE.trans (key B₁ _ hsq (by linarith)), hI.trans (key B₂ _ hsq (by linarith)), ?_⟩
  have e : t (q, y) / 4 - 1 = (t (q, y) - 4) / 4 := by ring
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [e, norm_div, h4]
  have h3 := key B₃ ‖y‖ (norm_nonneg y) (by linarith)
  linarith [norm_nonneg (t (q, y) - 4)]

private theorem an38s_auxNear {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [ProperSpace P]
    {C A : Set (P × ℂ)} (hC : IsCompact C) (hA : IsOpen A) (hCA : C ⊆ A)
    (I E4 : (P × ℂ) × MPt → MPt) (g : P → ℂ → MetricField) {c ρa : ℝ} (hc : 0 < c)
    (hρa : 0 < ρa)
    (hIb : ∀ q ∈ A, ∀ y ∈ ball (0 : MPt) ρa, AnalyticAt ℂ I (q, y))
    (hEb : ∀ q ∈ A, ∀ y ∈ ball (0 : MPt) ρa, AnalyticAt ℂ E4 (q, y))
    (hg : ∀ q ∈ A, ∀ i j, AnalyticAt ℂ (fun u : P × ℂ × MPt => g u.1 u.2.1 u.2.2 i j)
      (q.1, q.2, 0))
    (hI0 : ∀ q ∈ A, I (q, 0) = 0) (hE0 : ∀ q ∈ A, E4 (q, 0) = 0)
    (hdI : ∀ q ∈ A, HasFDerivAt (fun x => I (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hdE : ∀ q ∈ A, HasFDerivAt (fun x => E4 (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hg0 : ∀ q ∈ A, g q.1 q.2 0 = FixedTangent.metric) :
    ∃ (A₆ : Set (P × ℂ)) (S : Set ((P × ℂ) × MPt)) (r₆ : ℝ), IsOpen A₆ ∧ C ⊆ A₆ ∧ A₆ ⊆ A ∧
      0 < r₆ ∧ IsOpen S ∧ A₆ ×ˢ ball (0 : MPt) r₆ ⊆ S ∧
      AnalyticOnNhd ℂ (fun w : (P × ℂ) × MPt =>
        ∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
          ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1.1 w.1.2) w.2)⁻¹) i j) S ∧
      (∀ w ∈ S, ‖(∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
          ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1.1 w.1.2) w.2)⁻¹) i j) / 4 - 1‖ < 1 / 2) ∧
      (∀ w ∈ S, (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
        (g w.1.1 w.1.2) w.2).det ≠ 0) ∧
      (∀ w ∈ S, w.2 = 0 → (∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
          ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1.1 w.1.2) w.2)⁻¹) i j) = 4) ∧
      (∀ q ∈ A₆, ∀ y ∈ ball (0 : MPt) r₆, ‖I (q, y)‖ < c ∧ ‖E4 (q, y)‖ ≤ 2 * ‖y‖) ∧
      ∀ q ∈ A₆, ∀ y : MPt, ‖y‖ < r₆ →
        ‖E4 (q, y) - y‖ ≤ ‖y‖ ^ 2 / r₆ ∧ ‖I (q, y) - y‖ ≤ ‖y‖ ^ 2 / r₆ ∧
        ‖(∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
          ((ActualNonlinearMetricPullback.pullback (fun x => I (q, x)) (g q.1 q.2) y)⁻¹) i j) / 4 -
            1‖ ≤ ‖y‖ / r₆ := by
  obtain ⟨A₆₀, S, r₆₀, hA₆₀, hCA₆₀, hA₆₀A, hr₆₀, hS, hA₆S₀, hSan, hSb, hSdet, hSmark, hb₀⟩ :=
    an33_auxNear hC hA hCA I E4 g hc (fun q hq => hIb q hq 0 (mem_ball_self hρa))
      (fun q hq => hEb q hq 0 (mem_ball_self hρa)) hg hI0 hE0 hdI hdE hg0
  have hmin : 0 < min ρa r₆₀ := lt_min hρa hr₆₀
  obtain ⟨A₈, ρ₉, hA₈, hCA₈, hA₈A, hρ₉, hquad⟩ := an38_quad hC hA₆₀ hCA₆₀ I E4
    (fun w : (P × ℂ) × MPt => ∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
      ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1.1 w.1.2) w.2)⁻¹) i j)
    hmin
    (fun q hq y hy => hIb q (hA₆₀A hq) y (ball_subset_ball (min_le_left _ _) hy))
    (fun q hq y hy => hEb q (hA₆₀A hq) y (ball_subset_ball (min_le_left _ _) hy))
    (fun q hq y hy => hSan (q, y)
      (hA₆S₀ (Set.mk_mem_prod hq (ball_subset_ball (min_le_right _ _) hy))))
    (fun q hq => hI0 q (hA₆₀A hq)) (fun q hq => hE0 q (hA₆₀A hq))
    (fun q hq => hdI q (hA₆₀A hq)) (fun q hq => hdE q (hA₆₀A hq))
    (fun q hq => hSmark (q, 0) (hA₆S₀ (Set.mk_mem_prod hq (mem_ball_self hr₆₀))) rfl)
  have hr : 0 < min r₆₀ ρ₉ := lt_min hr₆₀ hρ₉
  refine ⟨A₆₀ ∩ A₈, S, min r₆₀ ρ₉, hA₆₀.inter hA₈, fun q hq => ⟨hCA₆₀ hq, hCA₈ hq⟩,
    fun q hq => hA₆₀A hq.1, hr, hS,
    fun w hw => hA₆S₀ ⟨hw.1.1, ball_subset_ball (min_le_left _ _) hw.2⟩, hSan, hSb, hSdet, hSmark,
    fun q hq y hy => hb₀ q hq.1 y (ball_subset_ball (min_le_left _ _) hy), ?_⟩
  intro q hq y hy
  have hy9 : ‖y‖ < ρ₉ := lt_of_lt_of_le hy (min_le_right _ _)
  obtain ⟨h1, h2, h3⟩ := hquad q hq.2 y hy9
  have hle : min r₆₀ ρ₉ ≤ ρ₉ := min_le_right _ _
  have hsq : 0 ≤ ‖y‖ ^ 2 := by positivity
  exact ⟨h1.trans (div_le_div_of_nonneg_left hsq hr hle),
    h2.trans (div_le_div_of_nonneg_left hsq hr hle),
    h3.trans (div_le_div_of_nonneg_left (norm_nonneg y) hr hle)⟩

/-! ### Stored reduction helpers -/

private theorem an12_outerClause_of_an11Domains {k : ℕ} {a : GenerationInput k}
    {W : CartanGenerationWitness k} (B : AnalyticGenerationNormalization k)
    {δ Rd r rg aff δ₁ R₁ η m : ℝ} (hD : B.D = an11Domains δ Rd r rg aff δ₁ R₁ η m)
    (hδ : 0 < δ) (hRd : 1 < Rd) (hr : 0 < r) (hrg : r ≤ rg) (haff : 0 < aff) (hm : 0 < m)
    (hδ₁ : 0 < δ₁) (hR₁ : 1 < R₁) (hη : η < 1)
    (hnear : IsOpen B.nearby ∧ a.retained ⊆ B.nearby ∧ B.nearby ⊆ a.base)
    (hT1 : 1 < B.Tc) (hT2 : B.Tc < W.Tb) : AN49OuterClause a W B := by
  unfold AN49OuterClause
  rw [hD]
  exact ⟨hnear, an38s_an11Domains_hasCommonSkyBuffer hδ hRd hr hrg haff hm, hT1, hT2,
    an38s_an11Domains_storedSkyCore hδ hRd hr hrg haff hδ₁ hR₁ hη,
    an38s_an11Domains_modelSkyIn_chart hδ⟩

private theorem an12_nearby {k : ℕ} {base retained : Set (GenerationParam k)}
    {Tc Tm : ℝ} (hTcTm : Tc ≤ Tm)
    (hbase : IsOpen base) (hret : IsCompact retained) (hsub : retained ⊆ base)
    {A : Set (GenerationParam k × ℂ)} (hA : IsOpen A)
    (hC : retained ×ˢ closedBall (0 : ℂ) Tm ⊆ A) :
    ∃ N : Set (GenerationParam k), IsOpen N ∧ retained ⊆ N ∧ N ⊆ base ∧
      N ×ˢ closedBall (0 : ℂ) Tc ⊆ A := by
  obtain ⟨u, v, hu, _, hCu, hv, huv⟩ :=
    generalized_tube_lemma hret (isCompact_closedBall (0 : ℂ) Tm) hA hC
  refine ⟨u ∩ base, hu.inter hbase, fun x hx => ⟨hCu hx, hsub hx⟩, inter_subset_right, ?_⟩
  rintro ⟨q, e⟩ ⟨hq, he⟩
  exact huv ⟨hq.1, hv (closedBall_subset_closedBall hTcTm he)⟩

private theorem an12_contact_of_flow {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} (hW : IsCartanGenerationWitness P a W)
    {q : GenerationParam k × ℂ} (hq1 : q.1 ∈ a.base) (hq2 : q.2 ∈ closedBall (0 : ℂ) W.Tb)
    {V : Set P9Pt} {M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ} (flowAt : AN9MoserFlowAt P W q V M μ)
    (i : K5Chart) (z : P9Pt) (hz : z ∈ V) :
    μ i (q, z) ≠ 0 ∧ ∀ v : P9Pt,
      generationHilbertFrameSign i *
        hilbertForm (W.metric q.1 q.2) (fun y => W.frame q.1 q.2 y) P.physicalChart i
          (M i (q, z)) (fderiv ℂ (fun w => M i (q, w)) z v) = μ i (q, z) * k5AlphaCLM z v := by
  obtain ⟨_, _, _, _, _, hall⟩ := hW
  obtain ⟨_, _, _, _, _, _, hray, _⟩ := hall q.1 hq1 q.2 hq2
  have hα : an49Forms P W q.1 q.2 = generationRayForms (W.ray q.1 q.2) := by
    rw [hray]
    rfl
  obtain ⟨_, _, hf⟩ := flowAt
  obtain ⟨_, _, hcon, hne, _⟩ := hf i z hz
  refine ⟨hne, fun v => ?_⟩
  have h := hcon v
  rw [← hα] at h
  exact h

private theorem an12_moserBlock {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} (hW : IsCartanGenerationWitness P a W)
    {p : GenerationParam k} (hp : p ∈ a.base) {ε : ℂ} (hε : ε ∈ closedBall (0 : ℂ) W.Tb)
    (M J : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
    (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ)
    (φ₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt) (rest : StoredRayTuple ℂ)
    {nR dR δ Rd r rg aff δ₁ R₁ η m : ℝ} (hn : 0 < nR) (hδn : δ ≤ nR) (hRd : Rd ≤ dR)
    (hm : 0 < m)
    (flat : ∀ i, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
      M i ((p, ε), z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M i ((p, ε), w)) z = fderiv ℂ generationFlatToPhysical z)
    (flowAt : AN9MoserFlowAt P W (p, ε) (k5Tube nR dR) M μ)
    (left : ∀ i, ∀ z ∈ k5Tube δ Rd, J i ((p, ε), M i ((p, ε), z)) = z)
    (phys : ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd), M i ((p, ε), z) ∈ launchPhysicalTube δ₁ R₁)
    (into : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart W.chartRadius c) :
    AN49MoserBlock P W p ε (an11Domains δ Rd r rg aff δ₁ R₁ η m)
      (launchMoserFields M J μ φ₀ rest (p, ε)) := by
  obtain ⟨_, _, _, _, _, hall⟩ := hW
  obtain ⟨_, _, _, _, _, _, hray, _⟩ := hall p hp ε hε
  have hα : an49Forms P W p ε = generationRayForms (W.ray p ε) := by
    rw [hray]
    rfl
  have sub : k5Tube δ Rd ⊆ k5Tube nR dR := fun _ ⟨h0, h1, h3, h2, h4⟩ =>
    ⟨h0.trans_le hδn, h1.trans_le hδn, h3.trans_le hδn, h2.trans_le hRd, h4.trans_le hRd⟩
  obtain ⟨flow, field, hf⟩ := flowAt
  unfold AN49MoserBlock
  refine ⟨?_, an38s_moserInputs_flat M J μ φ₀ rest (p, ε) hn hRd flat, ?_⟩
  · rw [hα]
    exact an38s_prescribedMoser P _ _ M J μ φ₀ rest (p, ε) flow field
      (fun i z hz => ⟨(hf i z (sub hz)).1, (hf i z (sub hz)).2.1⟩)
      (fun i z hz => left i z hz)
      (fun i z hz => ⟨(hf i z (sub hz)).2.2.2.1, (hf i z (sub hz)).2.2.1⟩)
      (fun i z hz _ => phys i z (self_subset_thickening hm _ hz))
      (fun i z hz => (hf i z (sub hz)).2.2.2.2)
  · intro j v hv
    rw [an38s_storedMoser_forward]
    exact into _ (phys j v (self_subset_thickening hm _ hv))

private theorem an22_reassocG {k : ℕ} (v : GenerationParam k × ℂ × (MPt × K5Dir)) :
    AnalyticAt ℂ (fun v : GenerationParam k × ℂ × (MPt × K5Dir) => ((v.1, v.2.1), v.2.2)) v :=
  (analyticAt_fst.prod (analyticAt_fst.comp (f := Prod.snd) analyticAt_snd)).prod
    (analyticAt_snd.comp (f := Prod.snd) analyticAt_snd)

private theorem an22_thickProd {a b m : ℝ} {z : MPt × K5Dir}
    (hz : z ∈ thickening m (ball (0 : MPt) a ×ˢ ball (0 : K5Dir) b)) :
    ‖z.1‖ < a + m ∧ ‖z.2‖ < b + m := by
  obtain ⟨y, ⟨hy1, hy2⟩, hzy⟩ := mem_thickening_iff.mp hz
  rw [mem_ball_zero_iff] at hy1 hy2
  rw [Prod.dist_eq] at hzy
  obtain ⟨d1, d2⟩ := max_lt_iff.mp hzy
  rw [dist_eq_norm] at d1 d2
  have h1 := norm_sub_norm_le z.1 y.1
  have h2 := norm_sub_norm_le z.2 y.2
  exact ⟨by linarith, by linarith⟩

private theorem an22_storedSupplied {k : ℕ} {P : GenerationPresentation}
    {W : CartanGenerationWitness k} {N : Set (GenerationParam k)}
    {A Ω : Set (GenerationParam k × ℂ)} {Tc nR dR δ Rd r rg aff δ₁ R₁ η m : ℝ}
    (M J : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
    (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ)
    (G : ((GenerationParam k × ℂ) × MPt → ℂ) → GenerationParam k × ℂ → StoredRayTuple ℂ)
    (hNA : N ×ˢ closedBall (0 : ℂ) Tc ⊆ A)
    (hμ : ∀ i, AnalyticOnNhd ℂ (μ i) (Ω ×ˢ k5Tube nR dR))
    (hM : ∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR))
    (hne : ∀ i, ∀ w ∈ Ω ×ˢ k5Tube nR dR, μ i w ≠ 0)
    (ha : ∀ q ∈ A, ∀ z ∈ thickening m (k5Tube δ Rd), (q, z) ∈ Ω ×ˢ k5Tube nR dR)
    (hb : ∀ q ∈ A, ∀ i, ∀ w ∈ thickening m (launchPhysicalTube δ₁ R₁), AnalyticAt ℂ (J i) (q, w))
    (hc : ∀ q ∈ A, ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart),
      ∀ x ∈ ball (0 : MPt) r, ∀ v : K5Dir, ‖v‖ < Rd + m →
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
        G dens w.1 (.graph i) w.2) (q, (x, v)) ∧
      ∀ s, AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
        G dens w.1 (.graphDirectionInverse i s) w.2) (q, (x, v)))
    (hd : ∀ q ∈ A, ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart),
      ∀ x ∈ ball (0 : MPt) (2 * rg), ∀ v : K5Dir, ‖v‖ < Rd + m →
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
        G dens w.1 (.graphBeforeEvaluation i) w.2) (q, (x, v))) :
    ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
      m' ≤ rg → ∀ s, AN49SuppliedComponent s →
      StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
        (fun p ε => launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
          (G dens (p, ε)) (p, ε)) s := by
  intro dens r' m' hrr hmm hmg s hs
  have hsub : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc,
      ∀ z ∈ thickening m' (k5Tube δ Rd), ((p, ε), z) ∈ Ω ×ˢ k5Tube nR dR :=
    fun p hp ε hε z hz => ha (p, ε) (hNA (Set.mk_mem_prod hp hε)) z (thickening_mono hmm _ hz)
  cases s with
  | moser i inv q =>
    cases inv
    · exact an38s_componentAnalytic (hM i) hsub q
    · exact an38s_componentAnalytic (U := {w | AnalyticAt ℂ (J i) w}) (fun _ hw => hw)
        (fun p hp ε hε z hz =>
          hb (p, ε) (hNA (Set.mk_mem_prod hp hε)) i z (thickening_mono hmm _ hz)) q
  | moserMultiplier i inv =>
    cases inv
    · exact an38s_scalarComponentAnalytic (hμ i) hsub
    · exact an38s_scalarInvAnalytic (hμ i) (hne i) hsub
  | graph i =>
    intro v hv
    obtain ⟨hp, hε, hx⟩ := hv
    obtain ⟨h1, h2⟩ := an22_thickProd hx
    exact ((hc (v.1, v.2.1) (hNA (Set.mk_mem_prod hp hε)) dens i v.2.2.1
      (mem_ball_zero_iff.mpr (by linarith)) v.2.2.2 (by linarith)).1).comp
      (f := fun v : GenerationParam k × ℂ × (MPt × K5Dir) => ((v.1, v.2.1), v.2.2))
      (an22_reassocG v)
  | graphBeforeEvaluation i =>
    intro v hv
    obtain ⟨hp, hε, hx⟩ := hv
    obtain ⟨h1, h2⟩ := an22_thickProd hx
    exact (hd (v.1, v.2.1) (hNA (Set.mk_mem_prod hp hε)) dens i v.2.2.1
      (mem_ball_zero_iff.mpr (by linarith)) v.2.2.2 (by linarith)).comp
      (f := fun v : GenerationParam k × ℂ × (MPt × K5Dir) => ((v.1, v.2.1), v.2.2))
      (an22_reassocG v)
  | graphDirectionInverse i t =>
    intro v hv
    obtain ⟨hp, hε, hx⟩ := hv
    obtain ⟨h1, h2⟩ := an22_thickProd hx
    exact ((hc (v.1, v.2.1) (hNA (Set.mk_mem_prod hp hε)) dens i v.2.2.1
      (mem_ball_zero_iff.mpr (by linarith)) v.2.2.2 (by linarith)).2 t).comp
      (f := fun v : GenerationParam k × ℂ × (MPt × K5Dir) => ((v.1, v.2.1), v.2.2))
      (an22_reassocG v)
  | contact _ _ _ => exact False.elim hs
  | multiplier _ _ _ => exact False.elim hs
  | evaluation _ _ => exact False.elim hs
  | density _ => exact False.elim hs
  | cauchy _ _ => exact False.elim hs
  | hit _ _ _ => exact False.elim hs
  | hitTime _ _ => exact False.elim hs
  | optical _ _ _ _ _ => exact False.elim hs
  | affine _ _ _ => exact False.elim hs

private theorem an24s_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem an24s_contactMult {k : ℕ} {P : GenerationPresentation}
    {W : CartanGenerationWitness k} {N : Set (GenerationParam k)}
    {A Ω : Set (GenerationParam k × ℂ)} {Tc nR dR δ Rd rg aff δ₁ R₁ η m : ℝ}
    (M J : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
    (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ)
    (G : ((GenerationParam k × ℂ) × MPt → ℂ) → GenerationParam k × ℂ → StoredRayTuple ℂ)
    (hNA : N ×ˢ closedBall (0 : ℂ) Tc ⊆ A)
    (hμ : ∀ i, AnalyticOnNhd ℂ (μ i) (Ω ×ˢ k5Tube nR dR))
    (hne : ∀ i, ∀ w ∈ Ω ×ˢ k5Tube nR dR, μ i w ≠ 0)
    (ha : ∀ q ∈ A, ∀ z ∈ thickening m (k5Tube δ Rd), (q, z) ∈ Ω ×ˢ k5Tube nR dR)
    (hc : ∀ q ∈ A, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt => J j (w.1,
        an49Transition P W w.1.1 w.1.2 i j (M i w))) (q, z) ∧
      (q, J j (q, an49Transition P W q.1 q.2 i j (M i (q, z)))) ∈ Ω ×ˢ k5Tube nR dR ∧
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt =>
        an49Scale P W w.1.1 w.1.2 i j (M i w)) (q, z) ∧
      an49Scale P W q.1 q.2 i j (M i (q, z)) ≠ 0)
    (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ) (hmm : m' ≤ m) (i j : K5Chart) :
    (∀ q, StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
      (fun p ε => launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
        (G dens (p, ε)) (p, ε)) (.contact i j q)) ∧
    componentAnalyticOn (E := P9Pt) N Tc
      ((an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false))
      (fun p ε => an49NormalizedMultiplier (launchMoserFields M J μ
        (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε))
        (an49Transition P W p ε) (an49Scale P W p ε) i j) ∧
    ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ z : P9Pt,
      z ∈ (an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false) →
      an49NormalizedMultiplier (launchMoserFields M J μ
        (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε))
        (an49Transition P W p ε) (an49Scale P W p ε) i j z ≠ 0 := by
  have hS : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc,
      ∀ z ∈ thickening m' (launchOverlapCore δ Rd η i j),
      (p, ε) ∈ A ∧ z ∈ thickening m (launchOverlapCore δ Rd η i j) :=
    fun p hp ε hε z hz => ⟨hNA (Set.mk_mem_prod hp hε), thickening_mono hmm _ hz⟩
  have hgm : ∀ q ∈ A, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt =>
        (generationHilbertFrameSign j / generationHilbertFrameSign i) *
          an49Scale P W w.1.1 w.1.2 i j (M i w) * μ i w *
          (μ j (w.1, J j (w.1, an49Transition P W w.1.1 w.1.2 i j (M i w))))⁻¹) (q, z) ∧
      (generationHilbertFrameSign j / generationHilbertFrameSign i) *
          an49Scale P W q.1 q.2 i j (M i (q, z)) * μ i (q, z) *
          (μ j (q, J j (q, an49Transition P W q.1 q.2 i j (M i (q, z)))))⁻¹ ≠ 0 := by
    intro q hq z hz
    obtain ⟨hJ, hmem, hsc, hscne⟩ := hc q hq i j z hz
    have hzt : (q, z) ∈ Ω ×ˢ k5Tube nR dR :=
      ha q hq z (thickening_subset_of_subset m (fun x hx => hx.1) hz)
    have hμj : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt =>
        μ j (w.1, J j (w.1, an49Transition P W w.1.1 w.1.2 i j (M i w)))) (q, z) :=
      (hμ j _ hmem).comp (f := fun w : (GenerationParam k × ℂ) × P9Pt =>
        (w.1, J j (w.1, an49Transition P W w.1.1 w.1.2 i j (M i w)))) (analyticAt_fst.prod hJ)
    have hnej := hne j _ hmem
    refine ⟨((analyticAt_const.fun_mul hsc).fun_mul (hμ i _ hzt)).fun_mul (hμj.inv hnej), ?_⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (div_ne_zero (an24s_sign_ne j) (an24s_sign_ne i)) hscne) (hne i _ hzt)) (inv_ne_zero hnej)
  refine ⟨fun q => ?_, ?_, ?_⟩
  · exact an38s_componentAnalytic
      (U := {w | AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt =>
        J j (w.1, an49Transition P W w.1.1 w.1.2 i j (M i w))) w}) (fun _ hw => hw)
      (fun p hp ε hε z hz => (hc _ (hS p hp ε hε z hz).1 i j z (hS p hp ε hε z hz).2).1) q
  · exact an38s_scalarComponentAnalytic
      (U := {w | AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt =>
        (generationHilbertFrameSign j / generationHilbertFrameSign i) *
          an49Scale P W w.1.1 w.1.2 i j (M i w) * μ i w *
          (μ j (w.1, J j (w.1, an49Transition P W w.1.1 w.1.2 i j (M i w))))⁻¹) w})
      (fun _ hw => hw)
      (fun p hp ε hε z hz => (hgm _ (hS p hp ε hε z hz).1 z (hS p hp ε hε z hz).2).1)
  · intro p hp ε hε z hz
    exact (hgm _ (hS p hp ε hε z hz).1 z (hS p hp ε hε z hz).2).2

/-- Proof of `T_6_2_an38_stored_supply_v2` (`AN38StoredSupplyOnM an11Domains`). -/
theorem S_6_2_an38_stored_supply_gen_v1_v1
    (chart : T_6_2_an30_chart_supply_gen_v1)
    (branch : T_4_2_sky_branch)
    (glue : T_4_2_sky_glue)
    (est : T_4_2_hit_estimates)
    (atlasSame : T_6_2_moser_overlap_atlas_same) :
    T_6_2_an38_stored_supply_gen_v1 := by
  intro Tc Tm Tb Tin h1Tc hTcTm hTmTb hTbTin P present k a input W hW hTb hTin flowData joint hgeo Ω nR dR M μ hΩ hretΩ hΩsub hn hd hM hμ
    flat flowAt
  let Ω' : Set (GenerationParam k × ℂ) := Ω ∩ {q | q.2 ∈ ball (0 : ℂ) Tb}
  have hΩ' : IsOpen Ω' := hΩ.inter (isOpen_ball.preimage continuous_snd)
  have hretΩ' : a.retained ×ˢ closedBall (0 : ℂ) Tm ⊆ Ω' := fun q hq =>
    ⟨hretΩ ⟨hq.1, closedBall_subset_closedBall hTmTb.le hq.2⟩,
      closedBall_subset_ball hTmTb hq.2⟩
  have hΩ'sub : Ω' ⊆ a.base ×ˢ ball (0 : ℂ) Tin := fun q hq => hΩsub hq.1
  have hM' : ∀ i, AnalyticOnNhd ℂ (M i) (Ω' ×ˢ k5Tube nR dR) := fun i =>
    (hM i).mono (prod_mono inter_subset_left subset_rfl)
  have flat' : ∀ i, ∀ p ∈ Ω', ∀ z ∈ k5Tube nR dR ∩ k5Sky,
      M i (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M i (p, w)) z = fderiv ℂ generationFlatToPhysical z :=
    fun i p hp z hz => flat i p hp.1 z hz
  have contact' : ∀ i, ∀ z ∈ Ω' ×ˢ k5Tube nR dR, μ i z ≠ 0 ∧ ∀ v : P9Pt,
      generationHilbertFrameSign i *
        hilbertForm (W.metric z.1.1 z.1.2) (fun y => W.frame z.1.1 z.1.2 y) P.physicalChart i
          (M i z) (fderiv ℂ (fun w => M i (z.1, w)) z.2 v) = μ i z * k5AlphaCLM z.2 v := by
    rintro i ⟨q, z⟩ ⟨hq, hz⟩
    have hq2 : q.2 ∈ closedBall (0 : ℂ) W.Tb := by
      rw [hTb]
      exact ball_subset_closedBall hq.2
    exact an12_contact_of_flow hW (hΩsub hq.1).1 hq2 (flowAt q hq.1) i z hz
  obtain ⟨A₀, I, E4, ρE, -, -, hρE, hball, hcapAll⟩ :=
    chart Tm Tb Tin (by linarith) hTmTb hTbTin P present k a input W hW hTb hTin flowData joint hgeo Ω' nR dR M μ hΩ' hretΩ' hΩ'sub hn hd hM'
      flat' contact' (fun i => ((hμ i).mono (prod_mono inter_subset_left subset_rfl)).continuousOn)
  obtain ⟨A₁, _δa, _Rda, r₁, _rga, _affa, δ₁a, _R₁a, _ηa, m₁, J₁, G₁, hA₁A₀, -, -, hδ₁Ra, -,
    hGev₁, hA₁, hretA₁, hA₁Ω, -, -, -, -, -, hr₁, -, -, hm₁, hδ₁a, -, -, -, -, -, -, -, -, -, -,
    -, -, hpt₁⟩ := hcapAll 1 one_pos
  have hcen : ∀ q ∈ A₁, I (q, 0) = 0 ∧ E4 (q, 0) = 0 ∧
      HasFDerivAt (fun x => I (q, x)) (ContinuousLinearMap.id ℂ MPt) 0 ∧
      HasFDerivAt (fun x => E4 (q, x)) (ContinuousLinearMap.id ℂ MPt) 0 := by
    intro q hq
    obtain ⟨hev, -, -⟩ := (hpt₁ q hq).2.2.2.2.2 r₁ hr₁ le_rfl m₁ hm₁ le_rfl
      (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) rfl μ (fun q => an49Transition P W q.1 q.2)
    have eI : storedEval (launchMoserFields M J₁ μ (fun q => an49Transition P W q.1 q.2)
        (G₁ (fun _ => (1 : ℂ)) q) q) true = fun x => I (q, x) :=
      funext fun x => (hGev₁ (fun _ => (1 : ℂ)) q x).1
    have eE : storedEval (launchMoserFields M J₁ μ (fun q => an49Transition P W q.1 q.2)
        (G₁ (fun _ => (1 : ℂ)) q) q) false = fun x => E4 (q, x) :=
      funext fun x => (hGev₁ (fun _ => (1 : ℂ)) q x).2
    obtain ⟨h1, h2, h3, h4⟩ := hev.2.1
    rw [eE] at h1 h3
    rw [eI] at h2 h4
    exact ⟨h2, h1, h4, h3⟩
  have hA₁base : ∀ q ∈ A₁, q.1 ∈ a.base ∧ q.2 ∈ ball (0 : ℂ) Tb := fun q hq =>
    ⟨(hΩsub (hA₁Ω hq).1).1, (hA₁Ω hq).2⟩
  have hgm : ∀ q ∈ A₁, ∀ i j, AnalyticAt ℂ (fun u : GenerationParam k × ℂ × MPt =>
      W.metric u.1 u.2.1 u.2.2 i j) (q.1, q.2, 0) := by
    intro q hq i j
    have hT : q.2 ∈ ball (0 : ℂ) W.Tin :=
      ball_subset_ball (show Tb ≤ W.Tin by rw [← hTb]; exact hW.2.1.le) (hA₁base q hq).2
    exact hW.2.2.2.1 i j (q.1, q.2, 0) ⟨(hA₁base q hq).1, hT, mem_ball_self hW.2.2.1⟩
  have hgm0 : ∀ q ∈ A₁, W.metric q.1 q.2 0 = FixedTangent.metric := by
    intro q hq
    have hε : q.2 ∈ closedBall (0 : ℂ) W.Tb := by
      rw [hTb]
      exact ball_subset_closedBall (hA₁base q hq).2
    exact (hW.2.2.2.2.2 q.1 (hA₁base q hq).1 q.2 hε).1.2.2.1
  have hK : IsCompact (a.retained ×ˢ closedBall (0 : ℂ) Tm) :=
    input.2.1.prod (isCompact_closedBall _ _)
  obtain ⟨A₆, S, r₆, hA₆, hretA₆, -, hr₆, hS, hA₆S, hSan, hSb, hSdet, hSmark, hA₆b, hquad⟩ :=
    an38s_auxNear hK hA₁ hretA₁ I E4 W.metric
      (div_pos (hδ₁a.trans_le hδ₁Ra) (by norm_num : (0 : ℝ) < 5)) hρE
      (fun q hq y hy => (hball q (hA₁A₀ hq) y hy).1)
      (fun q hq y hy => (hball q (hA₁A₀ hq) y hy).2.1)
      hgm (fun q hq => (hcen q hq).1) (fun q hq => (hcen q hq).2.1)
      (fun q hq => (hcen q hq).2.2.1) (fun q hq => (hcen q hq).2.2.2) hgm0
  have hρ₆ : 0 < min ρE r₆ := lt_min hρE hr₆
  refine ⟨I, E4, min ρE r₆, hρ₆, ?_⟩
  intro cap hcap
  obtain ⟨A, δ, Rd, r, rg, aff, δ₁, R₁, η, m, J, G, hAA₀, hδ₁c, hδ₁E, hδ₁R, htube, hGev, hA,
    hretA, hAΩ, hδ, hδn, hRd, hRddR, hRd54, hr, hrg, haff, hm, hδ₁, hR₁, hη, hηm, hG, into,
    hR₁cap, hδmn, hRdm, hlam, hdir, hident, himg, hpt⟩ :=
    hcapAll (min cap (min ρE r₆ / 12)) (lt_min hcap (div_pos hρ₆ (by norm_num)))
  have hδ₁c' : δ₁ ≤ cap := hδ₁c.trans (min_le_left _ _)
  have hδ₁E' : 12 * δ₁ ≤ min ρE r₆ := by
    have := hδ₁c.trans (min_le_right _ _)
    linarith
  have hR₁cap' : R₁ ≤ 1 + cap := hR₁cap.trans (by linarith [min_le_left cap (min ρE r₆ / 12)])
  obtain ⟨N, hN, hretN, hNbase, hNA₂⟩ :=
    an12_nearby hTcTm.le input.1 input.2.1 input.2.2.2.1 (hA.inter hA₆) (subset_inter hretA hretA₆)
  have hNA : N ×ˢ closedBall (0 : ℂ) Tc ⊆ A := fun x hx => (hNA₂ hx).1
  have hNA₆ : N ×ˢ closedBall (0 : ℂ) Tc ⊆ A₆ := fun x hx => (hNA₂ hx).2
  let φ₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt :=
    fun q => an49Transition P W q.1 q.2
  refine ⟨N, δ, Rd, min r (min ρE r₆), rg, aff, δ₁, R₁, η, m, J, G, hδ₁c', hδ₁E', hδ₁R, htube,
    fun p hp ε hε y hy => hball (p, ε) (hAA₀ (hNA (Set.mk_mem_prod hp hε))) y
      (ball_subset_ball (min_le_left _ _) hy),
    fun dens p ε x => hGev dens (p, ε) x, hδ, hδn, hRd, hRddR, hRd54, lt_min hr hρ₆,
    (min_le_left _ _).trans hrg, haff,
    hm, hδ₁, hR₁, hη, hηm, fun dens p ε x => hG dens (p, ε) x,
    fun dens p hp ε hε y hy => (hpt (p, ε) (hNA (Set.mk_mem_prod hp hε))).2.2.2.2.1 dens y
      (ball_subset_ball (min_le_left _ _) hy), ?_,
    fun dens r' m' _ hmm _ i j => an24s_contactMult M J μ G hNA
      (fun i => (hμ i).mono (prod_mono inter_subset_left subset_rfl))
      (fun i z hz => (contact' i z hz).1) (fun q hq => (hpt q hq).1.1)
      (fun q hq => (hpt q hq).1.2.2.2.2.2) dens r' m' hmm i j,
    fun dens p hp ε hε i j => (hpt (p, ε) (hNA (Set.mk_mem_prod hp hε))).2.2.2.1
      (fun q => launchMoserFields M J μ φ₀ (G dens q) q)
      (fun e l z => an38s_launchMoserFields_forward M J μ φ₀ (G dens e) e l z) i j, ?_, hR₁cap',
    ?_, ?_, ?_, ?_, ?_,
    fun p hp ε hε y hy => (hA₆b (p, ε) (hNA₆ (Set.mk_mem_prod hp hε)) y
      (mem_ball_zero_iff.mpr (lt_of_lt_of_le hy (min_le_right _ _)))).2,
    min_le_right _ _,
    ⟨S, hS, fun p hp ε hε x hx => hA₆S ⟨hNA₆ (Set.mk_mem_prod hp hε),
      ball_subset_ball (min_le_right _ _) hx⟩, hSan, hSb, hSdet, hSmark⟩,
    fun p hp ε hε x hx => (hA₆b (p, ε) (hNA₆ (Set.mk_mem_prod hp hε)) x
      (ball_subset_ball (min_le_right _ _) hx)).1,
    fun p hp ε hε y hy => by
      obtain ⟨q1, q2, q3⟩ := hquad (p, ε) (hNA₆ (Set.mk_mem_prod hp hε)) y
        (lt_of_lt_of_le hy (min_le_right _ _))
      have hsq : 0 ≤ ‖y‖ ^ 2 := by positivity
      exact ⟨q1.trans (div_le_div_of_nonneg_left hsq hρ₆ (min_le_right _ _)),
        q2.trans (div_le_div_of_nonneg_left hsq hρ₆ (min_le_right _ _)),
        q3.trans (div_le_div_of_nonneg_left (norm_nonneg y) hρ₆ (min_le_right _ _))⟩⟩
  · intro dens r' m' e1 e2 e3 s hs
    exact an22_storedSupplied M J μ G hNA
      (fun i => (hμ i).mono (prod_mono inter_subset_left subset_rfl))
      hM' (fun i z hz => (contact' i z hz).1) (fun q hq => (hpt q hq).1.1)
      (fun q hq => (hpt q hq).1.2.1) (fun q hq => (hpt q hq).1.2.2.1)
      (fun q hq => (hpt q hq).1.2.2.2.1)
      dens r' m' (e1.trans (min_le_left _ _)) e2 e3 s hs
  rotate_left
  · intro dens p hp ε hε i z hz
    rw [an38s_launchMoserFields_forward]
    exact (hpt (p, ε) (hNA (Set.mk_mem_prod hp hε))).2.2.1 i z hz
  · intro dens p hp ε hε i j z hz
    rw [an38s_launchMoserFields_forward]
    exact hdir (p, ε) (hNA (Set.mk_mem_prod hp hε)) i j z hz
  · obtain ⟨lam, hl0, hl⟩ := hlam
    exact ⟨lam, hl0, fun dens p hp ε hε i z hz => hl (p, ε) (hNA (Set.mk_mem_prod hp hε)) i z hz⟩
  · have hbig : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ z ∈ k5Tube nR dR,
        ((p, ε), z) ∈ Ω' ×ˢ k5Tube nR dR :=
      fun p hp ε hε z hz => ⟨hAΩ (hNA (Set.mk_mem_prod hp hε)), hz⟩
    refine ⟨nR, dR, hδmn, hRdm, fun dens p hp ε hε i j z hz => ⟨?_, ?_⟩, fun dens i q => ?_,
      fun dens i => ?_, fun dens p hp ε hε i z hz => ?_⟩
    · exact ((hpt (p, ε) (hNA (Set.mk_mem_prod hp hε))).1.2.2.2.2.2 i j z hz).2.1.2
    · rw [an38s_launchMoserFields_forward, an38s_launchMoserFields_forward]
      exact hident (p, ε) (hNA (Set.mk_mem_prod hp hε)) i j z hz
    · exact an38s_componentAnalytic (hM' i) hbig q
    · exact an38s_scalarComponentAnalytic
        ((hμ i).mono (prod_mono inter_subset_left subset_rfl)) hbig
    · exact (contact' i ((p, ε), z) (hbig p hp ε hε z hz)).1
  · obtain ⟨δ', h0, h1, himg'⟩ := himg
    refine ⟨δ', h0, h1, fun dens p hp ε hε i y hy0 hy1 hy2 hy3 hy4 => ?_⟩
    obtain ⟨z, hz, e1, e2⟩ := himg' (p, ε) (hNA (Set.mk_mem_prod hp hε)) i y hy0 hy1 hy2 hy3 hy4
    exact ⟨z, hz, (an38s_launchMoserFields_forward M J μ φ₀ (G dens (p, ε)) (p, ε) i z).trans e1,
      (an38s_launchMoserFields_inverse M J μ φ₀ (G dens (p, ε)) (p, ε) i y).trans e2⟩
  intro r' hr' hr'r₀ m' hm' hm'm dens hdens hd0 opt bound Gt Ht It Xt Tt comparison
  have hr'r : r' ≤ r := hr'r₀.trans (min_le_left _ _)
  have hr'g : r' ≤ rg := hr'r.trans hrg
  let Y : GenerationParam k → ℂ → StoredRayTuple ℂ :=
    fun p ε => launchMoserFields M J μ φ₀ (G dens (p, ε)) (p, ε)
  let D := an11Domains δ Rd r' rg aff δ₁ R₁ η m'
  let B := an49NormalizerGen P W N Tc D Y opt bound Gt Ht It Xt Tt comparison
  refine ⟨?_, ?_⟩
  · exact an12_outerClause_of_an11Domains B rfl hδ hRd hr' hr'g haff hm' hδ₁ hR₁ hη
      ⟨hN, hretN, hNbase⟩ h1Tc
      (show Tc < W.Tb by rw [hTb]; linarith)
  · intro p hp ε hε
    have hpA : (p, ε) ∈ A := hNA (Set.mk_mem_prod hp hε)
    have hpΩ : (p, ε) ∈ Ω := (hAΩ hpA).1
    have hεTb : ε ∈ closedBall (0 : ℂ) W.Tb := by
      rw [hTb]
      exact closedBall_subset_closedBall (show Tc ≤ Tb by linarith) hε
    obtain ⟨-, left, phys, -, -, blocks⟩ := hpt (p, ε) hpA
    obtain ⟨hev, hgr, hsky⟩ := blocks r' hr' hr'r m' hm' hm'm dens
      (fun x => hdens (p, ε) x) (hd0 (p, ε)) μ φ₀
    have hdata := flowData (p, ε) (hΩsub hpΩ)
    refine ⟨⟨Gt p ε, Ht p ε, It p ε, Xt p ε, Tt p ε, rfl⟩,
      an38s_storedInputs_withOptics (D := D) (Y := Y p ε) (opt p ε) ?_⟩
    unfold AN49StoredInputs
    have moser : AN49MoserBlock P W p ε D (Y p ε) :=
      an12_moserBlock hW (hNbase hp) hεTb M J μ φ₀ (G dens (p, ε)) hn hδn hRddR hm'
        (fun i z hz => flat i (p, ε) hpΩ z hz) (flowAt (p, ε) hpΩ) left
        (fun i z hz => phys i z (thickening_mono hm'm _ hz)) into
    have central : AN49CentralSkyClause D (Y p ε) D.chart (an49Overlap P W p ε)
        (an49Transition P W p ε) (an49PhysSky P W p ε) :=
      an38s_launchCentralSkyClauseOfPhysical atlasSame present branch est (W.metric p ε)
        (W.frame p ε) (W.geodesic p ε) W.radius W.chartRadius W.velocityBound W.timeRadius
        hdata.1 hdata.2 D (show Rd ≤ 2 by linarith) (Y p ε) D.chart (an38s_moserLeft moser.1)
        hev.2.1.2.1
        (fun i z hs h2 h4 =>
          ⟨an38s_an11Domains_modelSkyIn_chart hδ i z ⟨hs, h2, h4⟩,
            (moser.2.1 i z (an38s_an11Domains_modelSkyIn_chart hδ i z ⟨hs, h2, h4⟩) ⟨hs, h2, h4⟩).1⟩)
        hRd
    refine ⟨moser, hev, ⟨hgr.1, hgr.2, central⟩, ?_, hsky⟩
    unfold AN49PhysicalModelBlock
    intro i j z hz
    exact an38s_launchModelPhysicalTransition branch glue P present _ hdata.1 hdata.2 D hRd54
      i j z hz

end ProjectiveTwistorEinsteinGerms.Cards
