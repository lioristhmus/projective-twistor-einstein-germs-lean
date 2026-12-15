module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_curved_alpha_submersion_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_ray_geodesic_frame_identities
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_family
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_2_curved_alpha_submersion_core_v1` (Theorem 8.2 Block CL-C1a)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology

/-! ### Part 0: Scalar curvature identity, general helpers, linear ODE uniqueness, and radial frame uniqueness -/

private lemma clc_hasDerivAt_pi {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕂 (E i)]
    {φ : 𝕂 → ∀ i, E i} {φ' : ∀ i, E i} {x : 𝕂} :
    HasDerivAt φ φ' x ↔ ∀ i, HasDerivAt (fun t => φ t i) (φ' i) x :=
  hasFDerivAtFilter_pi'

private lemma clc_hasDerivWithinAt_pi {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕂 (E i)]
    {φ : 𝕂 → ∀ i, E i} {φ' : ∀ i, E i} {s : Set 𝕂} {x : 𝕂} :
    HasDerivWithinAt φ φ' s x ↔ ∀ i, HasDerivWithinAt (fun t => φ t i) (φ' i) s x :=
  hasFDerivAtFilter_pi'

private lemma clc_hasDerivAt_comp_ofReal_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {f : ℂ → E} {f' : E} {τ : ℂ} {u : ℝ}
    (hf : HasDerivAt f f' ((u : ℂ) * τ)) :
    HasDerivAt (fun w : ℝ => f ((w : ℂ) * τ)) (τ • f') u := by
  have h1 : HasDerivAt (fun w : ℝ => (w : ℂ) * τ) τ u := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const τ
  have hc := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u h1
  change HasDerivAt (fun w : ℝ => f ((w : ℂ) * τ)) ((ContinuousLinearMap.toSpanSingleton ℂ f') τ) u at hc
  rwa [ContinuousLinearMap.toSpanSingleton_apply] at hc

private lemma clc_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 := by
  have hd := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

private lemma clc_metricPair_orth (H E : Matrix Index Index ℂ)
    (hOrth : E.transpose * H * E = FixedTangent.metric) (u v : Point) :
    metricPair H (E.mulVec u) (E.mulVec v) = metricPair FixedTangent.metric u v := by
  unfold metricPair
  calc dotProduct (E.mulVec u) (H.mulVec (E.mulVec v))
      = dotProduct (H.mulVec (E.mulVec v)) (E.mulVec u) := dotProduct_comm _ _
    _ = dotProduct (Matrix.vecMul (H.mulVec (E.mulVec v)) E) u := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (E.transpose.mulVec (H.mulVec (E.mulVec v))) u := by rw [Matrix.mulVec_transpose]
    _ = dotProduct u ((E.transpose * H * E).mulVec v) := by
        rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct u (FixedTangent.metric.mulVec v) := by rw [hOrth]

private lemma clc_mem_O_self {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {i : ι} {x : Fin n → ℂ} (hx : x ∈ U i) : x ∈ O i i := by
  rw [(hA.2.2.1 i).1]; exact hx

private lemma clc_atlasInChart_self {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {i : ι} {x : Fin n → ℂ} (hx : x ∈ U i) :
    AtlasInChart O (i, x) i :=
  clc_mem_O_self hA hx

private lemma clc_matToCLM_analyticAt {α : Type} [Fintype α] [DecidableEq α]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E → Matrix α α ℂ) (q₀ : E)
    (hM : ∀ i j : α, AnalyticAt ℂ (fun q => M q i j) q₀) :
    AnalyticAt ℂ (fun q => (Matrix.toLin' (M q)).toContinuousLinearMap) q₀ := by
  let eCLM : α → α → ((α → ℂ) →L[ℂ] (α → ℂ)) := fun i j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : α => ℂ) j).smulRight (Pi.single i (1 : ℂ))
  have hEq : (fun q => (Matrix.toLin' (M q)).toContinuousLinearMap) =
      fun q => ∑ j : α, ∑ i : α, M q i j • eCLM i j := by
    funext q
    ext v i
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eCLM,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.sum_ite_eq]
  rw [hEq]
  refine Finset.analyticAt_fun_sum _ fun j _ => Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact (hM i j).smul analyticAt_const

private lemma clc_matDet_analyticAt {α : Type} [Fintype α] [DecidableEq α]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E → Matrix α α ℂ) (q₀ : E)
    (hM : ∀ i j : α, AnalyticAt ℂ (fun q => M q i j) q₀) :
    AnalyticAt ℂ (fun q => (M q).det) q₀ := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun k _ => hM (σ k) k)

private lemma clc_matAdj_analyticAt {α : Type} [Fintype α] [DecidableEq α]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : E → Matrix α α ℂ) (q₀ : E)
    (hM : ∀ i j : α, AnalyticAt ℂ (fun q => M q i j) q₀) (i j : α) :
    AnalyticAt ℂ (fun q => Matrix.adjugate (M q) i j) q₀ := by
  simp only [Matrix.adjugate_apply]
  refine clc_matDet_analyticAt (fun q => (M q).updateRow j (Pi.single i 1)) q₀ fun r c => ?_
  simp only [Matrix.updateRow_apply]
  by_cases hrj : r = j
  · simp only [hrj, ↓reduceIte]; exact analyticAt_const
  · simp only [hrj, ↓reduceIte]; exact hM r c

private lemma clc_linear_ode_zero_Icc {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (D : ℝ → S) (C : ℝ) (hC : 0 ≤ C) (hD0 : D 0 = 0)
    (hCont : ContinuousOn D (Set.Icc (0 : ℝ) 1))
    (hDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ d : S, HasDerivWithinAt D d (Set.Icc (0 : ℝ) 1) t ∧ ‖d‖ ≤ C * ‖D t‖) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, D t = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C)
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  let step : ℝ := 1 / ((N + 1 : ℕ) : ℝ)
  have hstep_pos : 0 < step := by positivity
  have hCstep : C * step ≤ 1 / 2 := by
    have h1 : 2 * C < ((N + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [show C * step = C / ((N + 1 : ℕ) : ℝ) by ring]
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hInd : ∀ k : ℕ, k ≤ N + 1 → ∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) * step), D t = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ t ht
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      rw [ht0, hD0]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N + 1 := Nat.le_of_succ_le hk
      have hPrev := ih hk_le
      let a : ℝ := (k : ℝ) * step
      let b : ℝ := ((k + 1 : ℕ) : ℝ) * step
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := by
        dsimp only [a, b]; push_cast; nlinarith
      have hb1 : b ≤ 1 := by
        have hle : ((k + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hk
        dsimp only [b, step]
        rw [mul_one_div, div_le_one hNpos]
        exact hle
      have hSub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨ha0.trans hx.1, hx.2.trans hb1⟩
      have hDa : D a = 0 := hPrev a ⟨ha0, le_rfl⟩
      have hComp : IsCompact (Set.Icc a b) := isCompact_Icc
      have hNonempty : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
      obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
        hComp.exists_isMaxOn hNonempty (hCont.norm.mono hSub)
      let M : ℝ := ‖D t_max‖
      have hBound : ∀ t ∈ Set.Icc a b, ‖D t‖ ≤ M := fun t ht => ht_max ht
      have hMVT : ‖D t_max - D a‖ ≤ (C * M) * ‖t_max - a‖ := by
        apply (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := D) (f' := fun t => if h : t ∈ Set.Icc a b then Classical.choose (hDeriv t (hSub h)) else 0)
          ?_ ?_ ⟨le_rfl, hab⟩ ht_max_mem
        · intro t ht
          simp only [ht, ↓reduceDIte]
          exact (Classical.choose_spec (hDeriv t (hSub ht))).1.mono hSub
        · intro t ht
          simp only [ht, ↓reduceDIte]
          calc ‖Classical.choose (hDeriv t (hSub ht))‖
              ≤ C * ‖D t‖ := (Classical.choose_spec (hDeriv t (hSub ht))).2
            _ ≤ C * M := mul_le_mul_of_nonneg_left (hBound t ht) hC
      have hM_zero : M = 0 := by
        have hdist : ‖t_max - a‖ ≤ step := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_max_mem.1)]
          have hba : b - a = step := by dsimp only [a, b]; push_cast; ring
          linarith [ht_max_mem.2]
        have hM_nn : 0 ≤ M := norm_nonneg _
        have hCM_nn : 0 ≤ C * M := mul_nonneg hC hM_nn
        have h1 : M ≤ (C * M) * step := by
          calc M = ‖D t_max - D a‖ := by rw [hDa, sub_zero]
            _ ≤ (C * M) * ‖t_max - a‖ := hMVT
            _ ≤ (C * M) * step := mul_le_mul_of_nonneg_left hdist hCM_nn
        have h2 : (C * M) * step ≤ (1 / 2) * M := by
          calc (C * M) * step = (C * step) * M := by ring
            _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hCstep hM_nn
        linarith
      intro t ht
      by_cases hta : t ≤ a
      · exact hPrev t ⟨ht.1, hta⟩
      · have ht_ab : t ∈ Set.Icc a b := ⟨le_of_not_ge hta, ht.2⟩
        have hnt : ‖D t‖ ≤ 0 := hM_zero ▸ hBound t ht_ab
        exact norm_eq_zero.mp (le_antisymm hnt (norm_nonneg _))
  intro t ht
  have h1 : ((N + 1 : ℕ) : ℝ) * step = 1 := by
    dsimp only [step]; field_simp
  exact hInd (N + 1) le_rfl t (by rwa [h1])

private lemma clc_radial_frame_unique (hRayId : T_4_1_ray_geodesic_frame_identities)
    (Λ : ℂ) (h : MetricField) (ρ R : ℝ) (E F : Point → Matrix Index Index ℂ)
    (hNorm : IsMarkedNormalEinsteinOn Λ h ρ) (hR : 0 < R)
    (hE : IsRadialFrameOn h ρ E) (hF : IsRadialFrameOn h R F) :
    ∀ x ∈ ball (0 : Point) (min ρ R), E x = F x := by
  intro x hx
  have hxρ : ‖x‖ < ρ := by
    have := mem_ball_zero_iff.mp hx; exact lt_of_lt_of_le this (min_le_left _ _)
  have hxR : ‖x‖ < R := by
    have := mem_ball_zero_iff.mp hx; exact lt_of_lt_of_le this (min_le_right _ _)
  have hNormMin : IsMarkedNormalEinsteinOn Λ h (min ρ R) := by
    refine ⟨lt_min hNorm.1 hR, hNorm.2.1, fun y hy => hNorm.2.2 y ?_⟩
    rw [mem_ball_zero_iff] at hy ⊢; exact lt_of_lt_of_le hy (min_le_left _ _)
  have hEmin : IsRadialFrameOn h (min ρ R) E := by
    refine ⟨hE.1, fun y hy => hE.2 y ?_⟩
    rw [mem_ball_zero_iff] at hy ⊢; exact lt_of_lt_of_le hy (min_le_left _ _)
  have hFmin : IsRadialFrameOn h (min ρ R) F := by
    refine ⟨hF.1, fun y hy => hF.2 y ?_⟩
    rw [mem_ball_zero_iff] at hy ⊢; exact lt_of_lt_of_le hy (min_le_right _ _)
  let D : ℝ → (Index → Index → ℂ) := fun t m k => E ((t : ℂ) • x) m k - F ((t : ℂ) • x) m k
  have hD0 : D 0 = 0 := by
    ext m k
    simp only [D, Complex.ofReal_zero, zero_smul, hE.1, hF.1, sub_self, Pi.zero_apply]
  have ht_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) • x‖ < min ρ R := by
    intro t ht
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hxMin : ‖x‖ < min ρ R := mem_ball_zero_iff.mp hx
    calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < min ρ R := hxMin
  have hPath_hasDeriv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (u : ℂ) • x) x t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa only [one_smul] using h1.smul_const x
  have hConn_cont : ∀ m a b : Index, ContinuousOn
      (fun t : ℝ => connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        ((t : ℂ) • x) a b m) (Set.Icc (0 : ℝ) 1) := by
    intro m a b
    have hInvAna : ∀ y ∈ ball (0 : Point) (min ρ R),
        ∀ i j, AnalyticAt ℂ (fun z => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h z i j) y := by
      intro y hy i j
      have hg := hNormMin.2.2 y hy
      have hDet : (h y).det ≠ 0 := hg.2.1
      have hDetAna : AnalyticAt ℂ (fun z => (h z).det) y := clc_matDet_analyticAt h y hg.1
      have hAdjAna : AnalyticAt ℂ (fun z => Matrix.adjugate (h z) i j) y := clc_matAdj_analyticAt h y hg.1 i j
      have hEq : (fun z => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h z i j) =ᶠ[𝓝 y]
          (fun z => (h z).det⁻¹ * Matrix.adjugate (h z) i j) := by
        filter_upwards [hDetAna.continuousAt.eventually (isOpen_ne.mem_nhds hDet)] with z _
        change (h z)⁻¹ i j = _
        simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      exact ((hDetAna.inv hDet).mul hAdjAna).congr hEq.symm
    have hContPt : ∀ y ∈ ball (0 : Point) (min ρ R),
        ContinuousAt (fun z => connection h
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) z a b m) y := by
      intro y hy
      have hg := hNormMin.2.2 y hy
      have hSum : AnalyticAt ℂ (fun z => ∑ d : Index,
          ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h z m d *
            ((coordPartial a (fun w => h w b d) z + coordPartial b (fun w => h w a d) z -
              coordPartial d (fun w => h w a b) z) / 2)) y := by
        refine Finset.analyticAt_fun_sum _ fun d _ => ?_
        refine (hInvAna y hy m d).mul ?_
        have hp : ∀ (p q r : Index), AnalyticAt ℂ (coordPartial p (fun w => h w q r)) y := by
          intro p q r
          have hfa : AnalyticAt ℂ (fun w => h w q r) y := hg.1 q r
          obtain ⟨ps, rad, hps⟩ := hfa
          have hd : AnalyticAt ℂ (fun z => fderiv ℂ (fun w => h w q r) z (Pi.single p 1)) y := by
            have hd0 := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single p (1 : ℂ))).comp_hasFPowerSeriesOnBall
              hps.fderiv).analyticAt
            simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using hd0
          have hEq : (coordPartial p (fun w => h w q r)) =ᶠ[𝓝 y]
              (fun z => fderiv ℂ (fun w => h w q r) z (Pi.single p 1)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
            exact ActualSpinTaylor.coordPartial_eq_fderiv (fun w => h w q r) z
              ((hNormMin.2.2 z hz).1 q r).differentiableAt p
          exact hd.congr hEq.symm
        exact (((hp a b d).add (hp b a d)).sub (hp d a b)).div analyticAt_const (by norm_num)
      have hConnEq : (fun z => connection h
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) z a b m) =
          (fun z => ∑ d : Index,
            ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h z m d *
              ((coordPartial a (fun w => h w b d) z + coordPartial b (fun w => h w a d) z -
                coordPartial d (fun w => h w a b) z) / 2)) := by
        funext z
        simp only [connection, Matrix.mulVec, dotProduct, CoordinateCurvature.lowerConnection, metricFirst]
      rw [hConnEq]
      exact hSum.continuousAt
    intro t ht
    have hmem : (t : ℂ) • x ∈ ball (0 : Point) (min ρ R) := mem_ball_zero_iff.mpr (ht_in t ht)
    have hc := (hContPt ((t : ℂ) • x) hmem).comp (f := fun u : ℝ => (u : ℂ) • x)
      (hPath_hasDeriv t).continuousAt
    exact hc.continuousWithinAt
  have hBound_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m a b : Index,
      ‖connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        ((t : ℂ) • x) a b m‖ ≤ M := by
    have hEach : ∀ p : Index × Index × Index, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          ((t : ℂ) • x) p.2.1 p.2.2 p.1‖ ≤ M := by
      intro p
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
        (hConn_cont p.1 p.2.1 p.2.2).norm
      exact ⟨‖connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
        ((t₀ : ℂ) • x) p.2.1 p.2.2 p.1‖, norm_nonneg _, fun t ht => ht₀ ht⟩
    choose Mf hMf0 hMf using hEach
    refine ⟨∑ p : Index × Index × Index, Mf p, Finset.sum_nonneg fun p _ => hMf0 p,
      fun t ht m a b => (hMf (m, a, b) t ht).trans
        (Finset.single_le_sum (f := Mf) (fun p _ => hMf0 p) (Finset.mem_univ (m, a, b)))⟩
  obtain ⟨Mconn, hMconn0, hMconn⟩ := hBound_exists
  have hD_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt D (fun m k => -(∑ a : Index, ∑ b : Index,
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          ((t : ℂ) • x) a b m * x a * D t b k)) t := by
    intro t ht
    have ht_lt : ‖(t : ℂ) • x‖ < min ρ R := ht_in t ht
    have hmem : (t : ℂ) • x ∈ ball (0 : Point) (min ρ R) := mem_ball_zero_iff.mpr ht_lt
    have hE_id := (hRayId Λ h (min ρ R) E hNormMin hEmin x (t : ℂ) ht_lt).2
    have hF_id := (hRayId Λ h (min ρ R) F hNormMin hFmin x (t : ℂ) ht_lt).2
    rw [clc_hasDerivAt_pi]
    intro m
    rw [clc_hasDerivAt_pi]
    intro k
    have hEd : HasDerivAt (fun u : ℝ => E ((u : ℂ) • x) m k)
        (fderiv ℂ (fun y => E y m k) ((t : ℂ) • x) x) t := by
      have hf := ((hEmin.2 _ hmem).1 m k).differentiableAt.hasFDerivAt.restrictScalars ℝ
      exact hf.comp_hasDerivAt t (hPath_hasDeriv t)
    have hFd : HasDerivAt (fun u : ℝ => F ((u : ℂ) • x) m k)
        (fderiv ℂ (fun y => F y m k) ((t : ℂ) • x) x) t := by
      have hf := ((hFmin.2 _ hmem).1 m k).differentiableAt.hasFDerivAt.restrictScalars ℝ
      exact hf.comp_hasDerivAt t (hPath_hasDeriv t)
    have hSub := hEd.fun_sub hFd
    have hEqVal : fderiv ℂ (fun y => E y m k) ((t : ℂ) • x) x -
        fderiv ℂ (fun y => F y m k) ((t : ℂ) • x) x =
        -(∑ a : Index, ∑ b : Index,
          connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
            ((t : ℂ) • x) a b m * x a * D t b k) := by
      have hE1 : fderiv ℂ (fun y => E y m k) ((t : ℂ) • x) x =
          -(∑ a : Index, ∑ b : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              ((t : ℂ) • x) a b m * x a * E ((t : ℂ) • x) b k) :=
        eq_neg_of_add_eq_zero_left (hE_id m k)
      have hF1 : fderiv ℂ (fun y => F y m k) ((t : ℂ) • x) x =
          -(∑ a : Index, ∑ b : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              ((t : ℂ) • x) a b m * x a * F ((t : ℂ) • x) b k) :=
        eq_neg_of_add_eq_zero_left (hF_id m k)
      rw [hE1, hF1]
      simp only [D, mul_sub, Finset.sum_sub_distrib]
      ring
    simpa only [D, hEqVal] using hSub
  have hZero := clc_linear_ode_zero_Icc D (16 * Mconn * ‖x‖) (by positivity) hD0
    (fun t ht => (hD_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      refine ⟨_, (hD_deriv t ht).hasDerivWithinAt, ?_⟩
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro m
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      simp only [norm_neg]
      calc ‖∑ a : Index, ∑ b : Index,
            connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              ((t : ℂ) • x) a b m * x a * D t b k‖
          ≤ ∑ a : Index, ∑ b : Index,
            ‖connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
              ((t : ℂ) • x) a b m * x a * D t b k‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
        _ ≤ ∑ _a : Index, ∑ _b : Index, (Mconn * ‖x‖ * ‖D t‖) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [norm_mul, norm_mul]
            have h1 : ‖connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                ((t : ℂ) • x) a b m‖ ≤ Mconn := hMconn t ht m a b
            have h2 : ‖x a‖ ≤ ‖x‖ := norm_le_pi_norm x a
            have h3 : ‖D t b k‖ ≤ ‖D t‖ := (norm_le_pi_norm (D t b) k).trans (norm_le_pi_norm (D t) b)
            exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hMconn0) h3
              (norm_nonneg _) (mul_nonneg hMconn0 (norm_nonneg _))
        _ = 16 * Mconn * ‖x‖ * ‖D t‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            norm_num; ring)
  have hD1 := hZero 1 (right_mem_Icc.mpr zero_le_one)
  ext m k
  have h1 := congrFun (congrFun hD1 m) k
  simp only [D, Complex.ofReal_one, one_smul, Pi.zero_apply] at h1
  exact sub_eq_zero.mp h1

/-! ### Part 2: Spinor-algebra identities and `alphaField` / `alphaFieldNorm` -/

private lemma clc_p1Spinor_eq_alphaPiUp (b : Bool) (ζ : ℂ) (A' : SpinIndex) :
    p1Spinor b ζ A' = (if b then (1 : ℂ) else -1) * alphaPiUp (!b) (-ζ) A' := by
  cases b <;> fin_cases A' <;>
    simp [p1Spinor, p1Hat, alphaPiUp, alphaPiLow, FixedTangent.epsilonUpper,
      FixedTangent.epsilonLower, Fin.sum_univ_two]

private lemma clc_metricPair_alpha_null (c : Bool × Bool) (z : ℂ × ℂ) (A : SpinIndex) :
    metricPair FixedTangent.metric (nullDir c z)
      (fun idx => if idx.1 = A then alphaPiUp (!c.2) (-z.2) idx.2 else 0) = 0 := by
  unfold metricPair Matrix.mulVec dotProduct nullDir
  rcases c with ⟨c₁, c₂⟩
  cases c₁ <;> cases c₂ <;> fin_cases A <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower,
      FixedTangent.epsilonUpper, p1Spinor, p1Hat, alphaPiUp, alphaPiLow]

private lemma clc_toLp_norm_le_two_mul (x : Point) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ ≤ 2 * ‖x‖ := by
  have hSq : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Index, ‖x i‖ ^ 2
        ≤ ∑ _i : Index, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
      _ = (2 * ‖x‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          norm_num; ring
  have h1 : 0 ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * ‖x‖ := by positivity
  nlinarith

private lemma clc_alphaField_eq_sum_norm (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (hDet : (alphaFreeMinor E a p).det ≠ 0) (C : SpinIndex) :
    alphaField h E a C p =
      ∑ A : SpinIndex, (alphaFreeMinor E a p A C) • alphaFieldNorm h E a A p := by
  have hUnit : IsUnit (alphaFreeMinor E a p).det := isUnit_iff_ne_zero.mpr hDet
  have hMul : (alphaFreeMinor E a p)⁻¹ * alphaFreeMinor E a p = 1 :=
    Matrix.nonsing_inv_mul _ hUnit
  unfold alphaFieldNorm
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hTerm : ∀ D : SpinIndex,
      (∑ A : SpinIndex, (alphaFreeMinor E a p A C * (alphaFreeMinor E a p)⁻¹ D A) •
        alphaField h E a D p) = (if D = C then (1 : ℂ) else 0) • alphaField h E a D p := by
    intro D
    rw [← Finset.sum_smul]
    congr 1
    have hEntry := congrFun (congrFun hMul D) C
    simp only [Matrix.mul_apply, Matrix.one_apply] at hEntry
    rw [← hEntry]
    exact Finset.sum_congr rfl fun A _ => mul_comm (alphaFreeMinor E a p A C) _
  simp_rw [hTerm]
  simp

private lemma clc_fderiv_H_alphaField_zero (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ) (a : Bool) (p : Point × ℂ)
    (hDet : (alphaFreeMinor E a p).det ≠ 0)
    (hNormZero : ∀ A : SpinIndex, fderiv ℂ (H a) p (alphaFieldNorm h E a A p) = 0)
    (C : SpinIndex) :
    fderiv ℂ (H a) p (alphaField h E a C p) = 0 := by
  rw [clc_alphaField_eq_sum_norm h E a p hDet C, map_sum]
  exact Finset.sum_eq_zero fun A _ => by rw [map_smul, hNormZero A, smul_zero]

private lemma clc_alphaHorizLift_add (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (v w : Point) :
    alphaHorizLift h E a p (v + w) = alphaHorizLift h E a p v + alphaHorizLift h E a p w := by
  ext
  · rfl
  · simp only [alphaHorizLift, Prod.snd_add, alphaSpinQuad, primedSpinConnDir, Pi.add_apply,
      add_smul, Finset.sum_add_distrib, Matrix.add_apply]
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    ring

private lemma clc_alphaHorizLift_smul (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p : Point × ℂ) (c : ℂ) (v : Point) :
    alphaHorizLift h E a p (c • v) = c • alphaHorizLift h E a p v := by
  ext
  · rfl
  · simp only [alphaHorizLift, Prod.smul_snd, smul_eq_mul, alphaSpinQuad, primedSpinConnDir,
      Pi.smul_apply, mul_smul, ← Finset.smul_sum, Matrix.smul_apply]
    rw [← mul_assoc, mul_comm c, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B' _ => by ring

/-! ### Part 3: Geodesic spinor parallel transport and `H a` constancy along short null geodesics -/

private lemma clc_hit_time_and_path_bounds
    (h : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ) (hHit : IsHitFlowData h F γ ρ₀ R K T)
    {r_s : ℝ} (hr_s : 0 < r_s) (hr_sR : r_s ≤ R)
    {x₀ x₁ : Point} {c : Bool × Bool} {z : ℂ × ℂ} {τ : ℂ}
    (hx₀ : ‖x₀‖ < r_s) (hx₁ : ‖x₁‖ < r_s)
    (hz1 : ‖z.1‖ < 5 / 4) (hz2 : ‖z.2‖ < 5 / 4)
    (hτT : ‖τ‖ < T) (hEnd : γ x₀ ((F x₀).mulVec (nullDir c z)) τ = x₁) :
    let k := (F x₀).mulVec (nullDir c z)
    ‖τ‖ < 3 * r_s ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ x₀ k ((s : ℂ) * τ)‖ < 11 * r_s ∧
      ‖deriv (γ x₀ k) ((s : ℂ) * τ)‖ < 4) := by
  intro k
  have hx₀R : ‖x₀‖ < R := hx₀.trans_le hr_sR
  have hkK : ‖k‖ < K := hHit.2.2.2.2.2.2.2.1 c x₀ z hx₀R (by linarith) (by linarith)
  have hNullBound : ∀ q : Index, ‖nullDir c z q‖ < 2 := by
    intro q
    rcases c with ⟨c₁, c₂⟩
    have h1 : ‖p1Spinor c₁ z.1 q.1‖ < 5 / 4 := by
      unfold p1Spinor; split_ifs <;> norm_num [hz1]
    have h2 : ‖p1Spinor c₂ z.2 q.2‖ < 5 / 4 := by
      unfold p1Spinor; split_ifs <;> norm_num [hz2]
    calc ‖nullDir (c₁, c₂) z q‖ = ‖p1Spinor c₁ z.1 q.1‖ * ‖p1Spinor c₂ z.2 q.2‖ := norm_mul _ _
      _ ≤ (5 / 4) * (5 / 4) := mul_le_mul h1.le h2.le (norm_nonneg _) (by norm_num)
      _ < 2 := by norm_num
  have hkLower : (9 / 10 : ℝ) < ‖k‖ := by
    let p₀ : Index := (p1Hat c.1, p1Hat c.2)
    have hnp₀ : nullDir c z p₀ = 1 := by simp [nullDir, p1Spinor, p₀]
    have hdiff : ‖k p₀ - 1‖ ≤ 8 / 100 := by
      have hEq : k p₀ - 1 = ∑ q : Index, (F x₀ p₀ q - (1 : Matrix Index Index ℂ) p₀ q) * nullDir c z q := by
        simp only [k, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hnp₀]
      rw [hEq]
      calc ‖∑ q : Index, (F x₀ p₀ q - (1 : Matrix Index Index ℂ) p₀ q) * nullDir c z q‖
          ≤ ∑ q : Index, ‖F x₀ p₀ q - (1 : Matrix Index Index ℂ) p₀ q‖ * ‖nullDir c z q‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => (norm_mul _ _).le)
        _ ≤ ∑ _q : Index, (1 / 100 : ℝ) * 2 :=
            Finset.sum_le_sum fun q _ =>
              mul_le_mul ((hHit.2.2.2.2.2.2.2.2.2.2.1 x₀ hx₀R p₀ q).1) (hNullBound q).le
                (norm_nonneg _) (by norm_num)
        _ = 8 / 100 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]; norm_num
    have hkp₀ : (9 / 10 : ℝ) < ‖k p₀‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖k p₀ - 1‖ ≤ ‖k p₀‖ := by
        have := norm_sub_norm_le (1 : ℂ) (1 - k p₀)
        rw [sub_sub_cancel, norm_sub_rev] at this
        exact this
      simp only [norm_one] at htri
      linarith
    exact hkp₀.trans_le (norm_le_pi_norm k p₀)
  have hkUpper : ‖k‖ < 3 := by
    rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 3)]
    intro p
    have hEq : k p = nullDir c z p + ∑ q : Index, (F x₀ p q - (1 : Matrix Index Index ℂ) p q) * nullDir c z q := by
      simp only [k, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hEq]
    have hSum : ‖∑ q : Index, (F x₀ p q - (1 : Matrix Index Index ℂ) p q) * nullDir c z q‖ ≤ 8 / 100 := by
      calc _ ≤ ∑ q : Index, ‖F x₀ p q - (1 : Matrix Index Index ℂ) p q‖ * ‖nullDir c z q‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => (norm_mul _ _).le)
        _ ≤ ∑ _q : Index, (1 / 100 : ℝ) * 2 :=
            Finset.sum_le_sum fun q _ =>
              mul_le_mul ((hHit.2.2.2.2.2.2.2.2.2.2.1 x₀ hx₀R p q).1) (hNullBound q).le
                (norm_nonneg _) (by norm_num)
        _ = 8 / 100 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]; norm_num
    have h1 := norm_add_le (nullDir c z p)
      (∑ q : Index, (F x₀ p q - (1 : Matrix Index Index ℂ) p q) * nullDir c z q)
    linarith [hNullBound p]
  have hDiff_γ : ∀ t : ℂ, ‖t‖ < T → DifferentiableAt ℂ (γ x₀ k) t := by
    intro t ht
    have hFlow := hHit.2.2.2.2.2.2.1.1
    have hOpen : IsOpen (flowDom R K T) := by
      have : flowDom R K T = ball (0 : Point) R ×ˢ (ball (0 : Point) K ×ˢ ball (0 : ℂ) T) := by
        ext ⟨a, b, d⟩; simp [flowDom]
      rw [this]; exact isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
    have hMem : (x₀, k, t) ∈ flowDom R K T := ⟨hx₀R, hkK, ht⟩
    change DifferentiableAt ℂ ((fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) ∘ fun u => (x₀, k, u)) t
    exact (hFlow.differentiableAt (hOpen.mem_nhds hMem)).comp t
      ((differentiableAt_const x₀).prodMk ((differentiableAt_const k).prodMk differentiableAt_id))
  have hRem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(γ x₀ k ((s : ℂ) * τ) - ((s : ℂ) * τ) • k) - x₀‖ ≤ (1 / 100) * ‖τ‖ * s := by
    intro s hs
    let f : ℝ → Point := fun u => γ x₀ k ((u : ℂ) * τ) - ((u : ℂ) * τ) • k
    have hf0 : f 0 = x₀ := by
      simp only [f, Complex.ofReal_zero, zero_mul, zero_smul, sub_zero]
      exact (hHit.2.2.2.2.2.2.1.2 x₀ k hx₀R hkK).1
    have hMVT : ‖f s - f 0‖ ≤ ((1 / 100) * ‖τ‖) * ‖s - 0‖ := by
      apply (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := fun u => τ • (deriv (γ x₀ k) ((u : ℂ) * τ) - k))
        ?_ ?_ (left_mem_Icc.mpr zero_le_one) hs
      · intro u hu
        have huT : ‖(u : ℂ) * τ‖ < T := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
          calc u * ‖τ‖ ≤ 1 * ‖τ‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg τ)
            _ = ‖τ‖ := one_mul _
            _ < T := hτT
        have h1 : HasDerivAt (fun w : ℝ => (w : ℂ) * τ) τ u := by
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
            (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const τ
        have h2 : HasDerivAt (fun w : ℝ => γ x₀ k ((w : ℂ) * τ))
            (τ • deriv (γ x₀ k) ((u : ℂ) * τ)) u :=
          clc_hasDerivAt_comp_ofReal_mul (hDiff_γ _ huT).hasDerivAt
        have h3 : HasDerivAt (fun w : ℝ => ((w : ℂ) * τ) • k) (τ • k) u :=
          h1.smul_const k
        simpa only [f, smul_sub] using (h2.fun_sub h3).hasDerivWithinAt
      · intro u hu
        have huT : ‖(u : ℂ) * τ‖ < T := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
          calc u * ‖τ‖ ≤ 1 * ‖τ‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg τ)
            _ = ‖τ‖ := one_mul _
            _ < T := hτT
        rw [norm_smul]
        have hvel := (hHit.2.2.2.2.2.2.2.2.2.2.2.1 x₀ k ((u : ℂ) * τ) hx₀R hkK huT).1
        calc ‖τ‖ * ‖deriv (γ x₀ k) ((u : ℂ) * τ) - k‖ ≤ ‖τ‖ * (1 / 100) :=
              mul_le_mul_of_nonneg_left hvel (norm_nonneg τ)
          _ = (1 / 100) * ‖τ‖ := by ring
    simpa only [f, hf0, sub_zero, Real.norm_of_nonneg hs.1] using hMVT
  have hτ_bound : ‖τ‖ < 3 * r_s := by
    have h1 := hRem 1 (right_mem_Icc.mpr zero_le_one)
    simp only [Complex.ofReal_one, one_mul, mul_one] at h1
    dsimp only [k] at h1
    rw [hEnd] at h1
    have h2 : ‖τ • k‖ ≤ ‖x₁ - x₀‖ + ‖(x₁ - τ • k) - x₀‖ := by
      calc ‖τ • k‖ = ‖(x₁ - x₀) - ((x₁ - τ • k) - x₀)‖ := by congr 1; abel
        _ ≤ ‖x₁ - x₀‖ + ‖(x₁ - τ • k) - x₀‖ := norm_sub_le _ _
    have h3 : ‖x₁ - x₀‖ < 2 * r_s := by
      calc ‖x₁ - x₀‖ ≤ ‖x₁‖ + ‖x₀‖ := norm_sub_le _ _
        _ < r_s + r_s := add_lt_add hx₁ hx₀
        _ = 2 * r_s := by ring
    rw [norm_smul] at h2
    have h4 : (9 / 10 : ℝ) * ‖τ‖ ≤ ‖τ‖ * ‖k‖ := by
      nlinarith [norm_nonneg τ]
    linarith
  refine ⟨hτ_bound, fun s hs => ?_⟩
  have hsT : ‖(s : ℂ) * τ‖ < T := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖τ‖ ≤ 1 * ‖τ‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg τ)
      _ = ‖τ‖ := one_mul _
      _ < T := hτT
  have hvel := (hHit.2.2.2.2.2.2.2.2.2.2.2.1 x₀ k ((s : ℂ) * τ) hx₀R hkK hsT).1
  refine ⟨?_, ?_⟩
  · have h1 := hRem s hs
    have hEq : γ x₀ k ((s : ℂ) * τ) = x₀ + ((s : ℂ) * τ) • k + ((γ x₀ k ((s : ℂ) * τ) - ((s : ℂ) * τ) • k) - x₀) := by abel
    rw [hEq]
    have htri : ‖x₀ + ((s : ℂ) * τ) • k + ((γ x₀ k ((s : ℂ) * τ) - ((s : ℂ) * τ) • k) - x₀)‖ ≤
        ‖x₀‖ + ‖((s : ℂ) * τ) • k‖ + ‖(γ x₀ k ((s : ℂ) * τ) - ((s : ℂ) * τ) • k) - x₀‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1] at htri
    have hsk : s * ‖τ‖ * ‖k‖ ≤ 3 * r_s * 3 := by
      have hst : s * ‖τ‖ ≤ 3 * r_s := by nlinarith [hs.2, norm_nonneg τ]
      exact mul_le_mul hst hkUpper.le (norm_nonneg _) (by positivity)
    have hr1 : (1 / 100) * ‖τ‖ * s ≤ (1 / 100) * (3 * r_s) := by nlinarith [hs.2, norm_nonneg τ]
    linarith
  · have htri : ‖deriv (γ x₀ k) ((s : ℂ) * τ)‖ ≤ ‖k‖ + ‖deriv (γ x₀ k) ((s : ℂ) * τ) - k‖ := by
      calc ‖deriv (γ x₀ k) ((s : ℂ) * τ)‖ = ‖k + (deriv (γ x₀ k) ((s : ℂ) * τ) - k)‖ := by congr 1; abel
        _ ≤ ‖k‖ + ‖deriv (γ x₀ k) ((s : ℂ) * τ) - k‖ := norm_add_le _ _
    linarith

private lemma clc_geodesic_spinor_transport
    (hLinODE : T_holo_linear_ode_family)
    (h : MetricField) (ρ : ℝ) (E F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ₀ R K T : ℝ)
    (hE : IsRadialFrameOn h ρ E)
    (hHit : IsHitFlowData h F γ ρ₀ R K T)
    (hEF : ∀ x ∈ ball (0 : Point) (min ρ R), E x = F x)
    (hConnAna : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E x m))
    (r_s : ℝ) (hr_s : 0 < r_s) (hr_s1 : r_s ≤ 1 / 100)
    (h11ρ : 11 * r_s < ρ) (h11R : 11 * r_s < R)
    (hConnSmall : ∀ y ∈ ball (0 : Point) (11 * r_s), ∀ m i j : Index,
      ‖frameConnMatrix h E y m i j‖ ≤ 1 / 1000)
    {x₀ x₁ : Point} {c : Bool × Bool} {z : ℂ × ℂ} {τ : ℂ}
    (hx₀ : ‖x₀‖ < r_s) (hx₁ : ‖x₁‖ < r_s)
    (hz1 : ‖z.1‖ < 5 / 4) (hz2 : ‖z.2‖ < 5 / 4)
    (hτT : ‖τ‖ < T) (hEnd : γ x₀ ((F x₀).mulVec (nullDir c z)) τ = x₁) :
    let k := (F x₀).mulVec (nullDir c z)
    let xpath : ℂ → Point := fun t => γ x₀ k (t * τ)
    let vpath : ℂ → Point := fun t => deriv (γ x₀ k) (t * τ)
    ∃ (lamS piS : ℝ → (SpinIndex → ℂ)),
      lamS 0 = p1Spinor c.1 z.1 ∧
      piS 0 = p1Spinor c.2 z.2 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt piS
          (-((τ • primedSpinConnDir h E (xpath (s : ℂ)) (vpath (s : ℂ))).mulVec (piS s)))
          (Set.Icc (0 : ℝ) 1) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        (E (xpath (s : ℂ)))⁻¹.mulVec (vpath (s : ℂ)) = fun idx => lamS s idx.1 * piS s idx.2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        vpath (s : ℂ) = (E (xpath (s : ℂ))).mulVec (fun idx => lamS s idx.1 * piS s idx.2)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        piS s (p1Hat c.2) ≠ 0 ∧ ‖-(piS s (p1Other c.2)) / piS s (p1Hat c.2)‖ < 4 / 3) := by
  intro k xpath vpath
  have hr_sR : r_s ≤ R := by linarith
  have hBounds := clc_hit_time_and_path_bounds h F γ ρ₀ R K T hHit hr_s hr_sR
    hx₀ hx₁ hz1 hz2 hτT hEnd
  have hτ3 : ‖τ‖ < 3 * r_s := hBounds.1
  have hPath := hBounds.2
  have hx₀R : ‖x₀‖ < R := hx₀.trans_le hr_sR
  have hkK : ‖k‖ < K := hHit.2.2.2.2.2.2.2.1 c x₀ z hx₀R (by linarith) (by linarith)
  have hFlowAna : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T) :=
    hHit.2.2.2.2.2.2.2.2.2.1
  have hx_ana : ∀ s ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ xpath (s : ℂ) := by
    intro s hs
    have hsT : ‖(s : ℂ) * τ‖ < T := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [hs.2, norm_nonneg τ]
    have h1 : AnalyticAt ℂ (fun t : ℂ => (x₀, k, t * τ)) (s : ℂ) :=
      analyticAt_const.prod (analyticAt_const.prod (analyticAt_id.mul analyticAt_const))
    exact (hFlowAna (x₀, k, (s : ℂ) * τ) ⟨hx₀R, hkK, hsT⟩).comp_of_eq h1 rfl
  have hv_ana : ∀ s ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ vpath (s : ℂ) := by
    intro s hs
    have hsT : ‖(s : ℂ) * τ‖ < T := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [hs.2, norm_nonneg τ]
    have hγAna : AnalyticAt ℂ (γ x₀ k) ((s : ℂ) * τ) :=
      (hFlowAna (x₀, k, (s : ℂ) * τ) ⟨hx₀R, hkK, hsT⟩).comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    have hdAna : AnalyticAt ℂ (deriv (γ x₀ k)) ((s : ℂ) * τ) := hγAna.deriv
    exact hdAna.comp_of_eq (analyticAt_id.mul analyticAt_const) rfl
  let opA : Unit × ℂ → (SpinIndex → ℂ) →L[ℂ] (SpinIndex → ℂ) := fun p =>
    (Matrix.toLin' (τ • unprimedSpinConnDir h E (xpath p.2) (vpath p.2))).toContinuousLinearMap
  let opB : Unit × ℂ → (SpinIndex → ℂ) →L[ℂ] (SpinIndex → ℂ) := fun p =>
    (Matrix.toLin' (τ • primedSpinConnDir h E (xpath p.2) (vpath p.2))).toContinuousLinearMap
  let opW : Unit × ℂ → Point →L[ℂ] Point := fun p =>
    (Matrix.toLin' (τ • ∑ m : Index, vpath p.2 m • frameConnMatrix h E (xpath p.2) m)).toContinuousLinearMap
  have hMatEntryAna : ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ m i j : Index,
      AnalyticAt ℂ (fun p : Unit × ℂ => frameConnMatrix h E (xpath p.2) m i j) ((), (s : ℂ)) := by
    intro s hs m i j
    have hxball : xpath (s : ℂ) ∈ ball (0 : Point) ρ :=
      mem_ball_zero_iff.mpr ((hPath s hs).1.trans h11ρ)
    have hSnd : AnalyticAt ℂ (Prod.snd : Unit × ℂ → ℂ) ((), (s : ℂ)) := analyticAt_snd
    exact ((hConnAna _ hxball m).1 i j).comp_of_eq ((hx_ana s hs).comp_of_eq hSnd rfl) rfl
  have hvEntryAna : ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ m : Index,
      AnalyticAt ℂ (fun p : Unit × ℂ => vpath p.2 m) ((), (s : ℂ)) := by
    intro s hs m
    have hSnd : AnalyticAt ℂ (Prod.snd : Unit × ℂ → ℂ) ((), (s : ℂ)) := analyticAt_snd
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) m).analyticAt _).comp_of_eq
      ((hv_ana s hs).comp_of_eq hSnd rfl) rfl
  have hOpW_hyp : ∀ p ∈ ({()} : Set Unit), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      AnalyticAt ℂ opW (p, (s : ℂ)) ∧ ‖opW (p, (s : ℂ))‖ ≤ 1 / 2 := by
    rintro ⟨⟩ _ s hs
    refine ⟨clc_matToCLM_analyticAt _ ((), (s : ℂ)) fun i j => ?_, ?_⟩
    · simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun m _ =>
        (hvEntryAna s hs m).mul (hMatEntryAna s hs m i j))
    · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro u
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      change ‖∑ j : Index, (τ * ∑ m : Index, vpath (s : ℂ) m * frameConnMatrix h E (xpath (s : ℂ)) m i j) * u j‖ ≤ _
      have hx11 : xpath (s : ℂ) ∈ ball (0 : Point) (11 * r_s) := mem_ball_zero_iff.mpr (hPath s hs).1
      have hv4 : ‖vpath (s : ℂ)‖ < 4 := (hPath s hs).2
      calc _ ≤ ∑ j : Index, (3 / 100 : ℝ) * (4 * (4 * (1 / 1000))) * ‖u‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul, norm_mul]
            have hsum : ‖∑ m : Index, vpath (s : ℂ) m * frameConnMatrix h E (xpath (s : ℂ)) m i j‖ ≤
                4 * (4 * (1 / 1000)) := by
              calc _ ≤ ∑ m : Index, ‖vpath (s : ℂ) m‖ * ‖frameConnMatrix h E (xpath (s : ℂ)) m i j‖ :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => (norm_mul _ _).le)
                _ ≤ ∑ _m : Index, (4 : ℝ) * (1 / 1000) :=
                    Finset.sum_le_sum fun m _ =>
                      mul_le_mul ((norm_le_pi_norm _ m).trans hv4.le) (hConnSmall _ hx11 m i j)
                        (norm_nonneg _) (by norm_num)
                _ = 4 * (4 * (1 / 1000)) := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                      nsmul_eq_mul]; norm_num
            have hτ30 : ‖τ‖ ≤ 3 / 100 := by linarith
            exact mul_le_mul (mul_le_mul hτ30 hsum (norm_nonneg _) (by norm_num))
              (norm_le_pi_norm u j) (norm_nonneg _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ‖u‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            have := norm_nonneg u; nlinarith
  have hOpA_hyp : ∀ p ∈ ({()} : Set Unit), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      AnalyticAt ℂ opA (p, (s : ℂ)) ∧ ‖opA (p, (s : ℂ))‖ ≤ 1 / 2 := by
    rintro ⟨⟩ _ s hs
    refine ⟨clc_matToCLM_analyticAt _ ((), (s : ℂ)) fun i j => ?_, ?_⟩
    · simp only [unprimedSpinConnDir, unprimedSpinConn, SpinConnectionAlgebra.alpha,
        Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun m _ =>
        (hvEntryAna s hs m).mul (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun c' _ =>
          hMatEntryAna s hs m (i, c') (j, c'))))
    · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro u
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      change ‖∑ j : SpinIndex, (τ * ∑ m : Index, vpath (s : ℂ) m *
        ((1 / 2 : ℂ) * ∑ c' : SpinIndex, frameConnMatrix h E (xpath (s : ℂ)) m (i, c') (j, c'))) * u j‖ ≤ _
      have hx11 : xpath (s : ℂ) ∈ ball (0 : Point) (11 * r_s) := mem_ball_zero_iff.mpr (hPath s hs).1
      have hv4 : ‖vpath (s : ℂ)‖ < 4 := (hPath s hs).2
      calc _ ≤ ∑ j : SpinIndex, (3 / 100 : ℝ) * (4 * (4 * (1 / 1000))) * ‖u‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul, norm_mul]
            have hsum : ‖∑ m : Index, vpath (s : ℂ) m *
                ((1 / 2 : ℂ) * ∑ c' : SpinIndex, frameConnMatrix h E (xpath (s : ℂ)) m (i, c') (j, c'))‖ ≤
                4 * (4 * (1 / 1000)) := by
              refine (norm_sum_le _ _).trans ?_
              calc _ ≤ ∑ _m : Index, (4 : ℝ) * (1 / 1000) := Finset.sum_le_sum fun m _ => by
                    rw [norm_mul, norm_mul]
                    have hc' : ‖(1 / 2 : ℂ)‖ * ‖∑ c' : SpinIndex, frameConnMatrix h E (xpath (s : ℂ)) m (i, c') (j, c')‖ ≤ 1 / 1000 := by
                      have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
                      rw [h1]
                      have h2 : ‖∑ c' : SpinIndex, frameConnMatrix h E (xpath (s : ℂ)) m (i, c') (j, c')‖ ≤ 2 * (1 / 1000) := by
                        calc _ ≤ ∑ c' : SpinIndex, ‖frameConnMatrix h E (xpath (s : ℂ)) m (i, c') (j, c')‖ := norm_sum_le _ _
                          _ ≤ ∑ _c' : SpinIndex, (1 / 1000 : ℝ) := Finset.sum_le_sum fun c' _ => hConnSmall _ hx11 m _ _
                          _ = 2 * (1 / 1000) := by simp [Finset.sum_const]
                      linarith
                    exact mul_le_mul ((norm_le_pi_norm _ m).trans hv4.le) hc' (by positivity) (by norm_num)
                _ = 4 * (4 * (1 / 1000)) := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                      nsmul_eq_mul]; norm_num
            have hτ30 : ‖τ‖ ≤ 3 / 100 := by linarith
            exact mul_le_mul (mul_le_mul hτ30 hsum (norm_nonneg _) (by norm_num))
              (norm_le_pi_norm u j) (norm_nonneg _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ‖u‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have := norm_nonneg u; nlinarith
  have hOpB_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖opB ((), (s : ℂ))‖ ≤ 1 / 500 := by
    intro s hs
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro u
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    change ‖∑ j : SpinIndex, (τ * ∑ m : Index, vpath (s : ℂ) m *
      ((1 / 2 : ℂ) * ∑ c' : SpinIndex, frameConnMatrix h E (xpath (s : ℂ)) m (c', i) (c', j))) * u j‖ ≤ _
    have hx11 : xpath (s : ℂ) ∈ ball (0 : Point) (11 * r_s) := mem_ball_zero_iff.mpr (hPath s hs).1
    have hv4 : ‖vpath (s : ℂ)‖ < 4 := (hPath s hs).2
    calc _ ≤ ∑ j : SpinIndex, (3 / 100 : ℝ) * (4 * (4 * (1 / 1000))) * ‖u‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul, norm_mul]
          have hsum : ‖∑ m : Index, vpath (s : ℂ) m *
              ((1 / 2 : ℂ) * ∑ c' : SpinIndex, frameConnMatrix h E (xpath (s : ℂ)) m (c', i) (c', j))‖ ≤
              4 * (4 * (1 / 1000)) := by
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ _m : Index, (4 : ℝ) * (1 / 1000) := Finset.sum_le_sum fun m _ => by
                  rw [norm_mul, norm_mul]
                  have hc' : ‖(1 / 2 : ℂ)‖ * ‖∑ c' : SpinIndex, frameConnMatrix h E (xpath (s : ℂ)) m (c', i) (c', j)‖ ≤ 1 / 1000 := by
                    have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
                    rw [h1]
                    have h2 : ‖∑ c' : SpinIndex, frameConnMatrix h E (xpath (s : ℂ)) m (c', i) (c', j)‖ ≤ 2 * (1 / 1000) := by
                      calc _ ≤ ∑ c' : SpinIndex, ‖frameConnMatrix h E (xpath (s : ℂ)) m (c', i) (c', j)‖ := norm_sum_le _ _
                        _ ≤ ∑ _c' : SpinIndex, (1 / 1000 : ℝ) := Finset.sum_le_sum fun c' _ => hConnSmall _ hx11 m _ _
                        _ = 2 * (1 / 1000) := by simp [Finset.sum_const]
                    linarith
                  exact mul_le_mul ((norm_le_pi_norm _ m).trans hv4.le) hc' (by positivity) (by norm_num)
              _ = 4 * (4 * (1 / 1000)) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                    nsmul_eq_mul]; norm_num
          have hτ30 : ‖τ‖ ≤ 3 / 100 := by linarith
          exact mul_le_mul (mul_le_mul hτ30 hsum (norm_nonneg _) (by norm_num))
            (norm_le_pi_norm u j) (norm_nonneg _) (by norm_num)
      _ ≤ (1 / 500 : ℝ) * ‖u‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have := norm_nonneg u; nlinarith
  have hOpB_hyp : ∀ p ∈ ({()} : Set Unit), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      AnalyticAt ℂ opB (p, (s : ℂ)) ∧ ‖opB (p, (s : ℂ))‖ ≤ 1 / 2 := by
    rintro ⟨⟩ _ s hs
    refine ⟨clc_matToCLM_analyticAt _ ((), (s : ℂ)) fun i j => ?_,
      (hOpB_bound s hs).trans (by norm_num)⟩
    simp only [primedSpinConnDir, primedSpinConn, SpinConnectionAlgebra.beta,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun m _ =>
      (hvEntryAna s hs m).mul (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun c' _ =>
        hMatEntryAna s hs m (c', i) (c', j))))
  obtain ⟨Ylam, _, hYlam⟩ := hLinODE Unit (SpinIndex → ℂ) {()} opA (p1Spinor c.1 z.1) hOpA_hyp
  obtain ⟨Ypi, _, hYpi⟩ := hLinODE Unit (SpinIndex → ℂ) {()} opB (p1Spinor c.2 z.2) hOpB_hyp
  obtain ⟨Yvec, _, hYvec⟩ := hLinODE Unit Point {()} opW (nullDir c z) hOpW_hyp
  let lamS : ℝ → (SpinIndex → ℂ) := Ylam ()
  let piS : ℝ → (SpinIndex → ℂ) := Ypi ()
  have hLam0 : lamS 0 = p1Spinor c.1 z.1 := (hYlam () rfl).1
  have hLamD := (hYlam () rfl).2.1
  have hPi0 : piS 0 = p1Spinor c.2 z.2 := (hYpi () rfl).1
  have hPiD := (hYpi () rfl).2.1
  have hVecUniq := (hYvec () rfl).2.2
  let wS : ℝ → Point := fun s idx => lamS s idx.1 * piS s idx.2
  have hwS0 : wS 0 = nullDir c z := by
    ext idx; simp only [wS, hLam0, hPi0, nullDir]
  have hwSD : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt wS (-(opW ((), (s : ℂ)) (wS s))) (Set.Icc (0 : ℝ) 1) s := by
    intro s hs
    have hxball : xpath (s : ℂ) ∈ ball (0 : Point) ρ :=
      mem_ball_zero_iff.mpr ((hPath s hs).1.trans h11ρ)
    rw [clc_hasDerivWithinAt_pi]
    intro idx
    have hL1 : HasDerivWithinAt (fun u => lamS u idx.1)
        (-(opA ((), (s : ℂ)) (lamS s)) idx.1) (Set.Icc (0 : ℝ) 1) s :=
      (clc_hasDerivWithinAt_pi.mp (hLamD s hs)) idx.1
    have hP1 : HasDerivWithinAt (fun u => piS u idx.2)
        (-(opB ((), (s : ℂ)) (piS s)) idx.2) (Set.Icc (0 : ℝ) 1) s :=
      (clc_hasDerivWithinAt_pi.mp (hPiD s hs)) idx.2
    have hProd := hL1.fun_mul hP1
    have hEqDeriv : (-(opA ((), (s : ℂ)) (lamS s)) idx.1) * piS s idx.2 +
        lamS s idx.1 * (-(opB ((), (s : ℂ)) (piS s)) idx.2) =
        -(opW ((), (s : ℂ)) (wS s)) idx := by
      have hDecomp : (∑ m : Index, vpath (s : ℂ) m • frameConnMatrix h E (xpath (s : ℂ)) m) =
          SpinConnectionAlgebra.tensorSum (unprimedSpinConnDir h E (xpath (s : ℂ)) (vpath (s : ℂ)))
            (primedSpinConnDir h E (xpath (s : ℂ)) (vpath (s : ℂ))) := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, SpinConnectionAlgebra.tensorSum,
          unprimedSpinConnDir, primedSpinConnDir]
        have hEach : ∀ m : Index, frameConnMatrix h E (xpath (s : ℂ)) m i j =
            unprimedSpinConn h E (xpath (s : ℂ)) m i.1 j.1 * (if i.2 = j.2 then 1 else 0) +
              (if i.1 = j.1 then 1 else 0) * primedSpinConn h E (xpath (s : ℂ)) m i.2 j.2 :=
          fun m => SpinConnectionAlgebra.decomposition_apply _ (hConnAna _ hxball m).2 i j
        simp_rw [hEach, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      simp only [opA, opB, opW, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      rw [hDecomp]
      simp only [SpinConnectionAlgebra.tensorSum, wS, Fintype.sum_prod_type]
      rcases idx with ⟨i₁, i₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> simp [Fin.sum_univ_two] <;> ring
    simpa only [wS, Pi.neg_apply, hEqDeriv] using hProd
  let uS : ℝ → Point := fun s => (E (xpath (s : ℂ)))⁻¹.mulVec (vpath (s : ℂ))
  have hE_inv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (E (xpath (s : ℂ))).det ≠ 0 ∧ (E (xpath (s : ℂ)))⁻¹ * E (xpath (s : ℂ)) = 1 ∧
      E (xpath (s : ℂ)) * (E (xpath (s : ℂ)))⁻¹ = 1 := by
    intro s hs
    have hxball : xpath (s : ℂ) ∈ ball (0 : Point) ρ :=
      mem_ball_zero_iff.mpr ((hPath s hs).1.trans h11ρ)
    have hOrth := (hE.2 _ hxball).2.1
    have hDetE : (E (xpath (s : ℂ))).det ≠ 0 := by
      intro h0
      have hd := congrArg Matrix.det hOrth
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
      exact clc_metric_det_ne_zero hd.symm
    exact ⟨hDetE, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDetE),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDetE)⟩
  have huS0 : uS 0 = nullDir c z := by
    have hx0_ball : x₀ ∈ ball (0 : Point) (min ρ R) :=
      mem_ball_zero_iff.mpr (lt_min (hx₀.trans (by linarith)) hx₀R)
    have hγ0 := (hHit.2.2.2.2.2.2.1.2 x₀ k hx₀R hkK).1
    have hv0 := (hHit.2.2.2.2.2.2.1.2 x₀ k hx₀R hkK).2.1
    have hE0 := (hE_inv 0 (left_mem_Icc.mpr zero_le_one)).2.1
    simp only [uS, xpath, vpath, Complex.ofReal_zero, zero_mul]
    rw [hγ0, hv0]
    simp only [k, ← hEF x₀ hx0_ball, Matrix.mulVec_mulVec]
    simpa only [xpath, Complex.ofReal_zero, zero_mul, hγ0, Matrix.one_mulVec] using
      congrArg (fun M : Matrix Index Index ℂ => M.mulVec (nullDir c z)) hE0
  have huSD : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt uS (-(opW ((), (s : ℂ)) (uS s))) (Set.Icc (0 : ℝ) 1) s := by
    intro s hs
    have hxball : xpath (s : ℂ) ∈ ball (0 : Point) ρ :=
      mem_ball_zero_iff.mpr ((hPath s hs).1.trans h11ρ)
    have hsT : ‖(s : ℂ) * τ‖ < T := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [hs.2, norm_nonneg τ]
    have hE_s := hE_inv s hs
    have hEinv_ana : ∀ i j, AnalyticAt ℂ (fun y => (E y)⁻¹ i j) (xpath (s : ℂ)) := by
      intro i j
      have hEa := (hE.2 _ hxball).1
      have hDetAna : AnalyticAt ℂ (fun y => (E y).det) (xpath (s : ℂ)) :=
        clc_matDet_analyticAt E (xpath (s : ℂ)) hEa
      have hAdjAna : AnalyticAt ℂ (fun y => Matrix.adjugate (E y) i j) (xpath (s : ℂ)) :=
        clc_matAdj_analyticAt E (xpath (s : ℂ)) hEa i j
      have hEq : (fun y => (E y)⁻¹ i j) =ᶠ[𝓝 (xpath (s : ℂ))]
          (fun y => (E y).det⁻¹ * Matrix.adjugate (E y) i j) := by
        filter_upwards [hDetAna.continuousAt.eventually (isOpen_ne.mem_nhds hE_s.1)] with y _
        simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      exact ((hDetAna.inv hE_s.1).mul hAdjAna).congr hEq.symm
    have huS_diff : DifferentiableAt ℝ uS s := by
      rw [differentiableAt_pi]
      intro i
      change DifferentiableAt ℝ (fun t : ℝ => ∑ j : Index, (E (xpath (t : ℂ)))⁻¹ i j * vpath (t : ℂ) j) s
      refine DifferentiableAt.fun_sum fun j _ => ?_
      have h1 : DifferentiableAt ℝ (fun t : ℝ => (E (xpath (t : ℂ)))⁻¹ i j) s :=
        (((hEinv_ana i j).comp (hx_ana s hs)).differentiableAt.restrictScalars ℝ).comp s
          Complex.ofRealCLM.differentiableAt
      have h2 : DifferentiableAt ℝ (fun t : ℝ => vpath (t : ℂ) j) s :=
        ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) j).analyticAt _).comp
          (hv_ana s hs)).differentiableAt.restrictScalars ℝ).comp s Complex.ofRealCLM.differentiableAt
      exact h1.mul h2
    have hProdEq : (fun t : ℝ => (E (xpath (t : ℂ))).mulVec (uS t)) =ᶠ[𝓝 s] (fun t : ℝ => vpath (t : ℂ)) := by
      have hDetAna : AnalyticAt ℂ (fun y => (E y).det) (xpath (s : ℂ)) :=
        clc_matDet_analyticAt E (xpath (s : ℂ)) (hE.2 _ hxball).1
      have hDetCont : ContinuousAt (fun t : ℝ => (E (xpath (t : ℂ))).det) s :=
        ((hDetAna.comp (hx_ana s hs)).continuousAt).comp Complex.ofRealCLM.continuous.continuousAt
      filter_upwards [hDetCont.eventually (isOpen_ne.mem_nhds hE_s.1)] with t ht
      simp only [uS, Matrix.mulVec_mulVec]
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht), Matrix.one_mulVec]
    have hPathD : HasDerivAt (fun t : ℝ => xpath (t : ℂ)) (τ • vpath (s : ℂ)) s := by
      have hγD : HasDerivAt (γ x₀ k) (vpath (s : ℂ)) ((s : ℂ) * τ) := by
        have hFlow := hHit.2.2.2.2.2.2.1.1
        have hOpen : IsOpen (flowDom R K T) := by
          have : flowDom R K T = ball (0 : Point) R ×ˢ (ball (0 : Point) K ×ˢ ball (0 : ℂ) T) := by
            ext ⟨a, b, e'⟩; simp [flowDom]
          rw [this]; exact isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
        have hDiff : DifferentiableAt ℂ (γ x₀ k) ((s : ℂ) * τ) := by
          change DifferentiableAt ℂ ((fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) ∘ fun u => (x₀, k, u)) ((s : ℂ) * τ)
          exact (hFlow.differentiableAt (hOpen.mem_nhds ⟨hx₀R, hkK, hsT⟩)).comp ((s : ℂ) * τ)
            ((differentiableAt_const x₀).prodMk ((differentiableAt_const k).prodMk differentiableAt_id))
        exact hDiff.hasDerivAt
      exact clc_hasDerivAt_comp_ofReal_mul hγD
    have hVpathD : HasDerivAt (fun t : ℝ => vpath (t : ℂ))
        (-(τ • christoffelAction h (xpath (s : ℂ)) (vpath (s : ℂ)) (vpath (s : ℂ)))) s := by
      have hGeo := (hHit.2.2.2.2.2.2.1.2 x₀ k hx₀R hkK).2.2 ((s : ℂ) * τ) hsT
      simpa only [smul_neg] using clc_hasDerivAt_comp_ofReal_mul hGeo
    have hED : ∀ i j, HasDerivAt (fun t : ℝ => E (xpath (t : ℂ)) i j)
        (τ * ∑ m : Index, vpath (s : ℂ) m * ActualMatrixGaugeCurvature.matrixPartial m E (xpath (s : ℂ)) i j) s := by
      intro i j
      have hEa := ((hE.2 _ hxball).1 i j).differentiableAt
      have h1 := (hEa.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hPathD
      change HasDerivAt (fun t : ℝ => E (xpath (t : ℂ)) i j)
        (fderiv ℂ (fun y => E y i j) (xpath (s : ℂ)) (τ • vpath (s : ℂ))) s at h1
      have hEq : fderiv ℂ (fun y => E y i j) (xpath (s : ℂ)) (τ • vpath (s : ℂ)) =
          τ * ∑ m : Index, vpath (s : ℂ) m * ActualMatrixGaugeCurvature.matrixPartial m E (xpath (s : ℂ)) i j := by
        rw [map_smul, smul_eq_mul]
        congr 1
        have hvExp : vpath (s : ℂ) = ∑ m : Index, vpath (s : ℂ) m • Pi.single m (1 : ℂ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hvExp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smul, smul_eq_mul]
        congr 1
        exact (ActualSpinTaylor.coordPartial_eq_fderiv (fun y => E y i j) (xpath (s : ℂ)) hEa m).symm
      exact hEq ▸ h1
    have hLHSD : HasDerivAt (fun t : ℝ => (E (xpath (t : ℂ))).mulVec (uS t))
        ((τ • ∑ m : Index, vpath (s : ℂ) m • ActualMatrixGaugeCurvature.matrixPartial m E (xpath (s : ℂ))).mulVec (uS s) +
          (E (xpath (s : ℂ))).mulVec (deriv uS s)) s := by
      rw [clc_hasDerivAt_pi]
      intro i
      change HasDerivAt (fun t : ℝ => ∑ j : Index, E (xpath (t : ℂ)) i j * uS t j) _ s
      have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hED i j).fun_mul ((clc_hasDerivAt_pi.mp huS_diff.hasDerivAt) j)
      have hEq : (∑ j : Index, ((τ * ∑ m : Index, vpath (s : ℂ) m *
            ActualMatrixGaugeCurvature.matrixPartial m E (xpath (s : ℂ)) i j) * uS s j +
            E (xpath (s : ℂ)) i j * deriv uS s j)) =
          ((τ • ∑ m : Index, vpath (s : ℂ) m • ActualMatrixGaugeCurvature.matrixPartial m E (xpath (s : ℂ))).mulVec (uS s) +
            (E (xpath (s : ℂ))).mulVec (deriv uS s)) i := by
        simp only [Finset.sum_add_distrib, Pi.add_apply, Matrix.mulVec, dotProduct,
          Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      simpa only [hEq] using hSum
    have hEqD := (hLHSD.congr_of_eventuallyEq hProdEq.symm).unique hVpathD
    have hDerivEq : deriv uS s = -(opW ((), (s : ℂ)) (uS s)) := by
      have hChr : christoffelAction h (xpath (s : ℂ)) (vpath (s : ℂ)) (vpath (s : ℂ)) =
          (∑ m : Index, vpath (s : ℂ) m • (coordConnMatrix h (xpath (s : ℂ)) m * E (xpath (s : ℂ)))).mulVec (uS s) := by
        have hEv : (E (xpath (s : ℂ))).mulVec (uS s) = vpath (s : ℂ) := hProdEq.self_of_nhds
        ext r
        simp only [christoffelAction, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.mul_apply, coordConnMatrix, Matrix.of_apply, smul_eq_mul]
        calc ∑ m : Index, ∑ c' : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (xpath (s : ℂ)) m c' r * vpath (s : ℂ) m * vpath (s : ℂ) c'
            = ∑ m : Index, ∑ c' : Index,
              connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                (xpath (s : ℂ)) m c' r * vpath (s : ℂ) m * ∑ j : Index, E (xpath (s : ℂ)) c' j * uS s j := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c' _ => ?_
              rw [← hEv]; rfl
          _ = ∑ j : Index, (∑ m : Index, vpath (s : ℂ) m *
                ∑ c' : Index, connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
                  (xpath (s : ℂ)) m c' r * E (xpath (s : ℂ)) c' j) * uS s j := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ =>
                Finset.sum_congr rfl fun c' _ => by ring
      have hE_du : (E (xpath (s : ℂ))).mulVec (deriv uS s) =
          -(E (xpath (s : ℂ))).mulVec (opW ((), (s : ℂ)) (uS s)) := by
        have h1 : (E (xpath (s : ℂ))).mulVec (deriv uS s) =
            -(τ • christoffelAction h (xpath (s : ℂ)) (vpath (s : ℂ)) (vpath (s : ℂ))) -
            (τ • ∑ m : Index, vpath (s : ℂ) m • ActualMatrixGaugeCurvature.matrixPartial m E (xpath (s : ℂ))).mulVec (uS s) :=
          eq_sub_of_add_eq' hEqD
        rw [h1, hChr]
        change -(τ • ((∑ m : Index, vpath (s : ℂ) m • (coordConnMatrix h (xpath (s : ℂ)) m * E (xpath (s : ℂ)))).mulVec (uS s))) -
            (τ • ∑ m : Index, vpath (s : ℂ) m • ActualMatrixGaugeCurvature.matrixPartial m E (xpath (s : ℂ))).mulVec (uS s) =
            -(E (xpath (s : ℂ))).mulVec ((τ • ∑ m : Index, vpath (s : ℂ) m • frameConnMatrix h E (xpath (s : ℂ)) m).mulVec (uS s))
        conv_rhs => rw [Matrix.mulVec_mulVec, Matrix.mul_smul, Finset.mul_sum]
        have hTerm : ∀ m : Index, E (xpath (s : ℂ)) * (vpath (s : ℂ) m • frameConnMatrix h E (xpath (s : ℂ)) m) =
            vpath (s : ℂ) m • (ActualMatrixGaugeCurvature.matrixPartial m E (xpath (s : ℂ)) +
              coordConnMatrix h (xpath (s : ℂ)) m * E (xpath (s : ℂ))) := by
          intro m
          rw [Matrix.mul_smul]
          congr 1
          unfold frameConnMatrix
          rw [← Matrix.mul_assoc, hE_s.2.2, Matrix.one_mul]
        simp_rw [hTerm, smul_add, Finset.sum_add_distrib, smul_add, Matrix.add_mulVec, Matrix.smul_mulVec]
        abel
      have hMul := congrArg (fun v => (E (xpath (s : ℂ)))⁻¹.mulVec v) hE_du
      simp only [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hE_s.2.1, Matrix.one_mulVec] at hMul
      exact hMul
    rw [← hDerivEq]
    exact huS_diff.hasDerivAt.hasDerivWithinAt
  have hu_eq_w : ∀ s ∈ Set.Icc (0 : ℝ) 1, uS s = wS s := fun s hs =>
    (hVecUniq uS huS0 huSD s hs).trans (hVecUniq wS hwS0 hwSD s hs).symm
  have hPiCont : ContinuousOn piS (Set.Icc (0 : ℝ) 1) :=
    fun s hs => (hPiD s hs).continuousWithinAt
  obtain ⟨s_max, hs_max_mem, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hPiCont.norm
  have hPi_mvt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖piS s - piS 0‖ ≤ (1 / 500) * ‖piS s_max‖ := by
    intro s hs
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := piS) (f' := fun t => -(opB ((), (t : ℂ)) (piS t)))
      (fun t ht => hPiD t ht)
      (fun t ht => by
        rw [norm_neg]
        calc ‖opB ((), (t : ℂ)) (piS t)‖ ≤ ‖opB ((), (t : ℂ))‖ * ‖piS t‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 500) * ‖piS s_max‖ :=
              mul_le_mul (hOpB_bound t ht) (hs_max ht) (norm_nonneg _) (by norm_num))
      (left_mem_Icc.mpr zero_le_one) hs
    have hs1 : ‖s - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_of_nonneg hs.1]; exact hs.2
    calc ‖piS s - piS 0‖ ≤ (1 / 500) * ‖piS s_max‖ * ‖s - 0‖ := h1
      _ ≤ (1 / 500) * ‖piS s_max‖ * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = (1 / 500) * ‖piS s_max‖ := mul_one _
  have hPi0_norm : ‖piS 0‖ < 5 / 4 := by
    rw [hPi0, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 5 / 4)]
    intro i; unfold p1Spinor; split_ifs <;> norm_num [hz2]
  have hPi_max : ‖piS s_max‖ ≤ 2 * ‖piS 0‖ := by
    have h1 := hPi_mvt s_max hs_max_mem
    have h2 : ‖piS s_max‖ ≤ ‖piS 0‖ + ‖piS s_max - piS 0‖ := by
      calc ‖piS s_max‖ = ‖piS 0 + (piS s_max - piS 0)‖ := by congr 1; abel
        _ ≤ ‖piS 0‖ + ‖piS s_max - piS 0‖ := norm_add_le _ _
    linarith [norm_nonneg (piS 0)]
  have hPi_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖piS s - piS 0‖ < 1 / 200 := by
    intro s hs
    calc ‖piS s - piS 0‖ ≤ (1 / 500) * ‖piS s_max‖ := hPi_mvt s hs
      _ ≤ (1 / 500) * (2 * ‖piS 0‖) := mul_le_mul_of_nonneg_left hPi_max (by norm_num)
      _ < (1 / 500) * (2 * (5 / 4)) := by linarith
      _ = 1 / 200 := by norm_num
  have hPiHatNZ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      piS s (p1Hat c.2) ≠ 0 ∧ ‖-(piS s (p1Other c.2)) / piS s (p1Hat c.2)‖ < 4 / 3 := by
    intro s hs
    have hd := hPi_diff s hs
    have h0hat : piS 0 (p1Hat c.2) = 1 := by simp [hPi0, p1Spinor]
    have h0oth : piS 0 (p1Other c.2) = z.2 := by
      cases hc2 : c.2 <;> simp [hPi0, p1Spinor, p1Hat, p1Other, hc2]
    have hhat : ‖piS s (p1Hat c.2) - 1‖ < 1 / 200 := by
      rw [← h0hat]; exact (norm_le_pi_norm (piS s - piS 0) (p1Hat c.2)).trans_lt hd
    have hhat_ge : (199 / 200 : ℝ) < ‖piS s (p1Hat c.2)‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖piS s (p1Hat c.2) - 1‖ ≤ ‖piS s (p1Hat c.2)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (1 - piS s (p1Hat c.2))
        rw [sub_sub_cancel, norm_sub_rev] at this; exact this
      simp only [norm_one] at htri; linarith
    have hoth : ‖piS s (p1Other c.2)‖ < 251 / 200 := by
      have h1 : ‖piS s (p1Other c.2) - z.2‖ < 1 / 200 := by
        rw [← h0oth]; exact (norm_le_pi_norm (piS s - piS 0) (p1Other c.2)).trans_lt hd
      have htri : ‖piS s (p1Other c.2)‖ ≤ ‖z.2‖ + ‖piS s (p1Other c.2) - z.2‖ := by
        calc ‖piS s (p1Other c.2)‖ = ‖z.2 + (piS s (p1Other c.2) - z.2)‖ := by congr 1; abel
          _ ≤ ‖z.2‖ + ‖piS s (p1Other c.2) - z.2‖ := norm_add_le _ _
      linarith
    refine ⟨norm_pos_iff.mp (by linarith), ?_⟩
    rw [norm_div, norm_neg, div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨lamS, piS, hLam0, hPi0, fun s hs => hPiD s hs, hu_eq_w, fun s hs => ?_, hPiHatNZ⟩
  change vpath (s : ℂ) = (E (xpath (s : ℂ))).mulVec (wS s)
  rw [← hu_eq_w s hs]
  simp only [uS, Matrix.mulVec_mulVec, (hE_inv s hs).2.2, Matrix.one_mulVec]

private lemma clc_geodesic_H_const
    (hLinODE : T_holo_linear_ode_family)
    (h : MetricField) (ρ : ℝ) (E F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ₀ R K T R₀ r R₀' : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hE : IsRadialFrameOn h ρ E)
    (hHit : IsHitFlowData h F γ ρ₀ R K T)
    (hEF : ∀ x ∈ ball (0 : Point) (min ρ R), E x = F x)
    (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    (hConnAna : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E x m))
    (hFreeDet : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀' → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0)
    (r_s : ℝ) (hr_s : 0 < r_s) (hr_s1 : r_s ≤ 1 / 100)
    (hr_s2 : 11 * r_s < min ρ (min R (min R₀ (min R₀' (r / 3)))))
    (hr_sT : 3 * r_s < T)
    (hConnSmall : ∀ y ∈ ball (0 : Point) (11 * r_s), ∀ m i j : Index,
      ‖frameConnMatrix h E y m i j‖ ≤ 1 / 1000)
    {x₀ x₁ : Point} {c d : Bool × Bool} {z w : ℂ × ℂ} {s_hit τ : ℂ}
    (hx₀ : ‖x₀‖ < r_s) (hx₁ : ‖x₁‖ < r_s)
    (hz1 : ‖z.1‖ < 5 / 4) (hz2 : ‖z.2‖ < 5 / 4)
    (_hw1 : ‖w.1‖ < 5 / 4) (hw2 : ‖w.2‖ < 5 / 4)
    (hsNZ : s_hit ≠ 0) (hτT : ‖τ‖ < T)
    (hEnd : γ x₀ ((F x₀).mulVec (nullDir c z)) τ = x₁)
    (hVelEnd : deriv (γ x₀ ((F x₀).mulVec (nullDir c z))) τ =
      s_hit • (F x₁).mulVec (nullDir d w)) :
    AtlasSame O3 φ3 (!c.2, H (!c.2) (x₀, -z.2)) (!d.2, H (!d.2) (x₁, -w.2)) ∧
    (d.2 = c.2 → H (!c.2) (x₀, -z.2) = H (!c.2) (x₁, -w.2)) := by
  have h11ρ : 11 * r_s < ρ := hr_s2.trans_le (min_le_left _ _)
  have h11R : 11 * r_s < R := hr_s2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h11R₀' : 11 * r_s < R₀' := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h11r : 11 * r_s < r / 3 := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hr_sR : r_s ≤ R := by linarith
  have hBounds := clc_hit_time_and_path_bounds h F γ ρ₀ R K T hHit hr_s hr_sR
    hx₀ hx₁ hz1 hz2 hτT hEnd
  let k : Point := (F x₀).mulVec (nullDir c z)
  let xpath : ℂ → Point := fun t => γ x₀ k (t * τ)
  let vpath : ℂ → Point := fun t => deriv (γ x₀ k) (t * τ)
  have hτ3 : ‖τ‖ < 3 * r_s := hBounds.1
  have hPath := hBounds.2
  have hx₀R : ‖x₀‖ < R := hx₀.trans_le hr_sR
  have hkK : ‖k‖ < K := hHit.2.2.2.2.2.2.2.1 c x₀ z hx₀R (by linarith) (by linarith)
  obtain ⟨lamS, piS, _, hPi0, hPiD, hu_eq_w, hv_eq_E, hPiHatNZ⟩ :=
    clc_geodesic_spinor_transport hLinODE h ρ E F γ ρ₀ R K T hE hHit hEF hConnAna
      r_s hr_s hr_s1 h11ρ h11R hConnSmall hx₀ hx₁ hz1 hz2 hτT hEnd
  let a₀ : Bool := !c.2
  let ζS : ℝ → ℂ := fun s => -(piS s (p1Other c.2)) / (piS s (p1Hat c.2))
  have hPi_prop : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ A' : SpinIndex,
      piS s A' = ((if c.2 then (1 : ℂ) else -1) * piS s (p1Hat c.2)) * alphaPiUp a₀ (ζS s) A' := by
    intro s hs A'
    have hnz := (hPiHatNZ s hs).1
    cases hc2 : c.2 <;> fin_cases A' <;>
      simp [a₀, ζS, hc2, p1Hat, p1Other, alphaPiUp, alphaPiLow, FixedTangent.epsilonUpper,
        FixedTangent.epsilonLower, Fin.sum_univ_two] at hnz ⊢ <;> field_simp [hnz]
  rcases hQuot.2.2.2.2.2.2.1 with ⟨rH, hrH_gt, _, hH_props⟩
  have hH_const_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => H a₀ (xpath (u : ℂ), ζS u)) 0 (Set.Icc (0 : ℝ) 1) s := by
    intro s hs
    have hnz := (hPiHatNZ s hs).1
    have hζ_lt := (hPiHatNZ s hs).2
    have hx_lt := (hPath s hs).1
    have hsT : ‖(s : ℂ) * τ‖ < T := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [hs.2, norm_nonneg τ]
    have hPathD : HasDerivWithinAt (fun u : ℝ => xpath (u : ℂ)) (τ • vpath (s : ℂ)) (Set.Icc (0 : ℝ) 1) s := by
      have hFlow := hHit.2.2.2.2.2.2.1.1
      have hOpen : IsOpen (flowDom R K T) := by
        have : flowDom R K T = ball (0 : Point) R ×ˢ (ball (0 : Point) K ×ˢ ball (0 : ℂ) T) := by
          ext ⟨a, b, e'⟩; simp [flowDom]
        rw [this]; exact isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
      have hDiff : DifferentiableAt ℂ (γ x₀ k) ((s : ℂ) * τ) := by
        change DifferentiableAt ℂ ((fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) ∘ fun u => (x₀, k, u)) ((s : ℂ) * τ)
        exact (hFlow.differentiableAt (hOpen.mem_nhds ⟨hx₀R, hkK, hsT⟩)).comp ((s : ℂ) * τ)
          ((differentiableAt_const x₀).prodMk ((differentiableAt_const k).prodMk differentiableAt_id))
      exact (clc_hasDerivAt_comp_ofReal_mul hDiff.hasDerivAt).hasDerivWithinAt
    have hζD : HasDerivWithinAt ζS
        ((if a₀ then -1 else 1) * alphaSpinQuad (primedSpinConnDir h E (xpath (s : ℂ)) (τ • vpath (s : ℂ))) a₀ (ζS s))
        (Set.Icc (0 : ℝ) 1) s := by
      have hOthD := (clc_hasDerivWithinAt_pi.mp (hPiD s hs)) (p1Other c.2)
      have hHatD := (clc_hasDerivWithinAt_pi.mp (hPiD s hs)) (p1Hat c.2)
      have hQuotD := hOthD.fun_neg.fun_div hHatD hnz
      have hEqVal : ((-( -((τ • primedSpinConnDir h E (xpath (s : ℂ)) (vpath (s : ℂ))).mulVec (piS s)) (p1Other c.2)) * piS s (p1Hat c.2) -
          (-piS s (p1Other c.2)) * (-((τ • primedSpinConnDir h E (xpath (s : ℂ)) (vpath (s : ℂ))).mulVec (piS s)) (p1Hat c.2))) /
          piS s (p1Hat c.2) ^ 2) =
          (if a₀ then -1 else 1) *
            alphaSpinQuad (primedSpinConnDir h E (xpath (s : ℂ)) (τ • vpath (s : ℂ))) a₀ (ζS s) := by
        let B : Matrix SpinIndex SpinIndex ℂ := primedSpinConnDir h E (xpath (s : ℂ)) (vpath (s : ℂ))
        have hBτ : primedSpinConnDir h E (xpath (s : ℂ)) (τ • vpath (s : ℂ)) = τ • B := by
          ext i j; simp only [primedSpinConnDir, Pi.smul_apply, smul_eq_mul, B,
            Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [hBτ]
        have hBop : ∀ idx, (τ • B).mulVec (piS s) idx = τ * (B.mulVec (piS s)) idx := fun idx => by
          simp [Matrix.smul_mulVec]
        change ((-( -((τ • B).mulVec (piS s)) (p1Other c.2)) * piS s (p1Hat c.2) -
          (-piS s (p1Other c.2)) * (-((τ • B).mulVec (piS s)) (p1Hat c.2))) /
          piS s (p1Hat c.2) ^ 2) = _
        rw [hBop, hBop]
        cases hc2 : c.2 <;>
          simp [a₀, hc2, p1Hat, p1Other, ζS, alphaSpinQuad, alphaPiLow, alphaPiUp,
            FixedTangent.epsilonUpper, FixedTangent.epsilonLower, Matrix.mulVec, dotProduct,
            Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two] at hnz ⊢ <;>
          (field_simp [hnz]; ring)
      dsimp only [xpath, vpath, k] at hEqVal
      simpa only [ζS, xpath, vpath, k, Pi.neg_apply, hEqVal] using hQuotD
    have hPairD : HasDerivWithinAt (fun u : ℝ => (xpath (u : ℂ), ζS u))
        (alphaHorizLift h E a₀ (xpath (s : ℂ), ζS s) (τ • vpath (s : ℂ))) (Set.Icc (0 : ℝ) 1) s :=
      hPathD.prodMk hζD
    have hMemDom : (xpath (s : ℂ), ζS s) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_zero_iff.mpr (hx_lt.trans (h11r.trans (by linarith))),
        mem_ball_zero_iff.mpr (hζ_lt.trans (by norm_num))⟩
    have hHDiff : DifferentiableAt ℂ (H a₀) (xpath (s : ℂ), ζS s) :=
      ((hH_props a₀).1 _ hMemDom).differentiableAt
    have hCompD := (hHDiff.hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt s hPairD
    change HasDerivWithinAt (fun u : ℝ => H a₀ (xpath (u : ℂ), ζS u))
      (fderiv ℂ (H a₀) (xpath (s : ℂ), ζS s)
        (alphaHorizLift h E a₀ (xpath (s : ℂ), ζS s) (τ • vpath (s : ℂ)))) (Set.Icc (0 : ℝ) 1) s at hCompD
    have hVecDecomp : τ • vpath (s : ℂ) =
        (τ * ((if c.2 then (1 : ℂ) else -1) * piS s (p1Hat c.2)) * lamS s 0) •
          alphaSpaceVec E a₀ 0 (xpath (s : ℂ), ζS s) +
        (τ * ((if c.2 then (1 : ℂ) else -1) * piS s (p1Hat c.2)) * lamS s 1) •
          alphaSpaceVec E a₀ 1 (xpath (s : ℂ), ζS s) := by
      have hvE := hv_eq_E s hs
      dsimp only at hvE
      dsimp only [vpath, xpath, k]
      rw [hvE]
      unfold alphaSpaceVec
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      congr 1
      ext ⟨A, A'⟩
      fin_cases A <;> cases hc2 : c.2 <;> simp [hc2, hPi_prop s hs A'] <;> ring
    have hZero : fderiv ℂ (H a₀) (xpath (s : ℂ), ζS s)
        (alphaHorizLift h E a₀ (xpath (s : ℂ), ζS s) (τ • vpath (s : ℂ))) = 0 := by
      rw [hVecDecomp, clc_alphaHorizLift_add, clc_alphaHorizLift_smul, clc_alphaHorizLift_smul,
        map_add, map_smul, map_smul]
      have hDet : (alphaFreeMinor E a₀ (xpath (s : ℂ), ζS s)).det ≠ 0 :=
        hFreeDet a₀ _ (mem_ball_zero_iff.mpr (hx_lt.trans h11R₀'))
          (mem_ball_zero_iff.mpr (hζ_lt.trans (by norm_num)))
      have hZ0 := clc_fderiv_H_alphaField_zero h E H a₀ _ hDet ((hH_props a₀).2.2.1 _ hMemDom) 0
      have hZ1 := clc_fderiv_H_alphaField_zero h E H a₀ _ hDet ((hH_props a₀).2.2.1 _ hMemDom) 1
      change _ • fderiv ℂ (H a₀) _ (alphaField h E a₀ 0 _) +
        _ • fderiv ℂ (H a₀) _ (alphaField h E a₀ 1 _) = 0
      rw [hZ0, hZ1, smul_zero, smul_zero, add_zero]
    exact hZero ▸ hCompD
  have hH_eq : H a₀ (xpath 1, ζS 1) = H a₀ (xpath 0, ζS 0) := by
    have hMVT := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ => H a₀ (xpath (u : ℂ), ζS u)) (f' := fun _ => 0) (C := 0)
      (fun u hu => hH_const_deriv u hu) (fun _ _ => by rw [norm_zero])
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [zero_mul] at hMVT
    have hZeroNorm : ‖H a₀ (xpath 1, ζS 1) - H a₀ (xpath 0, ζS 0)‖ = 0 := by
      simpa only [Complex.ofReal_one, Complex.ofReal_zero] using le_antisymm hMVT (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hZeroNorm)
  have hx_at_0 : xpath 0 = x₀ := by
    simp only [xpath, zero_mul]; exact (hHit.2.2.2.2.2.2.1.2 x₀ k hx₀R hkK).1
  have hx_at_1 : xpath 1 = x₁ := by
    simp only [xpath, one_mul]; exact hEnd
  have hζ_at_0 : ζS 0 = -z.2 := by
    cases hc2 : c.2 <;> simp [ζS, hPi0, p1Spinor, p1Hat, p1Other, hc2]
  rw [hx_at_0, hx_at_1, hζ_at_0] at hH_eq
  have hu1_eq : (fun idx : Index => lamS 1 idx.1 * piS 1 idx.2) = s_hit • nullDir d w := by
    rw [← hu_eq_w 1 (right_mem_Icc.mpr zero_le_one)]
    have hx1_ball : x₁ ∈ ball (0 : Point) (min ρ R) :=
      mem_ball_zero_iff.mpr (lt_min (hx₁.trans (by linarith)) (hx₁.trans_le hr_sR))
    have hE1_det : (E x₁).det ≠ 0 := by
      have hOrth := (hE.2 x₁ (mem_ball_zero_iff.mpr (hx₁.trans (by linarith)))).2.1
      intro h0
      have hd := congrArg Matrix.det hOrth
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
      exact clc_metric_det_ne_zero hd.symm
    have hE1 : (E x₁)⁻¹ * E x₁ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE1_det)
    simp only [Complex.ofReal_one, one_mul]
    rw [hEnd, hVelEnd, ← hEF x₁ hx1_ball, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hE1, Matrix.one_mulVec]
  have hPi1_prop : ∃ c_sc : ℂ, c_sc ≠ 0 ∧ ∀ A' : SpinIndex, piS 1 A' = c_sc * p1Spinor d.2 w.2 A' := by
    have hRow : lamS 1 (p1Hat d.1) * piS 1 (p1Hat d.2) = s_hit := by
      have h1 := congrFun hu1_eq (p1Hat d.1, p1Hat d.2)
      simp only [Pi.smul_apply, smul_eq_mul, nullDir, p1Spinor, ↓reduceIte, mul_one] at h1
      exact h1
    have hlamNZ : lamS 1 (p1Hat d.1) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hRow; exact hsNZ hRow.symm
    refine ⟨s_hit / lamS 1 (p1Hat d.1), div_ne_zero hsNZ hlamNZ, fun A' => ?_⟩
    have h1 := congrFun hu1_eq (p1Hat d.1, A')
    have hpa : p1Spinor d.1 w.1 (p1Hat d.1) = 1 := by simp [p1Spinor]
    simp only [Pi.smul_apply, smul_eq_mul, nullDir, hpa, one_mul] at h1
    field_simp [hlamNZ]
    linear_combination h1
  obtain ⟨c_sc, hc_scNZ, hPi1_eq⟩ := hPi1_prop
  have hζ1_lt : ‖ζS 1‖ < 4 / 3 := (hPiHatNZ 1 (right_mem_Icc.mpr zero_le_one)).2
  have hx1_lp : ‖(WithLp.toLp 2 x₁ : EuclideanSpace ℂ Index)‖ < r :=
    (clc_toLp_norm_le_two_mul x₁).trans_lt (by linarith)
  by_cases hdc : d.2 = c.2
  · have hζ1_eq : ζS 1 = -w.2 := by
      have h1 := hPi1_eq (p1Hat c.2)
      have h2 := hPi1_eq (p1Other c.2)
      cases hc2 : c.2 <;> simp [ζS, hdc, hc2, p1Hat, p1Other, p1Spinor] at h1 h2 ⊢ <;>
        (rw [h1, h2]; field_simp [hc_scNZ])
    have hEqFinal : H (!c.2) (x₀, -z.2) = H (!c.2) (x₁, -w.2) := by
      rw [← hH_eq, hζ1_eq]
    refine ⟨?_, fun _ => hEqFinal⟩
    have hInU : H (!c.2) (x₀, -z.2) ∈ U3 (!c.2) := by
      have hx0_lp : ‖(WithLp.toLp 2 x₀ : EuclideanSpace ℂ Index)‖ < r :=
        (clc_toLp_norm_le_two_mul x₀).trans_lt (by linarith)
      exact (hQuot.2.2.2.2.2.2.2.2.2.2.1 x₀ (!c.2) (-z.2) hx0_lp (by rw [norm_neg]; linarith)).1
    have hAtlas3 := hQuot.2.2.1
    rw [hdc]
    exact ⟨clc_mem_O_self hAtlas3 hInU, ((hAtlas3.2.2.1 (!c.2)).2 _ hInU).trans hEqFinal⟩
  · have hd_eq : d.2 = !c.2 := by cases hc2 : c.2 <;> cases hd2 : d.2 <;> simp [hc2, hd2] at hdc ⊢
    have hζ1_inv : ζS 1 ≠ 0 ∧ (ζS 1)⁻¹ = -w.2 := by
      have h1 := hPi1_eq (p1Hat c.2)
      have h2 := hPi1_eq (p1Other c.2)
      have hnz := (hPiHatNZ 1 (right_mem_Icc.mpr zero_le_one)).1
      cases hc2 : c.2 <;> simp [ζS, hd_eq, hc2, p1Hat, p1Other, p1Spinor] at h1 h2 hnz ⊢
      · rw [h1] at hnz
        rw [h1, h2]
        have hw2nz : w.2 ≠ 0 := fun h0 => hnz (by rw [h0, mul_zero])
        refine ⟨⟨hc_scNZ, mul_ne_zero hc_scNZ hw2nz⟩, ?_⟩
        field_simp [hc_scNZ, hw2nz]
      · rw [h1] at hnz
        rw [h1, h2]
        have hw2nz : w.2 ≠ 0 := fun h0 => hnz (by rw [h0, mul_zero])
        refine ⟨⟨hc_scNZ, mul_ne_zero hc_scNZ hw2nz⟩, ?_⟩
        field_simp [hc_scNZ, hw2nz]
    have hIn1 : H a₀ (x₁, ζS 1) ∈ U3 a₀ :=
      (hQuot.2.2.2.2.2.2.2.2.2.2.1 x₁ a₀ (ζS 1) hx1_lp hζ1_lt).1
    have hIn2 : H (!a₀) (alphaChartSwap (x₁, ζS 1)) ∈ U3 (!a₀) := by
      simp only [alphaChartSwap, hζ1_inv.2]
      exact (hQuot.2.2.2.2.2.2.2.2.2.2.1 x₁ (!a₀) (-w.2) hx1_lp (by rw [norm_neg]; linarith)).1
    have hCrit := hQuot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a₀ (x₁, ζS 1) hx1_lp
      (mem_ball_zero_iff.mpr (hζ1_lt.trans (by norm_num)))
      hζ1_inv.1 (mem_ball_zero_iff.mpr (by rw [hζ1_inv.2, norm_neg]; linarith)) hIn1 hIn2
    simp only [alphaChartSwap, hζ1_inv.2] at hCrit
    have hSwapEq : (!d.2) = (!a₀) := by simp [a₀, hd_eq]
    refine ⟨?_, fun h' => absurd h' hdc⟩
    change H a₀ (x₀, -z.2) ∈ O3 a₀ (!d.2) ∧ φ3 a₀ (!d.2) (H a₀ (x₀, -z.2)) = H (!d.2) (x₁, -w.2)
    rw [hSwapEq, ← hH_eq]
    exact hCrit

/-! ### Part 4: `IsAlphaSubmersion` for `ρPlus` -/

private lemma clc_hitBase_linear (c : Bool × Bool) :
    ∃ L : (Fin 5 → ℂ) →L[ℂ] Point, (∀ w, L w = hitBase c w) ∧
      ∀ v : Point, v (p1Hat c.1, p1Hat c.2) = 0 → ∃ δ : Fin 5 → ℂ,
        hitBase c δ = v ∧ δ 3 = 0 ∧ δ 4 = 0 := by
  let L : (Fin 5 → ℂ) →L[ℂ] Point :=
    ContinuousLinearMap.pi fun p => hitCoordCLM c p
  have hL : ∀ w, L w = hitBase c w := by
    intro w; ext p
    simp only [L, ContinuousLinearMap.pi_apply, hitCoordCLM, hitBase]
    split_ifs <;> rfl
  refine ⟨L, hL, fun v hv => ?_⟩
  let δ : Fin 5 → ℂ := ![v (p1Other c.1, p1Hat c.2), v (p1Hat c.1, p1Other c.2),
    v (p1Other c.1, p1Other c.2), 0, 0]
  refine ⟨δ, ?_, rfl, rfl⟩
  ext ⟨A, A'⟩
  rcases c with ⟨c₁, c₂⟩
  cases c₁ <;> cases c₂ <;> fin_cases A <;> fin_cases A' <;>
    simp [hitBase, p1Hat, p1Other, δ] at hv ⊢ <;>
    exact hv.symm

private lemma clc_alphaSubm_pairLin (i : Bool × Bool) :
    ∃ M : (Fin 5 → ℂ) →L[ℂ] (Point × ℂ), ∀ w, M w = (hitBase i w, -w 4) := by
  obtain ⟨L, hL, _⟩ := clc_hitBase_linear i
  refine ⟨L.prod (-(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4)), fun w => ?_⟩
  simp [hL]

private lemma clc_alphaSubm_diff
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R R₀ r : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    (r_s : ℝ) (hr_s : 0 < r_s) (hr_sR : r_s ≤ R) (h11r : 11 * r_s < r / 3) :
    let e := Equiv.refl (Bool × Bool)
    let U5 := fun i => canonChart R (e i)
    let V_sub : (Bool × Bool) → Set (Fin 5 → ℂ) :=
      fun i => {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
    let ρPlus := curvedAlphaSubmersion e H
    (∀ i, IsOpen (V_sub i) ∧ V_sub i ⊆ U5 i) ∧
    (∀ i, ∀ w ∈ V_sub i, (ρPlus (i, w)).2 ∈ U3 (ρPlus (i, w)).1) ∧
    (∀ (i : Bool × Bool) (w : Fin 5 → ℂ), w ∈ V_sub i →
      HasFDerivAt (fun w' => atlasCoord φ3 (ρPlus (i, w')) (!i.2))
        ((fderiv ℂ (H (!i.2)) (hitBase i w, -w 4)).comp (Classical.choose (clc_alphaSubm_pairLin i))) w) ∧
    (∀ (a j : Bool) (z : Fin 3 → ℂ), z ∈ O3 a j → Function.Bijective (fderiv ℂ (φ3 a j) z)) ∧
    (∀ (i : Bool × Bool) (w : Fin 5 → ℂ) (j : Bool), w ∈ V_sub i → AtlasInChart O3 (ρPlus (i, w)) j →
      fderiv ℂ (fun w' => atlasCoord φ3 (ρPlus (i, w')) j) w =
        (fderiv ℂ (φ3 (!i.2) j) (H (!i.2) (hitBase i w, -w 4))).comp
          ((fderiv ℂ (H (!i.2)) (hitBase i w, -w 4)).comp (Classical.choose (clc_alphaSubm_pairLin i)))) := by
  intro e U5 V_sub ρPlus
  rcases hQuot.2.2.2.2.2.2.1 with ⟨rH, hrH_gt, _, hH_props⟩
  have hAtlas3 := hQuot.2.2.1
  have hVopen : ∀ i, IsOpen (V_sub i) ∧ V_sub i ⊆ U5 i := by
    intro i
    obtain ⟨L, hL, _⟩ := clc_hitBase_linear i
    have hO1 : IsOpen {w : Fin 5 → ℂ | ‖hitBase i w‖ < r_s} := by
      simpa only [hL] using isOpen_lt L.continuous.norm continuous_const
    have hO2 : IsOpen {w : Fin 5 → ℂ | ‖w 3‖ < 5 / 4} :=
      isOpen_lt (continuous_apply 3).norm continuous_const
    have hO3 : IsOpen {w : Fin 5 → ℂ | ‖w 4‖ < 5 / 4} :=
      isOpen_lt (continuous_apply 4).norm continuous_const
    exact ⟨hO1.inter (hO2.inter hO3), fun w hw => ⟨hw.1.trans_le hr_sR, by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  have hTargetU : ∀ i, ∀ w ∈ V_sub i, (ρPlus (i, w)).2 ∈ U3 (ρPlus (i, w)).1 := by
    intro i w hw
    have hlp : ‖(WithLp.toLp 2 (hitBase i w) : EuclideanSpace ℂ Index)‖ < r :=
      (clc_toLp_norm_le_two_mul _).trans_lt (by linarith [hw.1])
    exact (hQuot.2.2.2.2.2.2.2.2.2.2.1 _ (!i.2) (-w 4) hlp (by rw [norm_neg]; linarith [hw.2.2])).1
  have hDiffSelf : ∀ i w, w ∈ V_sub i →
      HasFDerivAt (fun w' => atlasCoord φ3 (ρPlus (i, w')) (!i.2))
        ((fderiv ℂ (H (!i.2)) (hitBase i w, -w 4)).comp (Classical.choose (clc_alphaSubm_pairLin i))) w := by
    intro i w hw
    have hMem : (hitBase i w, -w 4) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_zero_iff.mpr (by linarith [hw.1]), mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith [hw.2.2])⟩
    have hM := Classical.choose_spec (clc_alphaSubm_pairLin i)
    have hHD : HasFDerivAt (H (!i.2)) (fderiv ℂ (H (!i.2)) (hitBase i w, -w 4))
        (Classical.choose (clc_alphaSubm_pairLin i) w) := by
      rw [hM w]
      exact ((hH_props (!i.2)).1 _ hMem).differentiableAt.hasFDerivAt
    have hComp : HasFDerivAt (fun w' => H (!i.2) (hitBase i w', -w' 4))
        ((fderiv ℂ (H (!i.2)) (hitBase i w, -w 4)).comp (Classical.choose (clc_alphaSubm_pairLin i))) w := by
      have h1 := hHD.comp w ((Classical.choose (clc_alphaSubm_pairLin i)).hasFDerivAt (x := w))
      simpa only [Function.comp_def, hM] using h1
    have hEqEv : (fun w' => atlasCoord φ3 (ρPlus (i, w')) (!i.2)) =ᶠ[𝓝 w]
        (fun w' => H (!i.2) (hitBase i w', -w' 4)) := by
      filter_upwards [(hVopen i).1.mem_nhds hw] with w' hw'
      have hU' : H (!i.2) (hitBase i w', -w' 4) ∈ U3 (!i.2) := hTargetU i w' hw'
      exact (hAtlas3.2.2.1 (!i.2)).2 _ hU'
    exact hComp.congr_of_eventuallyEq hEqEv
  have hPhi3Bij : ∀ (a j : Bool) (z : Fin 3 → ℂ), z ∈ O3 a j →
      Function.Bijective (fderiv ℂ (φ3 a j) z) := by
    intro a j z hz
    have hD1 := (hAtlas3.2.2.2.1 a j).differentiableAt ((hAtlas3.2.1 a j).1.mem_nhds hz)
    have hfz : φ3 a j z ∈ O3 j a := hAtlas3.2.2.2.2.1 a j hz
    have hD2 := (hAtlas3.2.2.2.1 j a).differentiableAt ((hAtlas3.2.1 j a).1.mem_nhds hfz)
    have hLeft : (fderiv ℂ (φ3 j a) (φ3 a j z)).comp (fderiv ℂ (φ3 a j) z) =
        ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
      have hEq : (fun u => φ3 j a (φ3 a j u)) =ᶠ[𝓝 z] id := by
        filter_upwards [(hAtlas3.2.1 a j).1.mem_nhds hz] with u hu
        exact hAtlas3.2.2.2.2.2.1 a j u hu
      exact ((hD2.hasFDerivAt.comp z hD1.hasFDerivAt).congr_of_eventuallyEq hEq.symm).unique (hasFDerivAt_id z)
    have hRight : (fderiv ℂ (φ3 a j) z).comp (fderiv ℂ (φ3 j a) (φ3 a j z)) =
        ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
      have hEq : (fun v => φ3 a j (φ3 j a v)) =ᶠ[𝓝 (φ3 a j z)] id := by
        filter_upwards [(hAtlas3.2.1 j a).1.mem_nhds hfz] with v hv
        exact hAtlas3.2.2.2.2.2.1 j a v hv
      have hD1' : HasFDerivAt (φ3 a j) (fderiv ℂ (φ3 a j) z) (φ3 j a (φ3 a j z)) := by
        rw [hAtlas3.2.2.2.2.2.1 a j z hz]; exact hD1.hasFDerivAt
      exact ((hD1'.comp (φ3 a j z) hD2.hasFDerivAt).congr_of_eventuallyEq hEq.symm).unique (hasFDerivAt_id _)
    refine ⟨Function.LeftInverse.injective (g := fderiv ℂ (φ3 j a) (φ3 a j z)) fun v => ?_,
      Function.RightInverse.surjective (g := fderiv ℂ (φ3 j a) (φ3 a j z)) fun v => ?_⟩
    · exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L v) hLeft
    · exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L v) hRight
  have hDiffChart : ∀ (i : Bool × Bool) (w : Fin 5 → ℂ) (j : Bool),
      w ∈ V_sub i → AtlasInChart O3 (ρPlus (i, w)) j →
      fderiv ℂ (fun w' => atlasCoord φ3 (ρPlus (i, w')) j) w =
        (fderiv ℂ (φ3 (!i.2) j) (H (!i.2) (hitBase i w, -w 4))).comp
          ((fderiv ℂ (H (!i.2)) (hitBase i w, -w 4)).comp (Classical.choose (clc_alphaSubm_pairLin i))) := by
    intro i w j hw hj
    have hD1 := hDiffSelf i w hw
    have hU : H (!i.2) (hitBase i w, -w 4) ∈ U3 (!i.2) := hTargetU i w hw
    have hEq1 : atlasCoord φ3 (ρPlus (i, w)) (!i.2) = H (!i.2) (hitBase i w, -w 4) :=
      (hAtlas3.2.2.1 (!i.2)).2 _ hU
    have hφD : HasFDerivAt (φ3 (!i.2) j) (fderiv ℂ (φ3 (!i.2) j) (H (!i.2) (hitBase i w, -w 4)))
        (atlasCoord φ3 (ρPlus (i, w)) (!i.2)) := by
      rw [hEq1]
      exact ((hAtlas3.2.2.2.1 (!i.2) j).differentiableAt ((hAtlas3.2.1 (!i.2) j).1.mem_nhds hj)).hasFDerivAt
    have hComp := hφD.comp w hD1
    have hEqEv : (fun w' => atlasCoord φ3 (ρPlus (i, w')) j) =ᶠ[𝓝 w]
        (fun w' => φ3 (!i.2) j (atlasCoord φ3 (ρPlus (i, w')) (!i.2))) := by
      filter_upwards [(hVopen i).1.mem_nhds hw] with w' hw'
      have hU' : H (!i.2) (hitBase i w', -w' 4) ∈ U3 (!i.2) := hTargetU i w' hw'
      change φ3 (!i.2) j (H (!i.2) (hitBase i w', -w' 4)) =
        φ3 (!i.2) j (φ3 (!i.2) (!i.2) (H (!i.2) (hitBase i w', -w' 4)))
      rw [(hAtlas3.2.2.1 (!i.2)).2 _ hU']
    exact (hComp.congr_of_eventuallyEq hEqEv).fderiv
  exact ⟨hVopen, hTargetU, hDiffSelf, hPhi3Bij, hDiffChart⟩

private lemma clc_alphaSubm_surj
    (h : MetricField) (ρ : ℝ) (E F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ₀ R K T R₀ r R₀' : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hHit : IsHitFlowData h F γ ρ₀ R K T)
    (hEF : ∀ x ∈ ball (0 : Point) (min ρ R), E x = F x)
    (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    (hFreeDet : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀' → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0)
    (r_s : ℝ) (hr_s : 0 < r_s) (hr_s2 : 11 * r_s < min ρ (min R (min R₀ (min R₀' (r / 3)))))
    (i : Bool × Bool) (w : Fin 5 → ℂ)
    (hw : ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) :
    Function.Surjective
      ((fderiv ℂ (H (!i.2)) (hitBase i w, -w 4)).comp (Classical.choose (clc_alphaSubm_pairLin i))) := by
  have h11ρ : 11 * r_s < ρ := hr_s2.trans_le (min_le_left _ _)
  have h11R : 11 * r_s < R := hr_s2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h11R₀' : 11 * r_s < R₀' := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h11r : 11 * r_s < r / 3 := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hr_sR : r_s ≤ R := by linarith
  rcases hQuot.2.2.2.2.2.2.1 with ⟨rH, hrH_gt, _, hH_props⟩
  have hAtlas3 := hQuot.2.2.1
  let a : Bool := !i.2
  let p : Point × ℂ := (hitBase i w, -w 4)
  let z : Fin 3 → ℂ := H a p
  let lam : Fin 2 → ℂ := alphaFree a p.1
  have hp_lp : ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r :=
    (clc_toLp_norm_le_two_mul _).trans_lt (by linarith [hw.1])
  have hzU : z ∈ U3 a :=
    (hQuot.2.2.2.2.2.2.2.2.2.2.1 p.1 a (-w 4) hp_lp (by rw [norm_neg]; linarith [hw.2.2])).1
  have hlamB : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith [hQuot.1])]
    intro A
    have hle : ‖lam A‖ ≤ ‖p.1‖ := by
      cases ha : a <;> simp only [lam, alphaFree, alphaU, alphaV, ha, Bool.false_eq_true, ↓reduceIte]
      · exact norm_le_pi_norm p.1 (A, 1)
      · exact norm_le_pi_norm p.1 (A, 0)
    linarith [hw.1, h11r]
  have hH_surj : Function.Surjective (fderiv ℂ (H a) p) := by
    have hΓp : Γ a lam z = p := (hH_props a).2.2.2.1 p hp_lp
      (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith [hw.2.2]))
    have hΓDiff : DifferentiableAt ℂ (fun u => Γ a lam u) z :=
      ((hQuot.2.2.2.2.2.2.2.1 a).1 (lam, z) ⟨hlamB, hzU⟩).differentiableAt.comp
        (f := fun u : Fin 3 → ℂ => (lam, u)) z ((differentiableAt_const lam).prodMk differentiableAt_id)
    have hHDiff : DifferentiableAt ℂ (H a) p :=
      ((hH_props a).1 p ⟨mem_ball_zero_iff.mpr (by linarith [hw.1]),
        mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith [hw.2.2])⟩).differentiableAt
    have hComp : HasFDerivAt (fun u => H a (Γ a lam u))
        ((fderiv ℂ (H a) p).comp (fderiv ℂ (fun u => Γ a lam u) z)) z := by
      have hHD' : HasFDerivAt (H a) (fderiv ℂ (H a) p) (Γ a lam z) := by
        rw [hΓp]; exact hHDiff.hasFDerivAt
      exact hHD'.comp (f := fun u => Γ a lam u) z hΓDiff.hasFDerivAt
    have hEqEv : (fun u => H a (Γ a lam u)) =ᶠ[𝓝 z] id := by
      filter_upwards [(hAtlas3.1 a).mem_nhds hzU] with u hu
      exact ((hH_props a).2.2.2.2 u hu lam hlamB).2.2
    have hId := (hComp.congr_of_eventuallyEq hEqEv.symm).unique (hasFDerivAt_id z)
    intro u
    exact ⟨fderiv ℂ (fun u' => Γ a lam u') z u,
      congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L u) hId⟩
  let k₀ : Point × ℂ := alphaField h E a (p1Hat i.1) p
  have hTk₀ : fderiv ℂ (H a) p k₀ = 0 := by
    have hDet : (alphaFreeMinor E a p).det ≠ 0 :=
      hFreeDet a p (mem_ball_zero_iff.mpr (hw.1.trans (by linarith)))
        (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith [hw.2.2]))
    have hMem : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_zero_iff.mpr (by linarith [hw.1]), mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith [hw.2.2])⟩
    exact clc_fderiv_H_alphaField_zero h E H a p hDet ((hH_props a).2.2.1 p hMem) (p1Hat i.1)
  have hk₀_nz : k₀.1 (p1Hat i.1, p1Hat i.2) ≠ 0 := by
    let p₀ : Index := (p1Hat i.1, p1Hat i.2)
    let vec : Point := fun idx => if idx.1 = p1Hat i.1 then alphaPiUp a (-w 4) idx.2 else 0
    have hvec_p₀ : ‖vec p₀‖ = 1 := by
      simp only [vec, p₀, ↓reduceIte, a]
      have hsp := clc_p1Spinor_eq_alphaPiUp i.2 (w 4) (p1Hat i.2)
      have h1 : p1Spinor i.2 (w 4) (p1Hat i.2) = 1 := by simp [p1Spinor]
      rw [h1] at hsp
      have hEq : ‖alphaPiUp (!i.2) (-w 4) (p1Hat i.2)‖ = ‖(1 : ℂ)‖ := by
        cases hi2 : i.2
        · simp only [hi2, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hsp
          rw [show alphaPiUp (!false) (-w 4) (p1Hat false) = -1 by linear_combination hsp, norm_neg]
        · simp only [hi2, ↓reduceIte, one_mul] at hsp
          rw [← hsp]
      simpa only [norm_one] using hEq
    have hvec_le : ∀ q : Index, ‖vec q‖ < 5 / 4 := by
      intro q
      simp only [vec]
      split_ifs
      · have hsp := clc_p1Spinor_eq_alphaPiUp i.2 (w 4) q.2
        have h1 : ‖p1Spinor i.2 (w 4) q.2‖ < 5 / 4 := by
          unfold p1Spinor; split_ifs <;> norm_num [hw.2.2]
        have hEq : ‖alphaPiUp a (-w 4) q.2‖ = ‖p1Spinor i.2 (w 4) q.2‖ := by
          dsimp only [a]
          cases hi2 : i.2
          · simp only [hi2, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hsp
            rw [hsp, norm_neg]
          · simp only [hi2, ↓reduceIte, one_mul] at hsp
            rw [hsp]
        rwa [hEq]
      · norm_num
    have hxMin : p.1 ∈ ball (0 : Point) (min ρ R) :=
      mem_ball_zero_iff.mpr (lt_min (hw.1.trans (by linarith)) (hw.1.trans_le hr_sR))
    have hEq : k₀.1 p₀ - vec p₀ = ∑ q : Index, (F p.1 p₀ q - (1 : Matrix Index Index ℂ) p₀ q) * vec q := by
      change (E p.1).mulVec vec p₀ - vec p₀ = _
      rw [hEF p.1 hxMin]
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdiff : ‖k₀.1 p₀ - vec p₀‖ ≤ 1 / 20 := by
      rw [hEq]
      calc _ ≤ ∑ q : Index, ‖F p.1 p₀ q - (1 : Matrix Index Index ℂ) p₀ q‖ * ‖vec q‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => (norm_mul _ _).le)
        _ ≤ ∑ _q : Index, (1 / 100 : ℝ) * (5 / 4) := Finset.sum_le_sum fun q _ =>
            mul_le_mul ((hHit.2.2.2.2.2.2.2.2.2.2.1 p.1 (hw.1.trans_le hr_sR) p₀ q).1)
              (hvec_le q).le (norm_nonneg _) (by norm_num)
        _ = 1 / 20 := by simp [Finset.sum_const]; norm_num
    have htri : ‖vec p₀‖ - ‖k₀.1 p₀ - vec p₀‖ ≤ ‖k₀.1 p₀‖ := by
      have := norm_sub_norm_le (vec p₀) (vec p₀ - k₀.1 p₀)
      rw [sub_sub_cancel, norm_sub_rev] at this; exact this
    exact norm_pos_iff.mp (by linarith)
  intro u
  obtain ⟨q, hq⟩ := hH_surj u
  let t : ℂ := q.1 (p1Hat i.1, p1Hat i.2) / k₀.1 (p1Hat i.1, p1Hat i.2)
  let q' : Point × ℂ := q - t • k₀
  have hq'_zero : q'.1 (p1Hat i.1, p1Hat i.2) = 0 := by
    simp only [q', Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
    field_simp [hk₀_nz]; ring
  obtain ⟨_, _, hHitPre⟩ := clc_hitBase_linear i
  obtain ⟨δ₀, hδ₀_hit, _, _⟩ := hHitPre q'.1 hq'_zero
  let δ : Fin 5 → ℂ := Function.update δ₀ 4 (-q'.2)
  have hM_δ : Classical.choose (clc_alphaSubm_pairLin i) δ = q' := by
    rw [Classical.choose_spec (clc_alphaSubm_pairLin i)]
    ext ⟨A, A'⟩
    · have hδ_hit : hitBase i δ = hitBase i δ₀ := by
        ext ⟨B, B'⟩; rcases i with ⟨c₁, c₂⟩
        cases c₁ <;> cases c₂ <;> fin_cases B <;> fin_cases B' <;>
          simp [hitBase, p1Hat, p1Other, δ]
      rw [hδ_hit, hδ₀_hit]
    · simp [δ]
  refine ⟨δ, ?_⟩
  rw [ContinuousLinearMap.comp_apply, hM_δ]
  change fderiv ℂ (H a) p (q - t • k₀) = u
  rw [map_sub, map_smul, hq, hTk₀, smul_zero, sub_zero]

private lemma clc_alphaSubm_ker
    (h : MetricField) (ρ : ℝ) (E F : Point → Matrix Index Index ℂ)
    (R₀ r : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hE : IsRadialFrameOn h ρ E)
    (R : ℝ) (hEF : ∀ x ∈ ball (0 : Point) (min ρ R), E x = F x)
    (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    (r_s : ℝ) (hr_s : 0 < r_s) (h11ρ : 11 * r_s < ρ) (hr_sR : r_s ≤ R) (h11r : 11 * r_s < r / 3)
    (i : Bool × Bool) (w δ : Fin 5 → ℂ)
    (hw : ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4)
    (hKerH : fderiv ℂ (H (!i.2)) (hitBase i w, -w 4) (hitBase i δ, -δ 4) = 0) :
    hilbertForm h F (Equiv.refl _) i w δ = 0 := by
  rcases hQuot.2.2.2.2.2.2.1 with ⟨rH, hrH_gt, _, hH_props⟩
  let a : Bool := !i.2
  let p : Point × ℂ := (hitBase i w, -w 4)
  let W : Point × ℂ := (hitBase i δ, -δ 4)
  have hp_lp : ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r :=
    (clc_toLp_norm_le_two_mul _).trans_lt (by linarith [hw.1])
  have hzU : H a p ∈ U3 a :=
    (hQuot.2.2.2.2.2.2.2.2.2.2.1 p.1 a (-w 4) hp_lp (by rw [norm_neg]; linarith [hw.2.2])).1
  have hlamB : alphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith [hQuot.1])]
    intro A
    have hle : ‖alphaFree a p.1 A‖ ≤ ‖p.1‖ := by
      cases ha : a <;> simp only [alphaFree, alphaU, alphaV, Bool.false_eq_true, ↓reduceIte]
      · exact norm_le_pi_norm p.1 (A, 1)
      · exact norm_le_pi_norm p.1 (A, 0)
    linarith [hw.1, h11r]
  let freeCLM : (Point × ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun A =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
        (A, if a then 0 else 1)).comp (ContinuousLinearMap.fst ℂ Point ℂ)
  have hfreeCLM : ∀ q : Point × ℂ, freeCLM q = alphaFree a q.1 := by
    intro q; ext A; cases ha : a <;> simp [freeCLM, alphaFree, alphaU, alphaV, ha]
  have hΓDiff : DifferentiableAt ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
      (alphaFree a p.1, H a p) :=
    ((hQuot.2.2.2.2.2.2.2.1 a).1 (alphaFree a p.1, H a p) ⟨hlamB, hzU⟩).differentiableAt
  have hMem : p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
    ⟨mem_ball_zero_iff.mpr (by linarith [hw.1]), mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith [hw.2.2])⟩
  have hHDiff : DifferentiableAt ℂ (H a) p := ((hH_props a).1 p hMem).differentiableAt
  have hComp : HasFDerivAt (fun q : Point × ℂ => Γ a (alphaFree a q.1) (H a q))
      ((fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (alphaFree a p.1, H a p)).comp
        (freeCLM.prod (fderiv ℂ (H a) p))) p := by
    have h1 : HasFDerivAt (fun q : Point × ℂ => (alphaFree a q.1, H a q))
        (freeCLM.prod (fderiv ℂ (H a) p)) p := by
      have hf : HasFDerivAt (fun q : Point × ℂ => alphaFree a q.1) freeCLM p :=
        freeCLM.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => (hfreeCLM q).symm)
      exact hf.prodMk hHDiff.hasFDerivAt
    exact hΓDiff.hasFDerivAt.comp (f := fun q : Point × ℂ => (alphaFree a q.1, H a q)) p h1
  have hEqEv : (fun q : Point × ℂ => Γ a (alphaFree a q.1) (H a q)) =ᶠ[𝓝 p] id := by
    have hO1 : IsOpen {q : Point × ℂ | ‖(WithLp.toLp 2 q.1 : EuclideanSpace ℂ Index)‖ < r} :=
      isOpen_lt ((WithLp.linearEquiv 2 ℂ (Index → ℂ)).symm.toContinuousLinearEquiv.continuous.comp
        continuous_fst).norm continuous_const
    have hO2 : IsOpen {q : Point × ℂ | q.2 ∈ ball (0 : ℂ) 2} :=
      isOpen_ball.preimage continuous_snd
    filter_upwards [(hO1.inter hO2).mem_nhds ⟨hp_lp, mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith [hw.2.2])⟩] with q hq
    exact (hH_props a).2.2.2.1 q hq.1 hq.2
  have hId := (hComp.congr_of_eventuallyEq hEqEv.symm).unique (hasFDerivAt_id p)
  have hW_id : W = fderiv ℂ (fun mu => Γ a mu (H a p)) (alphaFree a p.1) (alphaFree a W.1) := by
    have h1 := congrArg (fun L : (Point × ℂ) →L[ℂ] (Point × ℂ) => L W) hId.symm
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hfreeCLM] at h1
    change W = fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (alphaFree a p.1, H a p)
      (alphaFree a W.1, fderiv ℂ (H a) p W) at h1
    rw [hKerH] at h1
    have h2 : fderiv ℂ (fun mu => Γ a mu (H a p)) (alphaFree a p.1) =
        (fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (alphaFree a p.1, H a p)).comp
          (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) := by
      have hFD : HasFDerivAt (fun mu => Γ a mu (H a p))
          ((fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (alphaFree a p.1, H a p)).comp
            (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))) (alphaFree a p.1) :=
        hΓDiff.hasFDerivAt.comp (f := fun mu : Fin 2 → ℂ => (mu, H a p)) (alphaFree a p.1)
          ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
      exact hFD.fderiv
    rw [h2, ContinuousLinearMap.comp_apply]
    exact h1
  have hΓ_mu := ((hQuot.2.2.2.2.2.2.2.1 a).2.2.1 (H a p) hzU (alphaFree a p.1) hlamB).2.2.2
  have hΓp : Γ a (alphaFree a p.1) (H a p) = p :=
    (hH_props a).2.2.2.1 p hp_lp (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith [hw.2.2]))
  rw [hΓ_mu.fderiv, hΓp] at hW_id
  have hW1 : hitBase i δ =
      ∑ C : SpinIndex,
        (∑ A : SpinIndex, alphaFree a W.1 A * (alphaFreeMinor E a p)⁻¹ C A) •
          alphaSpaceVec E a C p := by
    have h1 := congrArg Prod.fst hW_id
    simp only [W, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Prod.fst_add, Prod.smul_fst, alphaFieldNorm,
      Fin.sum_univ_two, alphaField, alphaHorizLift] at h1
    change hitBase i δ = _ at h1
    rw [h1]
    ext idx
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hxMin : p.1 ∈ ball (0 : Point) (min ρ R) :=
    mem_ball_zero_iff.mpr (lt_min (hw.1.trans (by linarith)) (hw.1.trans_le hr_sR))
  have hOrth := (hE.2 p.1 (mem_ball_zero_iff.mpr (hw.1.trans (by linarith)))).2.1
  have hα_formula : hilbertForm h F (Equiv.refl _) i w δ = metricPair (h p.1) (canonDir F i w) (hitBase i δ) := by
    unfold hilbertForm hilbertCovec metricPair Matrix.mulVec dotProduct
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Equiv.refl_apply]
    have hCoord : ∀ q : Index, hitCoordCLM i q δ = hitBase i δ q := by
      intro q; unfold hitCoordCLM hitBase; split_ifs <;> rfl
    simp_rw [hCoord, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hα_formula, hW1]
  have hLin : ∀ (u : Point) (c0 c1 : ℂ) (v0 v1 : Point),
      metricPair (h p.1) u (c0 • v0 + c1 • v1) =
        c0 * metricPair (h p.1) u v0 + c1 * metricPair (h p.1) u v1 := by
    intro u c0 c1 v0 v1
    simp only [metricPair, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  rw [Fin.sum_univ_two, hLin]
  have hPairZero : ∀ C : SpinIndex,
      metricPair (h p.1) (canonDir F i w) (alphaSpaceVec E a C p) = 0 := by
    intro C
    unfold canonDir alphaSpaceVec hitDir
    rw [← hEF p.1 hxMin, clc_metricPair_orth (h p.1) (E p.1) hOrth]
    exact clc_metricPair_alpha_null i (w 3, w 4) C
  rw [hPairZero 0, hPairZero 1, mul_zero, mul_zero, add_zero]

private lemma clc_isAlphaSubmersion
    (hLinODE : T_holo_linear_ode_family)
    (h : MetricField) (ρ : ℝ) (E F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ₀ R K T R₀ r R₀' : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hE : IsRadialFrameOn h ρ E)
    (hHit : IsHitFlowData h F γ ρ₀ R K T)
    (hEF : ∀ x ∈ ball (0 : Point) (min ρ R), E x = F x)
    (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    (hConnAna : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E x m))
    (hFreeDet : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀' → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0)
    (r_s : ℝ) (hr_s : 0 < r_s) (hr_s1 : r_s ≤ 1 / 100)
    (hr_s2 : 11 * r_s < min ρ (min R (min R₀ (min R₀' (r / 3)))))
    (hr_sT : 3 * r_s < T)
    (hConnSmall : ∀ y ∈ ball (0 : Point) (11 * r_s), ∀ m i j : Index,
      ‖frameConnMatrix h E y m i j‖ ≤ 1 / 1000)
    (hTrans5 : IsHitTransition F γ T R (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _))) :
    let e := Equiv.refl (Bool × Bool)
    let U5 := fun i => canonChart R (e i)
    let O5 := fun i j => hitOverlap F γ T R (e i) (e j)
    let φ5 := hitTransition F γ T R e
    let α5 := hilbertForm h F e
    let V_sub : (Bool × Bool) → Set (Fin 5 → ℂ) :=
      fun i => {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
    let ρPlus := curvedAlphaSubmersion e H
    IsAlphaSubmersion U5 O5 φ5 α5 U3 O3 φ3 V_sub ρPlus := by
  intro e U5 O5 φ5 α5 V_sub ρPlus
  have h11ρ : 11 * r_s < ρ := hr_s2.trans_le (min_le_left _ _)
  have h11R : 11 * r_s < R := hr_s2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h11r : 11 * r_s < r / 3 := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hr_sR : r_s ≤ R := by linarith
  have hAtlas3 := hQuot.2.2.1
  obtain ⟨hVopen, hTargetU, hDiffSelf, hPhi3Bij, hDiffChart⟩ :=
    clc_alphaSubm_diff h E R R₀ r U3 O3 φ3 Ψ H Γ ℓ hQuot r_s hr_s hr_sR h11r
  refine ⟨hVopen, hTargetU, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨i, w⟩ ⟨j, w'⟩ hw hw' ⟨hO, hφ⟩
      obtain ⟨_, s_hit, τ, hHitAt, _⟩ := hTrans5 i j w hO
      have hφEq : φ5 i j w = w' := hφ
      have hHitAt' : canonHitAt F γ T (hitBase i w) (canonDir F i w) j w' s_hit τ := by
        rwa [← hφEq]
      have hsNZ : s_hit ≠ 0 := by
        intro hs0
        have hv0 := hHitAt'.2.2
        rw [hs0, zero_smul] at hv0
        have hvel := (hHit.2.2.2.2.2.2.2.2.2.2.2.1 (hitBase i w) (canonDir F i w) τ
          (hw.1.trans_le hr_sR) (hHit.2.2.2.2.2.2.2.1 i _ (w 3, w 4) (hw.1.trans_le hr_sR)
            (by linarith [hw.2.1]) (by linarith [hw.2.2])) hHitAt'.1).1
        rw [hv0, zero_sub, norm_neg] at hvel
        have hNullBound : ∀ q : Index, ‖nullDir i (w 3, w 4) q‖ < 2 := by
          intro q; rcases i with ⟨c₁, c₂⟩
          have h1 : ‖p1Spinor c₁ (w 3) q.1‖ < 5 / 4 := by
            unfold p1Spinor; split_ifs <;> norm_num [hw.2.1]
          have h2 : ‖p1Spinor c₂ (w 4) q.2‖ < 5 / 4 := by
            unfold p1Spinor; split_ifs <;> norm_num [hw.2.2]
          calc ‖nullDir (c₁, c₂) (w 3, w 4) q‖ = _ := norm_mul _ _
            _ ≤ (5 / 4) * (5 / 4) := mul_le_mul h1.le h2.le (norm_nonneg _) (by norm_num)
            _ < 2 := by norm_num
        let p₀ : Index := (p1Hat i.1, p1Hat i.2)
        have hnp₀ : nullDir i (w 3, w 4) p₀ = 1 := by simp [nullDir, p1Spinor, p₀]
        have hd : ‖canonDir F i w p₀ - 1‖ ≤ 8 / 100 := by
          have hEq : canonDir F i w p₀ - 1 = ∑ q : Index, (F (hitBase i w) p₀ q - (1 : Matrix Index Index ℂ) p₀ q) * nullDir i (w 3, w 4) q := by
            simp only [canonDir, hitDir, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
              Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hnp₀]
          rw [hEq]
          calc _ ≤ ∑ q : Index, ‖F (hitBase i w) p₀ q - (1 : Matrix Index Index ℂ) p₀ q‖ * ‖nullDir i (w 3, w 4) q‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => (norm_mul _ _).le)
            _ ≤ ∑ _q : Index, (1 / 100 : ℝ) * 2 := Finset.sum_le_sum fun q _ =>
                mul_le_mul ((hHit.2.2.2.2.2.2.2.2.2.2.1 _ (hw.1.trans_le hr_sR) p₀ q).1)
                  (hNullBound q).le (norm_nonneg _) (by norm_num)
            _ = 8 / 100 := by simp [Finset.sum_const]; norm_num
        have hkn : ‖canonDir F i w p₀‖ ≤ ‖canonDir F i w‖ := norm_le_pi_norm _ p₀
        have htri : ‖(1 : ℂ)‖ - ‖canonDir F i w p₀ - 1‖ ≤ ‖canonDir F i w p₀‖ := by
          have := norm_sub_norm_le (1 : ℂ) (1 - canonDir F i w p₀)
          rw [sub_sub_cancel, norm_sub_rev] at this; exact this
        simp only [norm_one] at htri
        linarith
      exact (clc_geodesic_H_const hLinODE h ρ E F γ ρ₀ R K T R₀ r R₀' U3 O3 φ3 Ψ H Γ ℓ
        hE hHit hEF hQuot hConnAna hFreeDet r_s hr_s hr_s1 hr_s2 hr_sT hConnSmall
        hw.1 hw'.1 hw.2.1 hw.2.2 hw'.2.1 hw'.2.2 hsNZ hHitAt'.1 hHitAt'.2.1 hHitAt'.2.2).1
    · rintro ⟨i, w⟩ hw
      refine ⟨!i.2, ?_, (hDiffSelf i w hw).differentiableAt⟩
      filter_upwards [(hVopen i).1.mem_nhds hw] with w' hw'
      exact clc_atlasInChart_self hAtlas3 (hTargetU i w' hw')
  · intro i w j hw hj
    rw [hDiffChart i w j hw hj]
    exact (hPhi3Bij (!i.2) j (H (!i.2) (hitBase i w, -w 4)) hj).2.comp
      (clc_alphaSubm_surj h ρ E F γ ρ₀ R K T R₀ r R₀' U3 O3 φ3 Ψ H Γ ℓ
        hHit hEF hQuot hFreeDet r_s hr_s hr_s2 i w hw)
  · intro i w j hw hj δ hKer
    rw [hDiffChart i w j hw hj] at hKer
    have hKerH : fderiv ℂ (H (!i.2)) (hitBase i w, -w 4) (Classical.choose (clc_alphaSubm_pairLin i) δ) = 0 :=
      (hPhi3Bij (!i.2) j (H (!i.2) (hitBase i w, -w 4)) hj).1
        (by simpa only [ContinuousLinearMap.comp_apply, map_zero] using hKer)
    rw [Classical.choose_spec (clc_alphaSubm_pairLin i) δ] at hKerH
    exact clc_alphaSubm_ker h ρ E F R₀ r U3 O3 φ3 Ψ H Γ ℓ hE R hEF hQuot r_s hr_s h11ρ hr_sR h11r i w δ hw hKerH


/-! ### Main Theorem Assembly -/

theorem S_8_2_curved_alpha_submersion_core_v1_v1
    (hRayId : T_4_1_ray_geodesic_frame_identities)
    (hLinODE : T_holo_linear_ode_family) :
    T_8_2_curved_alpha_submersion_core_v1 :=
  ⟨fun Λ h ρ R E F hNorm hR hE hF =>
     clc_radial_frame_unique hRayId Λ h ρ R E F hNorm hR hE hF,
   fun h ρ E F γ ρ₀ R K T R₀ r R₀' U3 O3 φ3 Ψ H Γ ℓ
     hE hHit hEF hQuot hConnAna hFreeDet r_s hr_s hr_s1 hr_s2 hr_sT hConnSmall
     {_ _ _ _ _ _ _ _} hx₀ hx₁ hz1 hz2 hw1 hw2 hsNZ hτT hEnd hVelEnd =>
     clc_geodesic_H_const hLinODE h ρ E F γ ρ₀ R K T R₀ r R₀' U3 O3 φ3 Ψ H Γ ℓ
       hE hHit hEF hQuot hConnAna hFreeDet r_s hr_s hr_s1 hr_s2 hr_sT hConnSmall
       hx₀ hx₁ hz1 hz2 hw1 hw2 hsNZ hτT hEnd hVelEnd,
   fun h ρ E F γ ρ₀ R K T R₀ r R₀' U3 O3 φ3 Ψ H Γ ℓ
     hE hHit hEF hQuot hConnAna hFreeDet r_s hr_s hr_s1 hr_s2 hr_sT hConnSmall hTrans5 =>
     clc_isAlphaSubmersion hLinODE h ρ E F γ ρ₀ R K T R₀ r R₀' U3 O3 φ3 Ψ H Γ ℓ
       hE hHit hEF hQuot hConnAna hFreeDet r_s hr_s hr_s1 hr_s2 hr_sT hConnSmall hTrans5⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
