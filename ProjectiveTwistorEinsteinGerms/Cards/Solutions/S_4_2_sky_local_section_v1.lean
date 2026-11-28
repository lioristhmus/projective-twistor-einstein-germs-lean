module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators Matrix

theorem S_4_2_sky_local_section_v1.hitBase_diff (c : Bool × Bool) :
    Differentiable ℂ (hitBase c) := by
  intro w
  rw [differentiableAt_pi]
  intro p
  have hl : ∀ i : Fin 5, DifferentiableAt ℂ (fun w : Fin 5 → ℂ => w i) w :=
    fun i => differentiableAt_pi.mp differentiableAt_id i
  show DifferentiableAt ℂ (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then (0 : ℂ)
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2) w
  split_ifs
  · exact differentiableAt_const 0
  · exact hl 0
  · exact hl 1
  · exact hl 2

theorem S_4_2_sky_local_section_v1.nullDir_diff (c : Bool × Bool) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => nullDir c (w 3, w 4)) := by
  have hs : ∀ (a : Bool) (s : SpinIndex), Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ s) := by
    intro a s
    unfold p1Spinor
    split_ifs <;> fun_prop
  have hl : ∀ i : Fin 5, Differentiable ℂ (fun w : Fin 5 → ℂ => w i) :=
    fun i w => differentiableAt_pi.mp differentiableAt_id i
  intro w
  rw [differentiableAt_pi]
  intro p
  exact ((hs c.1 p.1 (w 3)).comp w (hl 3 w)).mul ((hs c.2 p.2 (w 4)).comp w (hl 4 w))

theorem S_4_2_sky_local_section_v1.canonDir_diff (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (R : ℝ) (hF : IsRadialFrameOn g R F) (c : Bool × Bool)
    (w : Fin 5 → ℂ) (hw : ‖hitBase c w‖ < R) : DifferentiableAt ℂ (canonDir F c) w := by
  have hfun : canonDir F c = fun w => (F (hitBase c w)).mulVec (nullDir c (w 3, w 4)) := rfl
  rw [hfun, differentiableAt_pi]
  intro m
  simp only [Matrix.mulVec, dotProduct]
  apply DifferentiableAt.fun_sum
  intro b _
  have h1 := ((hF.2 _ (mem_ball_zero_iff.mpr hw)).1 m b).differentiableAt.comp w
    (S_4_2_sky_local_section_v1.hitBase_diff c w)
  have h2 := differentiableAt_pi.mp (S_4_2_sky_local_section_v1.nullDir_diff c w) b
  exact h1.mul h2

/-- `hitBase` is linear, so it commutes with derivatives along curves. -/
theorem S_4_2_sky_local_section_v1.pair_frame (A M : Matrix Index Index ℂ) (u w : Point) :
    metricPair (Aᵀ * M * A) u w = metricPair M (A.mulVec u) (A.mulVec w) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_sky_local_section_v1.det_ne (A M : Matrix Index Index ℂ)
    (h : Aᵀ * M * A = metric) : A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm

theorem S_4_2_sky_local_section_v1.nullDir_hat (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
  simp [nullDir, p1Spinor]

theorem S_4_2_sky_local_section_v1.nullDir_oh (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Other c.1, p1Hat c.2) = z.1 ∧ nullDir c z (p1Hat c.1, p1Other c.2) = z.2 := by
  have h1 : p1Other c.1 ≠ p1Hat c.1 := by cases c.1 <;> simp [p1Hat, p1Other]
  have h2 : p1Other c.2 ≠ p1Hat c.2 := by cases c.2 <;> simp [p1Hat, p1Other]
  constructor <;> simp [nullDir, p1Spinor, h1, h2]

theorem S_4_2_sky_local_section_v1.flowDom_open (R K T : ℝ) : IsOpen (flowDom R K T) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))

theorem S_4_2_sky_local_section_v1.chart_open (r : ℝ) (c : Bool × Bool) :
    IsOpen (canonChart r c) :=
  (isOpen_lt (continuous_norm.comp (S_4_2_sky_local_section_v1.hitBase_diff c).continuous)
    continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))

theorem S_4_2_sky_local_section_v1 (hBr : T_4_2_sky_branch) (hEs : T_4_2_sky_branch_estimates)
    (hFR : T_4_2_flow_reparam) (hN : T_4_2_null_readout) : T_4_2_sky_local_section := by
  unfold T_4_2_sky_local_section
  intro g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x c ζ hx hζ1 hζ2
  obtain ⟨hspec, -⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  obtain ⟨hnull, hread⟩ := hN
  have hD' := hD
  obtain ⟨-, -, -, -, hg, hF, hflow, hdirK, hρ, hγa, -, hvel, -⟩ := hD'
  have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
  have hTr : 3 * r ≤ T := le_trans h3r hTm
  have hH := (hspec x c ζ hx hζ1 hζ2).1
  obtain ⟨-, -, -, hEst⟩ := hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x c ζ hx hζ1 hζ2
  obtain ⟨hτb, -, -, hsu, -⟩ := hEst _ _ _ hH
  set k := (F x).mulVec (nullDir c ζ) with hkdef
  set w := (skyBranch F γ Tm r x c ζ).1 with hwdef
  set s := (skyBranch F γ Tm r x c ζ).2.1 with hsdef
  set τ := (skyBranch F γ Tm r x c ζ).2.2 with hτdef
  obtain ⟨hwC, hs0, hτT, hγτ, hdτ⟩ := hH
  have hs0s : s ≠ 0 := hs0
  have hKk : ‖k‖ < K := hdirK c x ζ hxR (by linarith) (by linarith)
  have hyR : ‖hitBase c w‖ < R := lt_of_lt_of_le hwC.1 hrR
  have hκK : ‖canonDir F c w‖ < K := hdirK c _ (w 3, w 4) hyR hwC.2.1 hwC.2.2
  set t₀ := -(s * τ) with ht₀def
  have ht₀b : ‖t₀‖ ≤ 23 / 20 * (32 / 15 * ‖x‖) := by
    rw [ht₀def, norm_neg, norm_mul]
    exact mul_le_mul hsu hτb (norm_nonneg _) (by norm_num)
  have ht₀T : ‖t₀‖ < T := by linarith [norm_nonneg x]
  have hτT' : ‖τ‖ < T := lt_of_lt_of_le hτT hTm
  have hFR' := hFR g γ ρ₀ R K T (fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩) hflow hρ
  have hzero : τ + s⁻¹ * t₀ = 0 := by
    rw [ht₀def, mul_neg, ← mul_assoc, inv_mul_cancel₀ hs0s, one_mul, add_neg_cancel]
  have h0 := hFR' x k τ s⁻¹ hxR hKk hτT' (by rw [hγτ]; exact hyR)
    (by rw [hdτ, smul_smul, inv_mul_cancel₀ hs0s, one_smul]; exact hκK) t₀ ht₀T
    (by rw [hzero, norm_zero]; linarith)
  rw [hγτ, hdτ, smul_smul, inv_mul_cancel₀ hs0s, one_smul, hzero] at h0
  obtain ⟨hx0, hk0, -⟩ := hflow.2 x k hxR hKk
  rw [hx0, hk0] at h0
  -- the section
  obtain ⟨X, hX⟩ : ∃ X : (Fin 5 → ℂ) × ℂ → Point,
      X = fun p => γ (hitBase c p.1) (canonDir F c p.1) p.2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : (Fin 5 → ℂ) × ℂ → Point,
      V = fun p => deriv (γ (hitBase c p.1) (canonDir F c p.1)) p.2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : (Fin 5 → ℂ) × ℂ → Point,
      U = fun p => ((F (X p))⁻¹).mulVec (V p) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : (Fin 5 → ℂ) × ℂ → ℂ × ℂ,
      Z = fun p => (U p (p1Other c.1, p1Hat c.2) / U p (p1Hat c.1, p1Hat c.2), U p (p1Hat c.1, p1Other c.2) / U p (p1Hat c.1, p1Hat c.2)) := ⟨_, rfl⟩
  set p₀ : (Fin 5 → ℂ) × ℂ := (w, t₀) with hp₀
  have hX0 : X p₀ = x := by rw [hX]; exact h0.1
  have hV0 : V p₀ = s⁻¹ • k := by rw [hV]; exact h0.2
  have hFx := hF.2 x (mem_ball_zero_iff.mpr hxR)
  have hdetx := S_4_2_sky_local_section_v1.det_ne _ _ hFx.2.1
  have hU0 : U p₀ = s⁻¹ • nullDir c ζ := by
    rw [hU]
    show ((F (X p₀))⁻¹).mulVec (V p₀) = _
    rw [hX0, hV0, hkdef, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetx), Matrix.one_mulVec]
  have hUh0 : U p₀ (p1Hat c.1, p1Hat c.2) = s⁻¹ := by
    rw [hU0, Pi.smul_apply, S_4_2_sky_local_section_v1.nullDir_hat, smul_eq_mul, mul_one]
  have hsi : s⁻¹ ≠ 0 := inv_ne_zero hs0s
  have hZ0 : Z p₀ = ζ := by
    obtain ⟨n1, n2⟩ := S_4_2_sky_local_section_v1.nullDir_oh c ζ
    rw [hZ]
    show (U p₀ (p1Other c.1, p1Hat c.2) / U p₀ (p1Hat c.1, p1Hat c.2), U p₀ (p1Hat c.1, p1Other c.2) / U p₀ (p1Hat c.1, p1Hat c.2)) = ζ
    rw [hUh0, hU0, Pi.smul_apply, Pi.smul_apply, n1, n2, smul_eq_mul, smul_eq_mul,
      mul_div_cancel_left₀ _ hsi, mul_div_cancel_left₀ _ hsi]
  -- differentiability
  have hq0 : ((hitBase c w, canonDir F c w, t₀) : Point × Point × ℂ) ∈ flowDom R K T :=
    ⟨hyR, hκK, ht₀T⟩
  have hin : DifferentiableAt ℂ (fun p : (Fin 5 → ℂ) × ℂ =>
      ((hitBase c p.1, canonDir F c p.1, p.2) : Point × Point × ℂ)) p₀ := by
    have hfst : DifferentiableAt ℂ (fun p : (Fin 5 → ℂ) × ℂ => p.1) p₀ := differentiableAt_fst
    have hY := ((S_4_2_sky_local_section_v1.hitBase_diff c) w).comp p₀ hfst
    have hK := (S_4_2_sky_local_section_v1.canonDir_diff g F R hF c w hyR).comp p₀ hfst
    exact hY.prodMk (hK.prodMk differentiableAt_snd)
  have hXd : DifferentiableAt ℂ X p₀ := by
    rw [hX]
    exact (hγa _ hq0).differentiableAt.comp p₀ hin
  have hVeq : V =ᶠ[𝓝 p₀] fun p => fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (hitBase c p.1, canonDir F c p.1, p.2) ((0 : Point), (0 : Point), (1 : ℂ)) := by
    filter_upwards [hin.continuousAt.preimage_mem_nhds
      ((S_4_2_sky_local_section_v1.flowDom_open R K T).mem_nhds hq0)] with p hp
    have hl : HasDerivAt (fun t : ℂ => ((hitBase c p.1, canonDir F c p.1, t) : Point × Point × ℂ))
        ((0 : Point), (0 : Point), (1 : ℂ)) p.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have h := ((hγa _ hp).differentiableAt.hasFDerivAt).comp_hasDerivAt p.2 hl
    rw [hV]
    exact h.deriv
  have hVd : DifferentiableAt ℂ V p₀ := by
    have h1 := ((hγa.fderiv _ hq0).differentiableAt).comp p₀ hin
    have h2 := (ContinuousLinearMap.apply ℂ Point
      ((0 : Point), (0 : Point), (1 : ℂ))).differentiableAt.comp p₀ h1
    exact h2.congr_of_eventuallyEq hVeq
  have hFa : ∀ i j, AnalyticAt ℂ (fun y => F y i j) (X p₀) := by
    rw [hX0]
    exact hFx.1
  have hdetX : (F (X p₀)).det ≠ 0 := by rw [hX0]; exact hdetx
  have hUd : DifferentiableAt ℂ U p₀ := by
    rw [hU, differentiableAt_pi]
    intro m
    simp only [Matrix.mulVec, dotProduct]
    apply DifferentiableAt.fun_sum
    intro b _
    have h1 := (AnalyticMatrixInverse.analyticAt_inverse_component F hFa hdetX m b
      ).differentiableAt.comp p₀ hXd
    exact h1.mul (differentiableAt_pi.mp hVd b)
  have hUc := differentiableAt_pi.mp hUd
  have hUh0' : U p₀ (p1Hat c.1, p1Hat c.2) ≠ 0 := by rw [hUh0]; exact hsi
  have hZd : DifferentiableAt ℂ Z p₀ := by
    rw [hZ]
    have dd : ∀ q : Index, DifferentiableAt ℂ (fun p => U p q / U p (p1Hat c.1, p1Hat c.2)) p₀ := by
      intro q
      have := (hUc q).mul ((hUc (p1Hat c.1, p1Hat c.2)).inv hUh0')
      have heq : (fun p => U p q / U p (p1Hat c.1, p1Hat c.2)) =
          (fun p => U p q) * (fun p => U p (p1Hat c.1, p1Hat c.2))⁻¹ := by
        funext p
        simp [div_eq_mul_inv]
      rw [heq]
      exact this
    have d1 := dd (p1Other c.1, p1Hat c.2)
    have d2 := dd (p1Hat c.1, p1Other c.2)
    exact d1.prodMk d2
  -- the time derivative of the base point
  have hXt : fderiv ℂ X p₀ (0, 1) = s⁻¹ • k := by
    have hl : HasDerivAt (fun t : ℂ => ((w, t) : (Fin 5 → ℂ) × ℂ)) ((0 : Fin 5 → ℂ), (1 : ℂ)) t₀ :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h := hXd.hasFDerivAt.comp_hasDerivAt t₀ hl
    have hfun : (X ∘ fun t : ℂ => ((w, t) : (Fin 5 → ℂ) × ℂ)) =
        γ (hitBase c w) (canonDir F c w) := by
      rw [hX]
      rfl
    rw [hfun] at h
    rw [← h.deriv, ← hV0, hV]
  refine ⟨X, Z, t₀, hX0, hZ0, hXd, hZd, hXt, ?_⟩
  -- the eventual conditions
  have e1 : ∀ᶠ p in 𝓝 p₀, ‖X p‖ < r / 5 :=
    ContinuousAt.eventually_lt (f := fun p => ‖X p‖) (g := fun _ => r / 5)
      hXd.continuousAt.norm continuousAt_const (by show ‖X p₀‖ < r / 5; rw [hX0]; exact hx)
  have e2 : ∀ᶠ p in 𝓝 p₀, ‖(Z p).1‖ < 5 / 4 :=
    ContinuousAt.eventually_lt (f := fun p => ‖(Z p).1‖) (g := fun _ => 5 / 4)
      hZd.continuousAt.fst.norm continuousAt_const
      (by show ‖(Z p₀).1‖ < 5 / 4; rw [hZ0]; exact hζ1)
  have e3 : ∀ᶠ p in 𝓝 p₀, ‖(Z p).2‖ < 5 / 4 :=
    ContinuousAt.eventually_lt (f := fun p => ‖(Z p).2‖) (g := fun _ => 5 / 4)
      hZd.continuousAt.snd.norm continuousAt_const
      (by show ‖(Z p₀).2‖ < 5 / 4; rw [hZ0]; exact hζ2)
  have e4 : ∀ᶠ p in 𝓝 p₀, p.1 ∈ canonChart r c :=
    continuous_fst.continuousAt.preimage_mem_nhds
      ((S_4_2_sky_local_section_v1.chart_open r c).mem_nhds hwC)
  have e5 : ∀ᶠ p in 𝓝 p₀, U p (p1Hat c.1, p1Hat c.2) ≠ 0 := (hUc (p1Hat c.1, p1Hat c.2)).continuousAt.eventually_ne hUh0'
  have hτ0 : ‖-(p₀.2 * U p₀ (p1Hat c.1, p1Hat c.2))‖ < Tm := by
    rw [hUh0]
    show ‖-(t₀ * s⁻¹)‖ < Tm
    rw [ht₀def, neg_mul, neg_neg, mul_comm s τ, mul_assoc, mul_inv_cancel₀ hs0s, mul_one]
    exact hτT
  have e6 : ∀ᶠ p in 𝓝 p₀, ‖-(p.2 * U p (p1Hat c.1, p1Hat c.2))‖ < Tm :=
    ContinuousAt.eventually_lt (f := fun p => ‖-(p.2 * U p (p1Hat c.1, p1Hat c.2))‖) (g := fun _ => Tm)
      ((continuous_snd.continuousAt.mul (hUc (p1Hat c.1, p1Hat c.2)).continuousAt).neg.norm) continuousAt_const hτ0
  have e7 : ∀ᶠ p in 𝓝 p₀, ‖p.2‖ < T :=
    ContinuousAt.eventually_lt (f := fun p : (Fin 5 → ℂ) × ℂ => ‖p.2‖) (g := fun _ => T)
      continuous_snd.continuousAt.norm continuousAt_const ht₀T
  filter_upwards [e1, e2, e3, e4, e5, e6, e7] with p h1 h2 h3 h4 h5 h6 h7
  refine ⟨h1, h2, h3, ?_⟩
  have hXR : ‖X p‖ < R := by linarith [norm_nonneg (X p)]
  have hy''R : ‖hitBase c p.1‖ < R := lt_of_lt_of_le h4.1 hrR
  have hκ''K : ‖canonDir F c p.1‖ < K := hdirK c _ (p.1 3, p.1 4) hy''R h4.2.1 h4.2.2
  -- the direction of the section is the null ray of `p.1`
  have hFX := hF.2 (X p) (mem_ball_zero_iff.mpr hXR)
  have hdetXp := S_4_2_sky_local_section_v1.det_ne _ _ hFX.2.1
  have hFy := hF.2 (hitBase c p.1) (mem_ball_zero_iff.mpr hy''R)
  have hFU : (F (X p)).mulVec (U p) = V p := by
    rw [hU]
    show (F (X p)).mulVec (((F (X p))⁻¹).mulVec (V p)) = V p
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetXp),
      Matrix.one_mulVec]
  have hXp : γ (hitBase c p.1) (canonDir F c p.1) p.2 = X p := by rw [hX]
  have hVp : deriv (γ (hitBase c p.1) (canonDir F c p.1)) p.2 = V p := by rw [hV]
  have hUU : metricPair metric (U p) (U p) = 0 := by
    rw [← hFX.2.1, S_4_2_sky_local_section_v1.pair_frame, hFU, ← hXp, ← hVp,
      (hvel (hitBase c p.1) (canonDir F c p.1) p.2 hy''R hκ''K h7).2]
    show metricPair (g (hitBase c p.1)) ((F (hitBase c p.1)).mulVec (nullDir c (p.1 3, p.1 4)))
      ((F (hitBase c p.1)).mulVec (nullDir c (p.1 3, p.1 4))) = 0
    rw [← S_4_2_sky_local_section_v1.pair_frame, hFy.2.1]
    exact hnull c _
  have hUn := hread c (U p) hUU h5
  have hnZ : nullDir c (Z p) = (U p (p1Hat c.1, p1Hat c.2))⁻¹ • U p := by
    have : Z p = (U p (p1Other c.1, p1Hat c.2) / U p (p1Hat c.1, p1Hat c.2), U p (p1Hat c.1, p1Other c.2) / U p (p1Hat c.1, p1Hat c.2)) := by rw [hZ]
    rw [this]
    calc nullDir c (U p (p1Other c.1, p1Hat c.2) / U p (p1Hat c.1, p1Hat c.2),
          U p (p1Hat c.1, p1Other c.2) / U p (p1Hat c.1, p1Hat c.2)) =
        (U p (p1Hat c.1, p1Hat c.2))⁻¹ • (U p (p1Hat c.1, p1Hat c.2) •
          nullDir c (U p (p1Other c.1, p1Hat c.2) / U p (p1Hat c.1, p1Hat c.2),
            U p (p1Hat c.1, p1Other c.2) / U p (p1Hat c.1, p1Hat c.2))) := by
          rw [smul_smul, inv_mul_cancel₀ h5, one_smul]
      _ = (U p (p1Hat c.1, p1Hat c.2))⁻¹ • U p := by rw [← hUn]
  have hdir : (F (X p)).mulVec (nullDir c (Z p)) = (U p (p1Hat c.1, p1Hat c.2))⁻¹ • V p := by
    rw [hnZ, Matrix.mulVec_smul, hFU]
  -- the reparametrized ray hits `p.1`
  set u := -(p.2 * U p (p1Hat c.1, p1Hat c.2)) with hudef
  have hau : p.2 + (U p (p1Hat c.1, p1Hat c.2))⁻¹ * u = 0 := by
    rw [hudef, mul_neg, ← mul_assoc, mul_comm (U p (p1Hat c.1, p1Hat c.2))⁻¹ p.2, mul_assoc, inv_mul_cancel₀ h5,
      mul_one, add_neg_cancel]
  have hR := hFR' (hitBase c p.1) (canonDir F c p.1) p.2 (U p (p1Hat c.1, p1Hat c.2))⁻¹ hy''R hκ''K h7
    (by rw [hXp]; exact hXR)
    (by rw [hVp, ← hdir]; exact hdirK c (X p) (Z p) hXR (by linarith) (by linarith)) u
    (by linarith) (by rw [hau, norm_zero]; linarith)
  rw [hXp, hVp, hau] at hR
  obtain ⟨hy0, hk0', -⟩ := hflow.2 (hitBase c p.1) (canonDir F c p.1) hy''R hκ''K
  rw [hy0, hk0'] at hR
  have hhit : skyHits F γ Tm r (X p) c (Z p) p.1 (U p (p1Hat c.1, p1Hat c.2))⁻¹ u := by
    refine ⟨h4, inv_ne_zero h5, h6, ?_, ?_⟩
    · rw [hdir]
      exact hR.1
    · rw [hdir]
      exact hR.2
  exact ((hspec (X p) c (Z p) h1 h2 h3).2 p.1 _ _ hhit).1.symm

end ProjectiveTwistorEinsteinGerms.Cards
