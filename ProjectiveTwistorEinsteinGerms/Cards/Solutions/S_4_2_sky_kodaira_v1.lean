module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_form_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_jacobi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_open_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators Matrix

theorem S_4_2_sky_kodaira_v1.hitBase_line (c : Bool × Bool) (Φ : ℂ → (Fin 5 → ℂ))
    (Φ' : Fin 5 → ℂ) (t : ℂ) (hΦ : HasDerivAt Φ Φ' t) :
    HasDerivAt (fun s => hitBase c (Φ s)) (hitBase c Φ') t := by
  have hc := hasDerivAt_pi.mp hΦ
  rw [hasDerivAt_pi]
  intro p
  unfold hitBase
  split_ifs
  · exact hasDerivAt_const t 0
  · exact hc 0
  · exact hc 1
  · exact hc 2

theorem S_4_2_sky_kodaira_v1.pair_frame (A M : Matrix Index Index ℂ) (u w : Point) :
    metricPair (Aᵀ * M * A) u w = metricPair M (A.mulVec u) (A.mulVec w) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_sky_kodaira_v1.lin2 (M : Matrix Index Index ℂ) (u x : Point) (a b : ℂ) :
    metricPair M (a • u) (x + b • u) = a * (metricPair M u x + b * metricPair M u u) := by
  simp only [metricPair, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

theorem S_4_2_sky_kodaira_v1.pair_smul (M : Matrix Index Index ℂ) (u x : Point) (a : ℂ) :
    metricPair M (a • u) x = a * metricPair M u x := by
  simp only [metricPair, smul_dotProduct, smul_eq_mul]

theorem S_4_2_sky_kodaira_v1.pair_diff (g : MetricField) (y k : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) y) :
    DifferentiableAt ℂ (fun p : Point × Point => metricPair (g p.1) p.2 p.2) (y, k) := by
  have hgd : ∀ a b, DifferentiableAt ℂ (fun p : Point × Point => g p.1 a b) (y, k) := by
    intro a b
    have h1 := (hg a b).differentiableAt
    have h2 : DifferentiableAt ℂ (fun p : Point × Point => p.1) (y, k) := differentiableAt_fst
    exact h1.comp (y, k) h2
  have hcomp : ∀ a, DifferentiableAt ℂ (fun p : Point × Point => p.2 a) (y, k) :=
    fun a => differentiableAt_pi.mp differentiableAt_snd a
  simp only [metricPair, dotProduct, Matrix.mulVec]
  apply DifferentiableAt.fun_sum
  intro a _
  apply (hcomp a).mul
  apply DifferentiableAt.fun_sum
  intro b _
  exact (hgd a b).mul (hcomp b)

/-- The frame image of a fixed vector is holomorphic in the base point. -/
theorem S_4_2_sky_kodaira_v1.frame_diff (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (R : ℝ) (hF : IsRadialFrameOn g R F) (n x : Point) (hx : ‖x‖ < R) :
    DifferentiableAt ℂ (fun x' => (F x').mulVec n) x := by
  rw [differentiableAt_pi]
  intro m
  simp only [Matrix.mulVec, dotProduct]
  apply DifferentiableAt.fun_sum
  intro b _
  exact ((hF.2 _ (mem_ball_zero_iff.mpr hx)).1 m b).differentiableAt.mul_const _

/-- One factor of the normalization: `p1Spinor a ζ = m • p1Spinor (p1Normal a ζ)`. -/
theorem S_4_2_sky_kodaira_v1.spin_normal (a : Bool) (ζ : ℂ) (s : SpinIndex) :
    p1Spinor a ζ s = (if ‖ζ‖ ≤ 1 then 1 else ζ) *
      p1Spinor (p1Normal a ζ).1 (p1Normal a ζ).2 s := by
  unfold p1Normal
  by_cases h : ‖ζ‖ ≤ 1
  · simp [h]
  · have hζ : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact h zero_le_one
    simp only [h, ↓reduceIte]
    cases a <;> fin_cases s <;> simp [p1Spinor, p1Hat, hζ]

theorem S_4_2_sky_kodaira_v1.nullDir_normal (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z) := by
  funext p
  simp only [nullDir, Pi.smul_apply, smul_eq_mul, skyMult, skyChart, skyCoord]
  rw [S_4_2_sky_kodaira_v1.spin_normal a z.1 p.1, S_4_2_sky_kodaira_v1.spin_normal b z.2 p.2]
  ring

theorem S_4_2_sky_kodaira_v1.skyMult_ne (z : ℂ × ℂ) : skyMult z ≠ 0 := by
  unfold skyMult
  apply mul_ne_zero
  · split_ifs with h
    · exact one_ne_zero
    · intro h0
      rw [h0, norm_zero] at h
      exact h zero_le_one
  · split_ifs with h
    · exact one_ne_zero
    · intro h0
      rw [h0, norm_zero] at h
      exact h zero_le_one

theorem S_4_2_sky_kodaira_v1.normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem S_4_2_sky_kodaira_v1 (hBr : T_4_2_sky_branch) (hFH : T_4_2_hilbert_form_holo)
    (hTR : T_4_2_hilbert_transition) (hJ : T_4_2_hilbert_jacobi) (hOH : T_4_2_hit_open_holo)
    (hN : T_4_2_null_readout) : T_4_2_sky_kodaira := by
  unfold T_4_2_sky_kodaira
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hx v a b z j hj
  obtain ⟨hspec, hbhol⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  obtain ⟨heval, -⟩ := hFH g F γ ρ₀ R K T r ι e hD hrR
  obtain ⟨hnull, -⟩ := hN
  have hD' := hD
  obtain ⟨-, -, hRρ, -, hg, hF, hflow, hdirK, hρ, hγa, -, hvel, -⟩ := hD'
  set c := skyChart a b z with hc
  set ζ := skyCoord a b z with hζ
  set i₀ := e.symm c with hi₀
  have hei : e i₀ = c := by rw [hi₀, Equiv.apply_symm_apply]
  have hζ1 : ‖ζ.1‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_sky_kodaira_v1.normal_le a z.1) (by norm_num)
  have hζ2 : ‖ζ.2‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_sky_kodaira_v1.normal_le b z.2) (by norm_num)
  have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
  -- the branch as a function of the base point
  set B : Point → (Fin 5 → ℂ) × ℂ × ℂ := fun x' => skyBranch F γ Tm r x' c ζ with hB
  set Kd : Point → Point := fun x' => (F x').mulVec (nullDir c ζ) with hKd
  have hSo : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧
      ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hBd : DifferentiableAt ℂ B x := by
    have h1 := ((hbhol c) (x, ζ) ⟨hx, hζ1, hζ2⟩).differentiableAt
      (hSo.mem_nhds ⟨hx, hζ1, hζ2⟩)
    have h2 : DifferentiableAt ℂ (fun x' : Point => ((x', ζ) : Point × (ℂ × ℂ))) x := by
      fun_prop
    have h3 : DifferentiableAt ℂ ((fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 c q.2) ∘
        (fun x' : Point => ((x', ζ) : Point × (ℂ × ℂ)))) x := h1.comp x h2
    exact h3
  have hwd : DifferentiableAt ℂ (fun x' => (B x').1) x := hBd.fst
  have hτd : DifferentiableAt ℂ (fun x' => (B x').2.2) x := hBd.snd.snd
  have hKdd : DifferentiableAt ℂ Kd x := S_4_2_sky_kodaira_v1.frame_diff g F R hF _ x hxR
  -- the hit at the base point
  obtain ⟨hwC, hs0, hτT0, hpos0, hvel0⟩ := (hspec x c ζ hx hζ1 hζ2).1
  have hwO : (B x).1 ∈ hitOverlap F γ Tm r (e i₀) (e j) := hj
  obtain ⟨hOo, hφd⟩ := hOH g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i₀ j
  have hdφ : DifferentiableAt ℂ (φ i₀ j) (B x).1 :=
    (hφd _ hwO).differentiableAt (hOo.mem_nhds hwO)
  -- skyKod through the chart transition
  have hkod : skyKod φ (hilbertForm g F e) (skyFamily F γ Tm r e) x v a b z j =
      hilbertForm g F e j (φ i₀ j (B x).1) (fderiv ℂ (φ i₀ j) (B x).1
        (fderiv ℂ (fun x' => (B x').1) x v)) := by
    unfold skyKod atlasCoord
    show hilbertForm g F e j (φ i₀ j (B x).1)
        (fderiv ℂ (fun x' => φ i₀ j (B x').1) x v) = _
    rw [show (fun x' => φ i₀ j (B x').1) = φ i₀ j ∘ (fun x' => (B x').1) from rfl,
      fderiv_comp x hdφ hwd]
    rfl
  rw [hkod, (hTR g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i₀ j).2 _ hwO, heval, hei]
  -- the derivative of the hit point
  set δ := fderiv ℂ (fun x' => (B x').1) x v with hδ
  have hline : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hl0 : x = (fun t : ℂ => x + t • v) 0 := by simp
  have hlt : Tendsto (fun t : ℂ => x + t • v) (𝓝 0) (𝓝 x) := by
    have h := hline.continuousAt.tendsto
    have h0 : x + (0 : ℂ) • v = x := by simp
    rw [h0] at h
    exact h
  have hballo : IsOpen {x' : Point | ‖x'‖ < r / 5} := isOpen_lt continuous_norm continuous_const
  have hwl := hwd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hl0
  have hyl := S_4_2_sky_kodaira_v1.hitBase_line c _ _ 0 hwl
  have hkl := hKdd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hl0
  have htl := hτd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hl0
  have hin := hline.prodMk (hkl.prodMk htl)
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Point × Point × ℂ → Point,
      Gm = fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2 := ⟨_, rfl⟩
  have hG : ∀ (x' k' : Point) (t' : ℂ), Gm (x', k', t') = γ x' k' t' := by
    intro x' k' t'
    rw [hGm]
  have hKx : ‖Kd x‖ < K := hdirK c x ζ hxR (by linarith) (by linarith)
  have hτ0T : ‖(B x).2.2‖ < T := lt_of_lt_of_le hτT0 hTm
  have hq0 : ((x, Kd x, (B x).2.2) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hxR, hKx, hτ0T⟩
  have hGd : DifferentiableAt ℂ Gm (x, Kd x, (B x).2.2) := by
    rw [hGm]
    exact (hγa _ hq0).differentiableAt
  have h3 := hGd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hin (by simp)
  have hu : fderiv ℂ Gm (x, Kd x, (B x).2.2) (v, fderiv ℂ Kd x v, fderiv ℂ (fun x' => (B x').2.2) x v) =
      hitBase c δ := by
    refine (h3.congr_of_eventuallyEq ?_).unique hyl
    filter_upwards [hlt.eventually (hballo.mem_nhds hx)] with t ht
    obtain ⟨-, -, -, hh, -⟩ := (hspec (x + t • v) c ζ ht hζ1 hζ2).1
    simp only [Function.comp_apply, hG]
    exact hh.symm
  have hsplit : ((v, fderiv ℂ Kd x v, fderiv ℂ (fun x' => (B x').2.2) x v) :
      Point × Point × ℂ) = (v, fderiv ℂ Kd x v, (0 : ℂ)) +
      fderiv ℂ (fun x' => (B x').2.2) x v • ((0 : Point), (0 : Point), (1 : ℂ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul] at hu
  have hV : fderiv ℂ Gm (x, Kd x, (B x).2.2) ((0 : Point), (0 : Point), (1 : ℂ)) =
      deriv (γ x (Kd x)) (B x).2.2 := by
    have hl' : HasDerivAt (fun t : ℂ => ((x, Kd x, t) : Point × Point × ℂ))
        ((0 : Point), (0 : Point), (1 : ℂ)) (B x).2.2 :=
      (hasDerivAt_const _ x).prodMk ((hasDerivAt_const _ (Kd x)).prodMk (hasDerivAt_id _))
    have h := hGd.hasFDerivAt.comp_hasDerivAt (B x).2.2 hl'
    have hfun : (Gm ∘ fun t : ℂ => ((x, Kd x, t) : Point × Point × ℂ)) = γ x (Kd x) := by
      funext t
      exact hG _ _ _
    rw [hfun] at h
    exact h.deriv.symm
  -- the chart direction at the hit is `s⁻¹` times the velocity
  have hkc : canonDir F c (B x).1 = ((B x).2.1)⁻¹ • deriv (γ x (Kd x)) (B x).2.2 := by
    rw [hvel0, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  -- nullness
  have hFx := hF.2 x (mem_ball_zero_iff.mpr hxR)
  have hcons := fun x' k' t' hx' hk' ht' => (hvel x' k' t' hx' hk' ht').2
  have hVV : metricPair (g (γ x (Kd x) (B x).2.2)) (deriv (γ x (Kd x)) (B x).2.2)
      (deriv (γ x (Kd x)) (B x).2.2) = 0 := by
    rw [hcons x (Kd x) _ hxR hKx hτ0T]
    show metricPair (g x) ((F x).mulVec (nullDir c ζ)) ((F x).mulVec (nullDir c ζ)) = 0
    rw [← S_4_2_sky_kodaira_v1.pair_frame, hFx.2.1]
    exact hnull c ζ
  have hpd := S_4_2_sky_kodaira_v1.pair_diff g x (Kd x) (hg x (lt_trans hxR hRρ)).1
  have hcond : fderiv ℂ (fun p : Point × Point => metricPair (g p.1) p.2 p.2) (x, Kd x)
      (v, fderiv ℂ Kd x v) = 0 := by
    have hP := hpd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline.prodMk hkl) (by simp)
    refine (((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_).unique hP).symm
    have hRo : IsOpen {x' : Point | ‖x'‖ < R} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hlt.eventually (hRo.mem_nhds hxR)] with t ht
    have hFt := hF.2 _ (mem_ball_zero_iff.mpr ht)
    simp only [Function.comp_apply]
    show metricPair (g (x + t • v)) ((F (x + t • v)).mulVec (nullDir c ζ))
      ((F (x + t • v)).mulVec (nullDir c ζ)) = 0
    rw [← S_4_2_sky_kodaira_v1.pair_frame, hFt.2.1]
    exact hnull c ζ
  have hjac := hJ g γ ρ₀ R K T hg hRρ hflow hγa hρ hcons x (Kd x) v (fderiv ℂ Kd x v)
    hxR hKx hcond (B x).2.2 hτ0T
  rw [← hGm] at hjac
  rw [← hu, hV, ← hpos0, hkc, S_4_2_sky_kodaira_v1.lin2, hVV, hjac, mul_zero, add_zero]
  -- compare with the twist
  show (hitSpeed F γ Tm e φ i₀ j (B x).1)⁻¹ * (((B x).2.1)⁻¹ * metricPair (g x) (Kd x) v) =
    (skyMult z * (B x).2.1 * hitSpeed F γ Tm e φ i₀ j (B x).1)⁻¹ *
      metricPair (g x) ((F x).mulVec (nullDir (a, b) z)) v
  rw [S_4_2_sky_kodaira_v1.nullDir_normal a b z, Matrix.mulVec_smul,
    S_4_2_sky_kodaira_v1.pair_smul]
  have hm := S_4_2_sky_kodaira_v1.skyMult_ne z
  rw [mul_inv, mul_inv]
  field_simp
  rfl

end ProjectiveTwistorEinsteinGerms.Cards
