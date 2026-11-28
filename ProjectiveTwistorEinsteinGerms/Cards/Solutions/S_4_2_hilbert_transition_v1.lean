module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_form_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_local_time
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_jacobi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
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

theorem S_4_2_hilbert_transition_v1.hitBase_diff (c : Bool × Bool) :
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

theorem S_4_2_hilbert_transition_v1.nullDir_diff (c : Bool × Bool) :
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

theorem S_4_2_hilbert_transition_v1.canonDir_diff (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (R : ℝ) (hF : IsRadialFrameOn g R F) (c : Bool × Bool)
    (w : Fin 5 → ℂ) (hw : ‖hitBase c w‖ < R) : DifferentiableAt ℂ (canonDir F c) w := by
  have hfun : canonDir F c = fun w => (F (hitBase c w)).mulVec (nullDir c (w 3, w 4)) := rfl
  rw [hfun, differentiableAt_pi]
  intro m
  simp only [Matrix.mulVec, dotProduct]
  apply DifferentiableAt.fun_sum
  intro b _
  have h1 := ((hF.2 _ (mem_ball_zero_iff.mpr hw)).1 m b).differentiableAt.comp w
    (S_4_2_hilbert_transition_v1.hitBase_diff c w)
  have h2 := differentiableAt_pi.mp (S_4_2_hilbert_transition_v1.nullDir_diff c w) b
  exact h1.mul h2

/-- `hitBase` is linear, so it commutes with derivatives along curves. -/
theorem S_4_2_hilbert_transition_v1.hitBase_line (c : Bool × Bool) (Φ : ℂ → (Fin 5 → ℂ))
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

theorem S_4_2_hilbert_transition_v1.pair_frame (A M : Matrix Index Index ℂ) (u w : Point) :
    metricPair (Aᵀ * M * A) u w = metricPair M (A.mulVec u) (A.mulVec w) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_hilbert_transition_v1.lin2 (M : Matrix Index Index ℂ) (u x : Point) (a b : ℂ) :
    metricPair M (a • u) (x + b • u) = a * (metricPair M u x + b * metricPair M u u) := by
  simp only [metricPair, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

theorem S_4_2_hilbert_transition_v1.pair_diff (g : MetricField) (y k : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) y) :
    DifferentiableAt ℂ (fun p : Point × Point => metricPair (g p.1) p.2 p.2) (y, k) := by
  have hgd : ∀ a b, DifferentiableAt ℂ (fun p : Point × Point => g p.1 a b) (y, k) := by
    intro a b
    have h1 := (hg a b).differentiableAt
    have h2 : DifferentiableAt ℂ (fun p : Point × Point => p.1) (y, k) := differentiableAt_fst
    have h3 := h1.comp (y, k) h2
    exact h3
  have hcomp : ∀ a, DifferentiableAt ℂ (fun p : Point × Point => p.2 a) (y, k) :=
    fun a => differentiableAt_pi.mp differentiableAt_snd a
  simp only [metricPair, dotProduct, Matrix.mulVec]
  apply DifferentiableAt.fun_sum
  intro a _
  apply (hcomp a).mul
  apply DifferentiableAt.fun_sum
  intro b _
  exact (hgd a b).mul (hcomp b)

theorem S_4_2_hilbert_transition_v1 (hFH : T_4_2_hilbert_form_holo) (hS : T_4_2_hit_speed)
    (hLT : T_4_2_hit_local_time) (hJ : T_4_2_hilbert_jacobi) (hU : T_4_2_hit_unique)
    (hOH : T_4_2_hit_open_holo) (hN : T_4_2_null_readout) : T_4_2_hilbert_transition := by
  unfold T_4_2_hilbert_transition
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j
  have hFH' := hFH
  unfold T_4_2_hilbert_form_holo at hFH'
  obtain ⟨heval, -⟩ := hFH' g F γ ρ₀ R K T r ι e hD hrR
  have hS' := hS
  unfold T_4_2_hit_speed at hS'
  obtain ⟨hS1, -, -⟩ := hS' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hLT' := hLT
  unfold T_4_2_hit_local_time at hLT'
  have hU' := hU
  unfold T_4_2_hit_unique at hU'
  have hOH' := hOH
  unfold T_4_2_hit_open_holo at hOH'
  obtain ⟨hOo, hφd⟩ := hOH' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j
  have hJ' := hJ
  unfold T_4_2_hilbert_jacobi at hJ'
  have hN' := hN
  unfold T_4_2_null_readout at hN'
  obtain ⟨hnull, -⟩ := hN'
  have hD' := hD
  obtain ⟨-, -, hRρ, -, hg, hF, hflow, hdirK, hρ, hγa, -, hvel, -⟩ := hD'
  -- the local hit data, with the chosen velocity factor
  have hloc : ∀ w₀ ∈ hitOverlap F γ Tm r (e i) (e j), ∃ τ s : (Fin 5 → ℂ) → ℂ,
      DifferentiableAt ℂ τ w₀ ∧ DifferentiableAt ℂ s w₀ ∧
      ∀ᶠ w in 𝓝 w₀, w ∈ hitOverlap F γ Tm r (e i) (e j) ∧
        canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) (s w) (τ w) ∧
        s w = hitSpeed F γ Tm e φ i j w := by
    intro w₀ hw₀
    obtain ⟨τ, s, hτ, hs, hev⟩ := hLT' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j w₀ hw₀
    refine ⟨τ, s, hτ, hs, ?_⟩
    filter_upwards [hev] with w hw
    obtain ⟨hwO, hhit⟩ := hw
    refine ⟨hwO, hhit, ?_⟩
    obtain ⟨-, τ', hhit'⟩ := hS1 i j w hwO
    have hwO' := hwO
    obtain ⟨hwU, -⟩ := hwO'
    obtain ⟨hw1U, -⟩ := hφ i j w hwO
    exact (hU' g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e j) w (φ i j w) (φ i j w) _ _ _ _
      hwU hw1U hw1U hhit hhit').2.1
  refine ⟨?_, ?_⟩
  · intro w₀ hw₀
    obtain ⟨τ, s, -, hs, hev⟩ := hloc w₀ hw₀
    have hs0 : s w₀ ≠ 0 := by
      rw [(hev.self_of_nhds).2.2]
      exact (hS1 i j w₀ hw₀).1
    have hc : DifferentiableAt ℂ (fun w => (s w)⁻¹) w₀ := hs.inv hs0
    have hceq : hitContactScale F γ Tm e φ i j =ᶠ[𝓝 w₀] (fun w => (s w)⁻¹) := by
      filter_upwards [hev] with w hw
      show (hitSpeed F γ Tm e φ i j w)⁻¹ = (s w)⁻¹
      rw [hw.2.2]
    exact (hc.congr_of_eventuallyEq hceq).differentiableWithinAt
  · intro w₀ hw₀ v
    obtain ⟨τ, s, hτ, -, hev⟩ := hloc w₀ hw₀
    obtain ⟨-, hhit0, hs0eq⟩ := hev.self_of_nhds
    obtain ⟨hτ0, hpos0, hvel0⟩ := hhit0
    have hsne : hitSpeed F γ Tm e φ i j w₀ ≠ 0 := (hS1 i j w₀ hw₀).1
    have hw₀' := hw₀
    obtain ⟨hwU, -⟩ := hw₀'
    have hwU' := hwU
    obtain ⟨hwx, hw3, hw4⟩ := hwU'
    have hy0R : ‖hitBase (e i) w₀‖ < R := lt_of_lt_of_le hwx hrR
    have hy0ρ : ‖hitBase (e i) w₀‖ < ρ₀ := lt_trans hy0R hRρ
    have hk0K : ‖canonDir F (e i) w₀‖ < K := hdirK (e i) _ (w₀ 3, w₀ 4) hy0R hw3 hw4
    have hτ0T : ‖τ w₀‖ < T := lt_of_lt_of_le hτ0 hTm
    have hq0 : ((hitBase (e i) w₀, canonDir F (e i) w₀, τ w₀) : Point × Point × ℂ) ∈
        flowDom R K T := ⟨hy0R, hk0K, hτ0T⟩
    obtain ⟨Gm, hGm⟩ : ∃ Gm : Point × Point × ℂ → Point,
        Gm = fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2 := ⟨_, rfl⟩
    have hγa' : AnalyticOnNhd ℂ Gm (flowDom R K T) := by
      rw [hGm]
      exact hγa
    have hG : ∀ (x' k' : Point) (t' : ℂ), Gm (x', k', t') = γ x' k' t' := by
      intro x' k' t'
      rw [hGm]
    -- the chart is open
    have hUo : IsOpen (canonChart r (e i)) := by
      unfold canonChart
      exact (isOpen_lt (continuous_norm.comp
        (S_4_2_hilbert_transition_v1.hitBase_diff (e i)).continuous) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))
    -- the line through `w₀` in the direction `v`
    have hline : HasDerivAt (fun t : ℂ => w₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w₀
    have hl0 : w₀ = (fun t : ℂ => w₀ + t • v) 0 := by simp
    have hlt : Tendsto (fun t : ℂ => w₀ + t • v) (𝓝 0) (𝓝 w₀) := by
      have h := hline.continuousAt.tendsto
      have h0 : w₀ + (0 : ℂ) • v = w₀ := by simp
      rw [h0] at h
      exact h
    have hdφ : DifferentiableAt ℂ (φ i j) w₀ := (hφd w₀ hw₀).differentiableAt (hOo.mem_nhds hw₀)
    have h1 := hdφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hl0
    have h2 := S_4_2_hilbert_transition_v1.hitBase_line (e j) _ _ 0 h1
    have hyl := S_4_2_hilbert_transition_v1.hitBase_line (e i) _ _ 0 hline
    have hdK := S_4_2_hilbert_transition_v1.canonDir_diff g F R hF (e i) w₀ hy0R
    have hkl := hdK.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hl0
    have htl := hτ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hl0
    have hin := hyl.prodMk (hkl.prodMk htl)
    have hGd : DifferentiableAt ℂ Gm (hitBase (e i) w₀, canonDir F (e i) w₀, τ w₀) :=
      (hγa' _ hq0).differentiableAt
    have h3 := hGd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hin (by simp)
    have hu : fderiv ℂ Gm (hitBase (e i) w₀, canonDir F (e i) w₀, τ w₀)
        (hitBase (e i) v, fderiv ℂ (canonDir F (e i)) w₀ v, fderiv ℂ τ w₀ v) =
        hitBase (e j) (fderiv ℂ (φ i j) w₀ v) := by
      refine (h3.congr_of_eventuallyEq ?_).unique h2
      filter_upwards [hlt.eventually hev] with t ht
      obtain ⟨-, hh, -⟩ := ht
      simp only [Function.comp_apply, hG]
      exact hh.2.1.symm
    have hsplit : ((hitBase (e i) v, fderiv ℂ (canonDir F (e i)) w₀ v, fderiv ℂ τ w₀ v) :
        Point × Point × ℂ) = (hitBase (e i) v, fderiv ℂ (canonDir F (e i)) w₀ v, (0 : ℂ)) +
        fderiv ℂ τ w₀ v • ((0 : Point), (0 : Point), (1 : ℂ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul] at hu
    -- the velocity at the hit
    have hV : fderiv ℂ Gm (hitBase (e i) w₀, canonDir F (e i) w₀, τ w₀)
        ((0 : Point), (0 : Point), (1 : ℂ)) =
        deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) (τ w₀) := by
      have hl' : HasDerivAt (fun t : ℂ => ((hitBase (e i) w₀, canonDir F (e i) w₀, t) :
          Point × Point × ℂ)) ((0 : Point), (0 : Point), (1 : ℂ)) (τ w₀) :=
        (hasDerivAt_const (τ w₀) (hitBase (e i) w₀)).prodMk
          ((hasDerivAt_const (τ w₀) (canonDir F (e i) w₀)).prodMk (hasDerivAt_id (τ w₀)))
      have h := hGd.hasFDerivAt.comp_hasDerivAt (τ w₀) hl'
      have hfun : (Gm ∘ fun t : ℂ => ((hitBase (e i) w₀, canonDir F (e i) w₀, t) :
          Point × Point × ℂ)) = γ (hitBase (e i) w₀) (canonDir F (e i) w₀) := by
        funext t
        exact hG _ _ _
      rw [hfun] at h
      exact h.deriv.symm
    -- the chart direction at the hit is `c` times the velocity
    have hkj : canonDir F (e j) (φ i j w₀) = hitContactScale F γ Tm e φ i j w₀ •
        deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) (τ w₀) := by
      rw [hvel0, smul_smul, hs0eq]
      unfold hitContactScale
      rw [inv_mul_cancel₀ hsne, one_smul]
    -- nullness of the velocity
    have hFy := hF.2 _ (mem_ball_zero_iff.mpr hy0R)
    have hVV : metricPair (g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) (τ w₀)))
        (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) (τ w₀))
        (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) (τ w₀)) = 0 := by
      rw [(hvel _ _ _ hy0R hk0K hτ0T).2]
      show metricPair (g (hitBase (e i) w₀)) ((F (hitBase (e i) w₀)).mulVec
        (nullDir (e i) (w₀ 3, w₀ 4))) ((F (hitBase (e i) w₀)).mulVec
        (nullDir (e i) (w₀ 3, w₀ 4))) = 0
      rw [← S_4_2_hilbert_transition_v1.pair_frame, hFy.2.1]
      exact hnull (e i) (w₀ 3, w₀ 4)
    -- the first variation of `g(k, k)` in the direction of `v` vanishes
    have hpd := S_4_2_hilbert_transition_v1.pair_diff g (hitBase (e i) w₀) (canonDir F (e i) w₀)
      (hg _ hy0ρ).1
    have hcond : fderiv ℂ (fun p : Point × Point => metricPair (g p.1) p.2 p.2)
        (hitBase (e i) w₀, canonDir F (e i) w₀)
        (hitBase (e i) v, fderiv ℂ (canonDir F (e i)) w₀ v) = 0 := by
      have hP := hpd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hyl.prodMk hkl) (by simp)
      refine (((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_).unique hP).symm
      filter_upwards [hlt.eventually (hUo.mem_nhds hwU)] with t ht
      obtain ⟨htx, -, -⟩ := ht
      have htR : ‖hitBase (e i) (w₀ + t • v)‖ < R := lt_of_lt_of_le htx hrR
      have hFt := hF.2 _ (mem_ball_zero_iff.mpr htR)
      simp only [Function.comp_apply]
      show metricPair (g (hitBase (e i) (w₀ + t • v))) ((F (hitBase (e i) (w₀ + t • v))).mulVec
        (nullDir (e i) ((w₀ + t • v) 3, (w₀ + t • v) 4))) ((F (hitBase (e i) (w₀ + t • v))).mulVec
        (nullDir (e i) ((w₀ + t • v) 3, (w₀ + t • v) 4))) = 0
      rw [← S_4_2_hilbert_transition_v1.pair_frame, hFt.2.1]
      exact hnull (e i) _
    -- the conservation of the Hilbert form along the variation
    have hjac := hJ' g γ ρ₀ R K T hg hRρ hflow hγa hρ (fun x k t hx hk ht => (hvel x k t hx hk ht).2)
      (hitBase (e i) w₀) (canonDir F (e i) w₀) (hitBase (e i) v) (fderiv ℂ (canonDir F (e i)) w₀ v)
      hy0R hk0K hcond (τ w₀) hτ0T
    rw [← hGm] at hjac
    rw [heval, heval, ← hu, hV, ← hpos0, hkj, S_4_2_hilbert_transition_v1.lin2, hVV, hjac,
      mul_zero, add_zero]

end ProjectiveTwistorEinsteinGerms.Cards
