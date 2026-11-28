module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_closed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

theorem S_4_2_hit_closed_v1.hitBase_diff (c : Bool × Bool) : Differentiable ℂ (hitBase c) := by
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

theorem S_4_2_hit_closed_v1.nullDir_diff (c : Bool × Bool) :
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

/-- The chart direction is holomorphic where the frame is. -/
theorem S_4_2_hit_closed_v1.canonDir_diff (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (R : ℝ) (hF : IsRadialFrameOn g R F) (c : Bool × Bool) (w : Fin 5 → ℂ)
    (hw : ‖hitBase c w‖ < R) : DifferentiableAt ℂ (canonDir F c) w := by
  have hfun : canonDir F c = fun w => (F (hitBase c w)).mulVec (nullDir c (w 3, w 4)) := rfl
  rw [hfun, differentiableAt_pi]
  intro m
  simp only [Matrix.mulVec, dotProduct]
  apply DifferentiableAt.fun_sum
  intro b _
  have h1 := ((hF.2 _ (mem_ball_zero_iff.mpr hw)).1 m b).differentiableAt.comp w
    (S_4_2_hit_closed_v1.hitBase_diff c w)
  have h2 := differentiableAt_pi.mp (S_4_2_hit_closed_v1.nullDir_diff c w) b
  exact h1.mul h2

theorem S_4_2_hit_closed_v1 (hE : T_4_2_hit_estimates) : T_4_2_hit_closed := by
  unfold T_4_2_hit_closed
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j x hx y hy hseq
  obtain ⟨s, hsO, hsx, hsy⟩ := hseq
  have hE' := hE
  unfold T_4_2_hit_estimates at hE'
  obtain ⟨hE1, -, hE3⟩ := hE' g F γ ρ₀ R K T hD
  obtain ⟨-, -, -, -, -, hF, -, -, -, hγa, -, -, -⟩ := hD
  -- the hits along the sequence
  have hch : ∀ m, ∃ v : ℂ × ℂ, canonHitAt F γ Tm (hitBase (e i) (s m))
      (canonDir F (e i) (s m)) (e j) (φ i j (s m)) v.1 v.2 := by
    intro m
    obtain ⟨-, σ, τ, h, -⟩ := hφ i j (s m) (hsO m)
    exact ⟨(σ, τ), h⟩
  choose v hv using hch
  have hbd : ∀ m, v m ∈ {q : ℂ × ℂ | 1 / 6 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 5 ∧ ‖q.2‖ ≤ 5 / 4 * r} := by
    intro m
    have hsm := hsO m
    obtain ⟨hU, -⟩ := hsm
    obtain ⟨hU', -⟩ := hφ i j (s m) (hsO m)
    obtain ⟨h1, h2, h3, -⟩ :=
      hE3 r Tm hrR hTm (e i) (e j) (s m) (φ i j (s m)) (v m).1 (v m).2 hU hU' (hv m)
    exact ⟨h2, h3, h1.le⟩
  have hSc : IsCompact {q : ℂ × ℂ | 1 / 6 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 5 ∧ ‖q.2‖ ≤ 5 / 4 * r} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
        ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
          (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 5 + 5 / 4 * r)).subset ?_
      intro q hq
      obtain ⟨-, h2, h3⟩ := hq
      rw [mem_closedBall, dist_zero_right]
      exact norm_prod_le_iff.mpr ⟨by linarith, by linarith [norm_nonneg q.1]⟩
  obtain ⟨a, ha, ψ, hψ, hlim⟩ := hSc.tendsto_subseq hbd
  obtain ⟨-, -, ha2⟩ := ha
  -- the limit point of the flow domain
  have hx' := hx
  obtain ⟨hxr, hx3, hx4⟩ := hx'
  have hy' := hy
  obtain ⟨hyr, -, -⟩ := hy'
  have hxR : ‖hitBase (e i) x‖ < R := lt_of_lt_of_le hxr hrR
  have hyR : ‖hitBase (e j) y‖ < R := lt_of_lt_of_le hyr hrR
  have hkK := (hE1 _ x hxR hx3 hx4).2.2
  have ha2T : ‖a.2‖ < Tm := by linarith
  have hmem : ((hitBase (e i) x, canonDir F (e i) x, a.2) : Point × Point × ℂ) ∈
      flowDom R K T := ⟨hxR, hkK, lt_of_lt_of_le ha2T hTm⟩
  have hmemm : ∀ m, ((hitBase (e i) (s (ψ m)), canonDir F (e i) (s (ψ m)), (v (ψ m)).2) :
      Point × Point × ℂ) ∈ flowDom R K T := by
    intro m
    have hsm := hsO (ψ m)
    obtain ⟨⟨h1, h3, h4⟩, -⟩ := hsm
    have h1R : ‖hitBase (e i) (s (ψ m))‖ < R := lt_of_lt_of_le h1 hrR
    exact ⟨h1R, (hE1 _ _ h1R h3 h4).2.2, lt_of_lt_of_le (hv (ψ m)).1 hTm⟩
  -- convergence of the flow arguments
  have hsψ : Tendsto (fun m => s (ψ m)) atTop (𝓝 x) := hsx.comp hψ.tendsto_atTop
  have hφψ : Tendsto (fun m => φ i j (s (ψ m))) atTop (𝓝 y) := hsy.comp hψ.tendsto_atTop
  have hq : Tendsto (fun m => ((hitBase (e i) (s (ψ m)), canonDir F (e i) (s (ψ m)),
      (v (ψ m)).2) : Point × Point × ℂ)) atTop
      (𝓝 (hitBase (e i) x, canonDir F (e i) x, a.2)) := by
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
    · exact ((S_4_2_hit_closed_v1.hitBase_diff (e i)).continuous.tendsto x).comp hsψ
    · exact ((S_4_2_hit_closed_v1.canonDir_diff g F R hF (e i) x hxR).continuousAt.tendsto).comp
        hsψ
    · exact (continuous_snd.tendsto a).comp hlim
  -- the hit point
  have hpos : γ (hitBase (e i) x) (canonDir F (e i) x) a.2 = hitBase (e j) y := by
    have h1 : Tendsto (fun m => γ (hitBase (e i) (s (ψ m))) (canonDir F (e i) (s (ψ m)))
        (v (ψ m)).2) atTop (𝓝 (γ (hitBase (e i) x) (canonDir F (e i) x) a.2)) :=
      ((hγa _ hmem).continuousAt.tendsto).comp hq
    have h2 : Tendsto (fun m => γ (hitBase (e i) (s (ψ m))) (canonDir F (e i) (s (ψ m)))
        (v (ψ m)).2) atTop (𝓝 (hitBase (e j) y)) := by
      have h3 := ((S_4_2_hit_closed_v1.hitBase_diff (e j)).continuous.tendsto y).comp hφψ
      refine h3.congr fun m => ?_
      exact ((hv (ψ m)).2.1).symm
    exact tendsto_nhds_unique h1 h2
  -- the velocity
  have hderiv : ∀ (x' k' : Point) (t' : ℂ), ((x', k', t') : Point × Point × ℂ) ∈ flowDom R K T →
      deriv (γ x' k') t' = fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (x', k', t')
        ((0 : Point), (0 : Point), (1 : ℂ)) := by
    intro x' k' t' hq
    exact ((hγa _ hq).differentiableAt.hasFDerivAt.comp_hasDerivAt t'
      ((hasDerivAt_const t' x').prodMk ((hasDerivAt_const t' k').prodMk (hasDerivAt_id t')))).deriv
  have hvel : deriv (γ (hitBase (e i) x) (canonDir F (e i) x)) a.2 =
      a.1 • canonDir F (e j) y := by
    have hcont : ContinuousAt (fun q : Point × Point × ℂ => fderiv ℂ
        (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) q ((0 : Point), (0 : Point), (1 : ℂ)))
        (hitBase (e i) x, canonDir F (e i) x, a.2) :=
      ((ContinuousLinearMap.apply ℂ Point ((0 : Point), (0 : Point), (1 : ℂ))).continuous.tendsto
        _).comp (hγa.fderiv _ hmem).continuousAt
    have h1 := hcont.tendsto.comp hq
    have h2 : Tendsto (fun m => (v (ψ m)).1 • canonDir F (e j) (φ i j (s (ψ m)))) atTop
        (𝓝 (a.1 • canonDir F (e j) y)) :=
      ((continuous_fst.tendsto a).comp hlim).smul
        (((S_4_2_hit_closed_v1.canonDir_diff g F R hF (e j) y hyR).continuousAt.tendsto).comp
          hφψ)
    have h3 : Tendsto (fun m => (v (ψ m)).1 • canonDir F (e j) (φ i j (s (ψ m)))) atTop
        (𝓝 (deriv (γ (hitBase (e i) x) (canonDir F (e i) x)) a.2)) := by
      rw [hderiv _ _ _ hmem]
      refine h1.congr fun m => ?_
      show fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
          (hitBase (e i) (s (ψ m)), canonDir F (e i) (s (ψ m)), (v (ψ m)).2)
          ((0 : Point), (0 : Point), (1 : ℂ)) = _
      rw [← hderiv _ _ _ (hmemm m)]
      exact (hv (ψ m)).2.2
    exact tendsto_nhds_unique h3 h2
  have hhit : canonHitAt F γ Tm (hitBase (e i) x) (canonDir F (e i) x) (e j) y a.1 a.2 :=
    ⟨ha2T, hpos, hvel⟩
  have hxO : x ∈ hitOverlap F γ Tm r (e i) (e j) := ⟨hx, y, hy, a.1, a.2, hhit⟩
  obtain ⟨-, _, _, -, huniq⟩ := hφ i j x hxO
  exact ⟨hxO, ((huniq y a.1 a.2 hy hhit).1).symm⟩

end ProjectiveTwistorEinsteinGerms.Cards
