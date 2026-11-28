module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_near
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem to6Regular_at {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {parent : Set E}
    {Z : GenerationParam k → ℂ → E → ℂ} (h : componentAnalyticOn base Tc parent Z)
    {p : GenerationParam k} (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun v : ℂ × E => Z p v.1 v.2) ((0 : ℂ), x) :=
  AnalyticAt.comp (g := fun w : GenerationParam k × ℂ × E => Z w.1 w.2.1 w.2.2)
    (f := fun v : ℂ × E => (p, v.1, v.2))
    (h (p, 0, x) ⟨hp, Metric.mem_closedBall_self hTc, hx⟩)
    (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd))

private theorem to6CompactSky_facts {D : GenerationDomains} (dom : HasCommonSkyBuffer D)
    (i : K5Chart) {z₀ : P9Pt} (hz₀ : CompactModelSky z₀) :
    z₀ ∈ D.chart i ∧ ModelSkyIn D z₀ ∧ ‖launchRayAngle z₀‖ < D.directionRadius ∧
      ‖z₀ 2‖ < 5 / 4 ∧ ‖z₀ 4‖ < 5 / 4 := by
  obtain ⟨-, hR, -, -, ⟨δ, hδ, htube⟩, -⟩ := dom
  obtain ⟨⟨h0, h1, h3⟩, h2, h4⟩ := hz₀
  have hmem : z₀ ∈ k5Tube δ D.directionRadius := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, norm_zero]
      exact hδ
    · rw [h1, norm_zero]
      exact hδ
    · rw [h3, norm_zero]
      exact hδ
    · linarith
    · linarith
  refine ⟨htube i hmem, ⟨⟨h0, h1, h3⟩, by linarith, by linarith⟩, ?_, by linarith, by linarith⟩
  refine (pi_norm_lt_iff (by linarith)).2 fun k => ?_
  fin_cases k
  · show ‖z₀ 2‖ < D.directionRadius
    linarith
  · show ‖z₀ 4‖ < D.directionRadius
    linarith

private theorem to6_launchOnGraph_analytic (to6_launchOnGraph_near : T_6_3_to6_launch_on_graph_near) {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hW : IsCartanGenerationWitness P a W) (hB : IsLaunchAnalyticNormalization P a W B)
    {p : GenerationParam k} (hp : p ∈ B.nearby) (i : K5Chart)
    (atMark : ∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
      generationLaunchLabel (B.Y p 0) i 0 q = (q 0, q 1))
    {z₀ : P9Pt} (hz₀ : CompactModelSky z₀) :
    ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      v.2 = k5Jet1 (fun q' => B.Y p v.1 (.graph i) (launchRayStart P (B.Y p v.1) i v.2, q'))
        (launchRayAngle v.2) := by
  obtain ⟨⟨-, -, hnb⟩, dom, hTc, hTcb, -, hreg, -, -, hamp⟩ := hB
  obtain ⟨hzc, hzM, hq₀, hz2, hz4⟩ := to6CompactSky_facts dom i hz₀
  have dom' := dom
  obtain ⟨hpt, -, -, hopen, -, hchartMoser, -, hballCore, _mg, -, hcp⟩ := dom'
  have hcoreParent : ∀ s x, x ∈ B.D.core s → x ∈ B.D.parent s :=
    fun s _ hx => (hcp s).2.2.1 hx
  obtain ⟨-, -, -, -, -, hWp⟩ := hW
  have hpb : p ∈ a.base := hnb hp
  have hTc0 : (0 : ℝ) ≤ B.Tc := by linarith
  have hball : Metric.closedBall (0 : ℂ) B.Tc ∈ 𝓝 (0 : ℂ) :=
    Metric.closedBall_mem_nhds 0 (by linarith)
  have hsub : ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ε ∈ Metric.closedBall (0 : ℂ) W.Tb := by
    intro ε hε
    rw [Metric.mem_closedBall] at hε ⊢
    linarith
  obtain ⟨-, -, -, hflow0, -⟩ := hWp p hpb 0 (hsub 0 (Metric.mem_closedBall_self hTc0))
  have hr : 0 < W.chartRadius := hflow0.1
  have hPhys : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (Λ' : ℂ) (g : MetricField)
      (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (A' : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R' K T Tm : ℝ),
      W.ray p ε = generationRayTupleWithFrame P Λ' g F γ A' W.chartRadius Tm ∧
      IsHitFlowData g F γ ρ₀ R' K T ∧ W.chartRadius ≤ R' ∧ 3 * W.chartRadius ≤ Tm ∧ Tm ≤ T ∧
      IsHitTransition F γ Tm W.chartRadius P.physicalChart
        (hitTransition F γ Tm W.chartRadius P.physicalChart) := by
    filter_upwards [hball] with ε hε
    obtain ⟨-, -, -, hD, -, htr, hray, -⟩ := hWp p hpb ε (hsub ε hε)
    exact ⟨ε * a.label p, W.metric p ε, W.frame p ε, W.geodesic p ε, W.parallelTractor p ε,
      W.radius, W.chartRadius, W.velocityBound, W.timeRadius, W.timeRadius, hray, hD, le_rfl,
      hD.2.1, le_rfl, htr⟩
  have hN : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsLaunchChartNormalization P B.D (B.Y p ε) (W.ray p ε) (B.ray p ε) := by
    filter_upwards [hball] with ε hε
    exact (hamp p hp ε hε).2.2.1
  have hMos : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z ∈ B.D.chart i,
      storedMoser (B.Y p ε) i true (storedMoser (B.Y p ε) i false z) = z := by
    filter_upwards [hball] with ε hε z hz
    obtain ⟨flow, field, hm⟩ := (hamp p hp ε hε).2.1
    exact (hm i z hz).2.2.1
  obtain ⟨-, -, -, -, geom0, -, center0, -⟩ := hamp p hp 0 (Metric.mem_closedBall_self hTc0)
  rcases hS0 : B.ray p 0 with ⟨U, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  rw [hS0] at center0 geom0
  obtain ⟨hE0, hEi0, -, hEid, -, hcentral, -⟩ := center0
  have hU : U = B.D.chart := geom0.1
  have hM0 : storedMoser (B.Y p 0) i false z₀ = generationFlatToPhysical z₀ := by
    have hzU : z₀ ∈ U i := by
      rw [hU]
      exact hzc
    exact (hcentral i z₀ hzU hzM).1
  have h0ball : (0 : MPt) ∈ Metric.ball (0 : MPt) B.D.pointRadius := Metric.mem_ball_self hpt
  refine to6_launchOnGraph_near i hr hN hMos hPhys hpt hzc (hopen i)
    hz₀.1 hz2 hz4 hq₀ hM0 ?_ ?_ hE0 ?_ hEi0 hEid ?_ atMark
  · intro s
    exact (to6Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := P9Pt) (parent := B.D.parent (.moser i false s))
      (Z := fun p' ε => B.Y p' ε (.moser i false s)) (hreg (.moser i false s)) hp hTc0
      (hcoreParent _ _ (hchartMoser i s hzc))).continuousAt
  · intro s
    exact (to6Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := MPt) (parent := B.D.parent (.evaluation false s))
      (Z := fun p' ε => B.Y p' ε (.evaluation false s)) (hreg (.evaluation false s)) hp hTc0
      (hcoreParent _ _ ((hballCore 0 h0ball).1 false s))).continuousAt
  · intro s
    exact to6Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := MPt) (parent := B.D.parent (.evaluation true s))
      (Z := fun p' ε => B.Y p' ε (.evaluation true s)) (hreg (.evaluation true s)) hp hTc0
      (hcoreParent _ _ ((hballCore 0 h0ball).1 true s))
  · intro s
    exact to6Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := (MPt × K5Dir)) (parent := B.D.parent (.graphDirectionInverse i s))
      (Z := fun p' ε => B.Y p' ε (.graphDirectionInverse i s)) (hreg (.graphDirectionInverse i s)) hp hTc0
      (hcoreParent _ _ (((hballCore 0 h0ball).2.2 i _ hq₀).2.2 s))

/-- The card `T_6_3_to6_launch_on_graph_analytic`. -/
theorem S_6_3_to6_launch_on_graph_analytic_v1
    (h1 : T_6_3_to6_launch_on_graph_near) :
    T_6_3_to6_launch_on_graph_analytic := by
  unfold T_6_3_to6_launch_on_graph_analytic
  intro k P a W B hW hB p hp i atMark z₀ hz₀
  exact @to6_launchOnGraph_analytic h1 k P a W B hW hB p hp i atMark z₀ hz₀

end ProjectiveTwistorEinsteinGerms.Cards
