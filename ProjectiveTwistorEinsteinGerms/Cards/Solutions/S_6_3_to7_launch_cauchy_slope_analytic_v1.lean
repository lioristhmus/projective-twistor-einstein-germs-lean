module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_cauchy_slope_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_launch_cauchy_slope_field
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_label_local_inverse_param
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem to7HitBase_continuous (c : Bool × Bool) : Continuous (hitBase c) := by
  refine continuous_pi fun p => ?_
  show Continuous fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then 0
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2
  exact continuous_if_const _ (fun _ => continuous_const) fun _ =>
    continuous_if_const _ (fun _ => continuous_apply 0) fun _ =>
      continuous_if_const _ (fun _ => continuous_apply 1) fun _ => continuous_apply 2

private theorem to7Regular_at {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {parent : Set E}
    {Z : GenerationParam k → ℂ → E → ℂ} (h : componentAnalyticOn base Tc parent Z)
    {p : GenerationParam k} (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun v : ℂ × E => Z p v.1 v.2) ((0 : ℂ), x) :=
  AnalyticAt.comp (g := fun w : GenerationParam k × ℂ × E => Z w.1 w.2.1 w.2.2)
    (f := fun v : ℂ × E => (p, v.1, v.2))
    (h (p, 0, x) ⟨hp, Metric.mem_closedBall_self hTc, hx⟩)
    (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd))

private theorem to7CompactSky_facts {D : GenerationDomains} (dom : HasCommonSkyBuffer D)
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

/-- The ray start tends to the mark at `(0, z₀)`, for `z₀` on the model sky. -/
private theorem to7_launchRayStart_tendsto {P : GenerationPresentation} {Y : ℂ → StoredRayTuple ℂ}
    (i : K5Chart) {z₀ : P9Pt} (hsky : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0)
    (hM0 : storedMoser (Y 0) i false z₀ = generationFlatToPhysical z₀)
    (hMc : ∀ s, ContinuousAt (fun v : ℂ × P9Pt => Y v.1 (.moser i false s) v.2) ((0 : ℂ), z₀))
    (hEc : ∀ s, ContinuousAt (fun v : ℂ × MPt => Y v.1 (.evaluation false s) v.2)
      ((0 : ℂ), (0 : MPt)))
    (hE0 : storedEval (Y 0) false 0 = 0) :
    Tendsto (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) (𝓝 ((0 : ℂ), z₀)) (𝓝 0) := by
  have hMcont : ContinuousAt (fun v : ℂ × P9Pt => storedMoser (Y v.1) i false v.2)
      ((0 : ℂ), z₀) := continuousAt_pi.2 hMc
  have hMt : Tendsto (fun v : ℂ × P9Pt => storedMoser (Y v.1) i false v.2) (𝓝 ((0 : ℂ), z₀))
      (𝓝 (generationFlatToPhysical z₀)) := by
    rw [← hM0]
    exact hMcont
  have hHB0 : hitBase (P.physicalChart i) (generationFlatToPhysical z₀) = 0 := by
    funext p
    simp [hitBase, generationFlatToPhysical, hsky.1, hsky.2.1, hsky.2.2]
  have hHBt : Tendsto (fun v : ℂ × P9Pt =>
      hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2)) (𝓝 ((0 : ℂ), z₀))
      (𝓝 0) := by
    rw [← hHB0]
    exact ((to7HitBase_continuous (P.physicalChart i)).tendsto _).comp hMt
  have hpair : Tendsto (fun v : ℂ × P9Pt =>
      (v.1, hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2))) (𝓝 ((0 : ℂ), z₀))
      (𝓝 ((0 : ℂ), (0 : MPt))) :=
    (continuous_fst.tendsto ((0 : ℂ), z₀)).prodMk_nhds hHBt
  have hxt : Tendsto (fun v : ℂ × P9Pt => storedEval (Y v.1) false
      (hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2))) (𝓝 ((0 : ℂ), z₀))
      (𝓝 0) := by
    rw [← hE0]
    exact tendsto_pi_nhds.2 fun s => (hEc s).tendsto.comp hpair
  exact hxt

/-- The slope of the stored Cauchy state, uniform in the amplitude (abstract form). -/
private theorem to7_launchCauchySlope_uniform (to5_launchCauchySlope_field : T_6_3_to5_launch_cauchy_slope_field) (to7_launchLabelLocalInverse_param : T_6_3_to7_launch_label_local_inverse_param) {P : GenerationPresentation} {D : GenerationDomains}
    {Y : ℂ → StoredRayTuple ℂ} {phys S : ℂ → RayTuple K5Chart} {g : ℂ → MetricField}
    (i : K5Chart)
    (hamp : ∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (phys ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε) ∧ IsLaunchFreshStoredOptics P D (Y ε) (S ε) (g ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (g ε))
    (hpt : 0 < D.pointRadius) {z₀ : P9Pt} (hz₀ : z₀ ∈ D.chart i)
    (hchart : IsOpen (D.chart i)) (hq₀ : ‖launchRayAngle z₀‖ < D.directionRadius)
    (hstart : Tendsto (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2)
      (𝓝 ((0 : ℂ), z₀)) (𝓝 0))
    (hσ : AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.density false) v.2) ((0 : ℂ), (0 : MPt)))
    (hf : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)))
    (hW : ∀ s : Fin 2, AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)))
    (atMark : ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1))
    (hOn : ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      v.2 = k5Jet1 (fun q' => Y v.1 (.graph i) (launchRayStart P (Y v.1) i v.2, q'))
        (launchRayAngle v.2))
    (hK1 : ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match S w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u') :
    ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      Y v.1 (.cauchy i 1) v.2 = fderiv ℂ (fun y : MPt => Y v.1 (.density false) y)
        (launchRayStart P (Y v.1) i v.2)
        (launchRayField (Y v.1) (g v.1) i (launchRayAngle v.2)
          (launchRayStart P (Y v.1) i v.2)) := by
  have hfst : Tendsto (fun v : ℂ × P9Pt => v.1) (𝓝 ((0 : ℂ), z₀)) (𝓝 (0 : ℂ)) :=
    continuous_fst.tendsto ((0 : ℂ), z₀)
  have hsnd : Tendsto (fun v : ℂ × P9Pt => v.2) (𝓝 ((0 : ℂ), z₀)) (𝓝 z₀) :=
    continuous_snd.tendsto ((0 : ℂ), z₀)
  have hAngC : Continuous launchRayAngle := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact continuous_apply 2
    · exact continuous_apply 4
  have hang : Tendsto (fun v : ℂ × P9Pt => launchRayAngle v.2) (𝓝 ((0 : ℂ), z₀))
      (𝓝 (launchRayAngle z₀)) := (hAngC.tendsto z₀).comp hsnd
  have hpx : Tendsto (fun v : ℂ × P9Pt => (v.1, launchRayStart P (Y v.1) i v.2))
      (𝓝 ((0 : ℂ), z₀)) (𝓝 ((0 : ℂ), (0 : MPt))) := hfst.prodMk_nhds hstart
  have hpxq : Tendsto (fun v : ℂ × P9Pt =>
      (v.1, (launchRayStart P (Y v.1) i v.2, launchRayAngle v.2)))
      (𝓝 ((0 : ℂ), z₀)) (𝓝 ((0 : ℂ), ((0 : MPt), launchRayAngle z₀))) :=
    hfst.prodMk_nhds (hstart.prodMk_nhds hang)
  have hpxq' : Tendsto (fun v : ℂ × P9Pt =>
      ((v.1, launchRayStart P (Y v.1) i v.2), launchRayAngle v.2))
      (𝓝 ((0 : ℂ), z₀)) (𝓝 (((0 : ℂ), (0 : MPt)), launchRayAngle z₀)) :=
    hpx.prodMk_nhds hang
  have hampv := hfst.eventually hamp
  have hzv : ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), v.2 ∈ D.chart i :=
    hsnd.eventually (hchart.mem_nhds hz₀)
  have hqv : ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayAngle v.2‖ < D.directionRadius :=
    hang.norm.eventually (eventually_lt_nhds hq₀)
  have hsmv : ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      ‖launchRayStart P (Y v.1) i v.2‖ < D.pointRadius / 2 :=
    hstart.norm.eventually (eventually_lt_nhds (by rw [norm_zero]; linarith))
  have hσv := hpx.eventually hσ.eventually_analyticAt
  have hfv := hpxq.eventually hf.eventually_analyticAt
  have hK2v := hpxq'.eventually (to7_launchLabelLocalInverse_param i hq₀ hW atMark)
  have hK1v := hpx.eventually hK1.eventually_nhds
  filter_upwards [hampv, hzv, hqv, hsmv, hσv, hfv, hK2v, hK1v, hOn]
    with v hA hz hq hsm hσa hfa hK2 hK1n hOnv
  obtain ⟨hN, hG, hFr, hAux⟩ := hA
  obtain ⟨ψ, hψ0, hψd, hinv⟩ := hK2
  have hσd : DifferentiableAt ℂ (fun y : MPt => Y v.1 (.density false) y)
      (launchRayStart P (Y v.1) i v.2) :=
    (AnalyticAt.comp (g := fun w : ℂ × MPt => Y w.1 (.density false) w.2)
      (f := fun y : MPt => (v.1, y)) hσa (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hfa' : AnalyticAt ℂ (fun y : MPt × K5Dir => Y v.1 (.graph i) y)
      (launchRayStart P (Y v.1) i v.2, launchRayAngle v.2) :=
    AnalyticAt.comp (g := fun w : ℂ × (MPt × K5Dir) => Y w.1 (.graph i) w.2)
      (f := fun y : MPt × K5Dir => (v.1, y)) hfa (analyticAt_const.prod analyticAt_id)
  have hslice : Tendsto (fun x : MPt => (v.1, x)) (𝓝 (launchRayStart P (Y v.1) i v.2))
      (𝓝 (v.1, launchRayStart P (Y v.1) i v.2)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have h1 := hslice.eventually hK1n
  have hK1x : ∀ᶠ x in 𝓝 (launchRayStart P (Y v.1) i v.2), match S v.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q x) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q x a b u) (Q x a' b' u') →
            P1P1Same a b u a' b' u' := h1
  have hK1s : match S v.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q (launchRayStart P (Y v.1) i v.2)) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q (launchRayStart P (Y v.1) i v.2) a b u)
            (Q (launchRayStart P (Y v.1) i v.2) a' b' u') → P1P1Same a b u a' b' u' :=
    hK1x.self_of_nhds
  rcases hS : S v.1 with ⟨U, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  rw [hS] at hN hG hFr hK1x hK1s
  exact to5_launchCauchySlope_field hN hG hFr hAux i v.2 hz hsm hσd hψd hψ0 hq hinv hfa' hOnv
    (hK1x.mono fun _ hx => hx.1) hK1s.2

/-- Analytic side: the slope of the stored Cauchy state, uniform in the amplitude. K1 in the
joint form is kept as the hypothesis `hK1`. -/
private theorem to7_launchCauchySlope_analytic (to5_launchCauchySlope_field : T_6_3_to5_launch_cauchy_slope_field) (to6_launchOnGraph_analytic : T_6_3_to6_launch_on_graph_analytic) (to7_launchLabelLocalInverse_param : T_6_3_to7_launch_label_local_inverse_param) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k}
    {B : AnalyticGenerationNormalization k}
    (hWit : IsCartanGenerationWitness P a W) (hB : IsLaunchAnalyticNormalization P a W B)
    {p : GenerationParam k} (hp : p ∈ B.nearby) (i : K5Chart)
    (atMark : ∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
      generationLaunchLabel (B.Y p 0) i 0 q = (q 0, q 1))
    {z₀ : P9Pt} (hz₀ : CompactModelSky z₀)
    (hK1 : ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match B.ray p w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u') :
    ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      B.Y p v.1 (.cauchy i 1) v.2 = fderiv ℂ (fun y : MPt => B.Y p v.1 (.density false) y)
        (launchRayStart P (B.Y p v.1) i v.2)
        (launchRayField (B.Y p v.1) (W.metric p v.1) i (launchRayAngle v.2)
          (launchRayStart P (B.Y p v.1) i v.2)) := by
  have hOn := to6_launchOnGraph_analytic hWit hB hp i atMark hz₀
  obtain ⟨-, dom, hTc, -, -, hreg, -, -, hampB⟩ := hB
  obtain ⟨hzc, hzM, hq₀, -, -⟩ := to7CompactSky_facts dom i hz₀
  have dom' := dom
  obtain ⟨hpt, -, -, hopen, -, hchartMoser, -, hballCore, _mg, -, hcp⟩ := dom'
  have hcoreParent : ∀ s x, x ∈ B.D.core s → x ∈ B.D.parent s :=
    fun s _ hx => (hcp s).2.2.1 hx
  have hTc0 : (0 : ℝ) ≤ B.Tc := by linarith
  have hball : Metric.closedBall (0 : ℂ) B.Tc ∈ 𝓝 (0 : ℂ) :=
    Metric.closedBall_mem_nhds 0 (by linarith)
  have h0ball : (0 : MPt) ∈ Metric.ball (0 : MPt) B.D.pointRadius := Metric.mem_ball_self hpt
  have hMc : ∀ s, ContinuousAt (fun v : ℂ × P9Pt => B.Y p v.1 (.moser i false s) v.2)
      ((0 : ℂ), z₀) := fun s =>
    (to7Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := P9Pt) (parent := B.D.parent (.moser i false s))
      (Z := fun p' ε => B.Y p' ε (.moser i false s)) (hreg (.moser i false s)) hp hTc0
      (hcoreParent _ _ (hchartMoser i s hzc))).continuousAt
  have hEc : ∀ s, ContinuousAt (fun v : ℂ × MPt => B.Y p v.1 (.evaluation false s) v.2)
      ((0 : ℂ), (0 : MPt)) := fun s =>
    (to7Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := MPt) (parent := B.D.parent (.evaluation false s))
      (Z := fun p' ε => B.Y p' ε (.evaluation false s)) (hreg (.evaluation false s)) hp hTc0
      (hcoreParent _ _ ((hballCore 0 h0ball).1 false s))).continuousAt
  have hσ : AnalyticAt ℂ (fun v : ℂ × MPt => B.Y p v.1 (.density false) v.2)
      ((0 : ℂ), (0 : MPt)) :=
    to7Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := MPt) (parent := B.D.parent (.density false))
      (Z := fun p' ε => B.Y p' ε (.density false)) (hreg (.density false)) hp hTc0
      (hcoreParent _ _ ((hballCore 0 h0ball).2.1 false))
  have hf : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => B.Y p v.1 (.graph i) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)) :=
    to7Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := (MPt × K5Dir)) (parent := B.D.parent (.graph i))
      (Z := fun p' ε => B.Y p' ε (.graph i)) (hreg (.graph i)) hp hTc0
      (hcoreParent _ _ (((hballCore 0 h0ball).2.2 i _ hq₀).1))
  have hW : ∀ s : Fin 2, AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => B.Y p v.1 (.graphDirectionInverse i s) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)) := fun s =>
    to7Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := (MPt × K5Dir)) (parent := B.D.parent (.graphDirectionInverse i s))
      (Z := fun p' ε => B.Y p' ε (.graphDirectionInverse i s))
      (hreg (.graphDirectionInverse i s)) hp hTc0
      (hcoreParent _ _ (((hballCore 0 h0ball).2.2 i _ hq₀).2.2 s))
  have hamp : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsLaunchChartNormalization P B.D (B.Y p ε) (W.ray p ε) (B.ray p ε) ∧
      IsStoredRayGeometry B.D (B.Y p ε) (B.ray p ε) ∧
      IsLaunchFreshStoredOptics P B.D (B.Y p ε) (B.ray p ε) (W.metric p ε) ∧
      IsPrescribedAuxiliaryMetric B.D (B.Y p ε) (W.metric p ε) := by
    filter_upwards [hball] with ε hε
    obtain ⟨-, -, hN, hAux, hG, -, -, hFr, -⟩ := hampB p hp ε hε
    exact ⟨hN, hG, hFr, hAux⟩
  obtain ⟨-, -, -, -, geom0, -, center0, -⟩ := hampB p hp 0 (Metric.mem_closedBall_self hTc0)
  rcases hS0 : B.ray p 0 with ⟨U, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  rw [hS0] at center0 geom0
  obtain ⟨hE0, -, -, -, -, hcentral, -⟩ := center0
  have hU : U = B.D.chart := geom0.1
  have hM0 : storedMoser (B.Y p 0) i false z₀ = generationFlatToPhysical z₀ := by
    have hzU : z₀ ∈ U i := by
      rw [hU]
      exact hzc
    exact (hcentral i z₀ hzU hzM).1
  have hstart := to7_launchRayStart_tendsto (P := P) i hz₀.1 hM0 hMc hEc hE0
  exact (to7_launchCauchySlope_uniform to5_launchCauchySlope_field to7_launchLabelLocalInverse_param) i hamp hpt hzc (hopen i) hq₀ hstart hσ hf hW atMark hOn
    hK1

/-- The card `T_6_3_to7_launch_cauchy_slope_analytic`. -/
theorem S_6_3_to7_launch_cauchy_slope_analytic_v1
    (h1 : T_6_3_to5_launch_cauchy_slope_field)
    (h2 : T_6_3_to6_launch_on_graph_analytic)
    (h3 : T_6_3_to7_launch_label_local_inverse_param) :
    T_6_3_to7_launch_cauchy_slope_analytic := by
  unfold T_6_3_to7_launch_cauchy_slope_analytic
  intro k P a W B hWit hB p hp i atMark z₀ hz₀ hK1
  exact @to7_launchCauchySlope_analytic h1 h2 h3 k P a W B hWit hB p hp i atMark z₀ hz₀ hK1

end ProjectiveTwistorEinsteinGerms.Cards
