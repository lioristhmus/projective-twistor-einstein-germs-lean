module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_finite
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

private theorem to6_launchOnGraph_finite (to6_launchOnGraph_near : T_6_3_to6_launch_on_graph_near) {N : ℕ} {P : GenerationPresentation} {Λ : ℂ}
    {D : GenerationDomains} {L : FiniteSourceMetricLift}
    {A : FinitePhysicalRayFlow} {normalized : ℂ → RayTuple K5Chart}
    {Y : ℂ → StoredRayTuple ℂ}
    (hT : IsLaunchFiniteMetricTransport N P Λ D L A) (dom : HasCommonSkyBuffer D)
    (center0 : IsActualCentralStorage D (Y 0) (normalized 0))
    (geom0 : IsStoredRayGeometry D (Y 0) (normalized 0))
    (regularity : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D
      (fun _ => Y) s)
    (germ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsConjugateNormalizedOverlaps D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      CentralDirectionStorage (Y ε) ∧ CentralHitTimeStorage D (Y ε))
    (i : K5Chart)
    (atMark : ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1))
    {z₀ : P9Pt} (hz₀ : CompactModelSky z₀) :
    ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      v.2 = k5Jet1 (fun q' => Y v.1 (.graph i) (launchRayStart P (Y v.1) i v.2, q'))
        (launchRayAngle v.2) := by
  obtain ⟨hzc, hzM, hq₀, hz2, hz4⟩ := to6CompactSky_facts dom i hz₀
  have dom' := dom
  obtain ⟨hpt, -, -, hopen, -, hchartMoser, -, hballCore, _mg, -, hcp⟩ := dom'
  have hcoreParent : ∀ s x, x ∈ D.core s → x ∈ D.parent s := fun s _ hx => (hcp s).2.2.1 hx
  have hflow := hT.1
  obtain ⟨ε₁, hε₁⟩ := hflow.exists
  have hr : 0 < A.chartRadius := hε₁.1.1
  have hPhys : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (Λ' : ℂ) (g : MetricField)
      (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (A' : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R' K T Tm : ℝ),
      generationPhysicalRay P Λ L A ε = generationRayTupleWithFrame P Λ' g F γ A' A.chartRadius Tm ∧
      IsHitFlowData g F γ ρ₀ R' K T ∧ A.chartRadius ≤ R' ∧ 3 * A.chartRadius ≤ Tm ∧ Tm ≤ T ∧
      IsHitTransition F γ Tm A.chartRadius P.physicalChart
        (hitTransition F γ Tm A.chartRadius P.physicalChart) := by
    filter_upwards [hflow] with ε hε
    obtain ⟨hD, -, htr⟩ := hε
    exact ⟨ε * Λ, L.metric ε, A.frame ε, A.geodesic ε, A.parallelTractor ε, A.ambientRadius,
      A.chartRadius, A.velocityBound, A.timeRadius, A.timeRadius, rfl, hD, le_rfl, hD.2.1,
      le_rfl, htr⟩
  have hMos : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z ∈ D.chart i,
      storedMoser (Y ε) i true (storedMoser (Y ε) i false z) = z := by
    filter_upwards [germ] with ε hε z hz
    obtain ⟨flow, field, hm⟩ := hε.1
    exact (hm i z hz).2.2.1
  rcases hS0 : normalized 0 with ⟨U, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  rw [hS0] at center0 geom0
  obtain ⟨hE0, hEi0, -, hEid, -, hcentral, -⟩ := center0
  have hU : U = D.chart := geom0.1
  have hM0 : storedMoser (Y 0) i false z₀ = generationFlatToPhysical z₀ := by
    have hzU : z₀ ∈ U i := by
      rw [hU]
      exact hzc
    exact (hcentral i z₀ hzU hzM).1
  have h0ball : (0 : MPt) ∈ Metric.ball (0 : MPt) D.pointRadius := Metric.mem_ball_self hpt
  refine to6_launchOnGraph_near i hr (germ.mono fun _ h => h.2.1) hMos hPhys hpt hzc (hopen i)
    hz₀.1 hz2 hz4 hq₀ hM0 ?_ ?_ hE0 ?_ hEi0 hEid ?_ atMark
  · intro s
    exact (to6Regular_at (base := (Set.univ : Set (GenerationParam 0))) (Tc := 0)
      (E := P9Pt) (parent := D.parent (.moser i false s))
      (Z := fun _ ε => Y ε (.moser i false s)) (regularity (.moser i false s)) (Set.mem_univ 0) le_rfl
      (hcoreParent _ _ (hchartMoser i s hzc))).continuousAt
  · intro s
    exact (to6Regular_at (base := (Set.univ : Set (GenerationParam 0))) (Tc := 0)
      (E := MPt) (parent := D.parent (.evaluation false s))
      (Z := fun _ ε => Y ε (.evaluation false s)) (regularity (.evaluation false s)) (Set.mem_univ 0) le_rfl
      (hcoreParent _ _ ((hballCore 0 h0ball).1 false s))).continuousAt
  · intro s
    exact to6Regular_at (base := (Set.univ : Set (GenerationParam 0))) (Tc := 0)
      (E := MPt) (parent := D.parent (.evaluation true s))
      (Z := fun _ ε => Y ε (.evaluation true s)) (regularity (.evaluation true s)) (Set.mem_univ 0) le_rfl
      (hcoreParent _ _ ((hballCore 0 h0ball).1 true s))
  · intro s
    exact to6Regular_at (base := (Set.univ : Set (GenerationParam 0))) (Tc := 0)
      (E := (MPt × K5Dir)) (parent := D.parent (.graphDirectionInverse i s))
      (Z := fun _ ε => Y ε (.graphDirectionInverse i s)) (regularity (.graphDirectionInverse i s)) (Set.mem_univ 0) le_rfl
      (hcoreParent _ _ (((hballCore 0 h0ball).2.2 i _ hq₀).2.2 s))

/-- The card `T_6_3_to6_launch_on_graph_finite`. -/
theorem S_6_3_to6_launch_on_graph_finite_v1
    (h1 : T_6_3_to6_launch_on_graph_near) :
    T_6_3_to6_launch_on_graph_finite := by
  unfold T_6_3_to6_launch_on_graph_finite
  intro N P Λ D L A normalized Y hT dom center0 geom0 regularity germ i atMark z₀ hz₀
  exact @to6_launchOnGraph_finite h1 N P Λ D L A normalized Y hT dom center0 geom0 regularity germ i atMark z₀ hz₀

end ProjectiveTwistorEinsteinGerms.Cards
