module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_launch_ray_jet_agreement_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_finite
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_finite_sky_labels_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr2_launch_ray_inputs_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr2_launch_ray_jet_agreement_of_parts
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_optics_ray_eq_on_stored_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr_launch_stored_ray_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tr3Regular_at {k : ℕ} {base : Set (GenerationParam k)} {Tc : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {parent : Set E}
    {Z : GenerationParam k → ℂ → E → ℂ} (h : componentAnalyticOn base Tc parent Z)
    {p : GenerationParam k} (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun v : ℂ × E => Z p v.1 v.2) ((0 : ℂ), x) :=
  AnalyticAt.comp (g := fun w : GenerationParam k × ℂ × E => Z w.1 w.2.1 w.2.2)
    (f := fun v : ℂ × E => (p, v.1, v.2))
    (h (p, 0, x) ⟨hp, Metric.mem_closedBall_self hTc, hx⟩)
    (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd))

private theorem tr3CompactSky_facts {D : GenerationDomains} (dom : HasCommonSkyBuffer D)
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

private theorem tr3HitBase_continuous (c : Bool × Bool) : Continuous (hitBase c) := by
  refine continuous_pi fun p => ?_
  show Continuous fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then 0
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2
  exact continuous_if_const _ (fun _ => continuous_const) fun _ =>
    continuous_if_const _ (fun _ => continuous_apply 0) fun _ =>
      continuous_if_const _ (fun _ => continuous_apply 1) fun _ => continuous_apply 2

private theorem tr3LaunchRayStart_tendsto {P : GenerationPresentation}
    {Y : ℂ → StoredRayTuple ℂ} (i : K5Chart) {z₀ : P9Pt}
    (hsky : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0)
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
    exact ((tr3HitBase_continuous (P.physicalChart i)).tendsto _).comp hMt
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

/-- One side of the ray statement at a point of the compact model sky. -/
private theorem tr3_launchRaySide_of_core (tr2_launchRay_inputs_core : T_6_3_tr2_launch_ray_inputs_core) (tr3_opticsRay_eqOn_storedRay : T_6_3_tr3_optics_ray_eq_on_stored_ray) (tr_launchStoredRay_exists : T_6_3_tr_launch_stored_ray_exists) {P : GenerationPresentation} {D : GenerationDomains}
    {Y : ℂ → StoredRayTuple ℂ} {phys S : ℂ → RayTuple K5Chart} {g : ℂ → MetricField}
    (dom : HasCommonSkyBuffer D) (i : K5Chart) {z₀ : P9Pt} (hz₀ : CompactModelSky z₀)
    (hamp : ∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (phys ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε) ∧ IsPrescribedAuxiliaryMetric D (Y ε) (g ε))
    (center0 : IsActualCentralStorage D (Y 0) (S 0))
    (hMo : ∀ (s : Fin 5) (z : P9Pt), z ∈ D.parent (.moser i false s) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.moser i false s) v.2) ((0 : ℂ), z))
    (hEv : ∀ (inv : Bool) (s : Index) (x : MPt), x ∈ D.parent (.evaluation inv s) →
      AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation inv s) v.2) ((0 : ℂ), x))
    (hDe : ∀ x : MPt, x ∈ D.parent (.density false) →
      AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.density false) v.2) ((0 : ℂ), x))
    (hGr : ∀ y : MPt × K5Dir, y ∈ D.parent (.graph i) →
      AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2) ((0 : ℂ), y))
    (hGDI : ∀ (s : Fin 2) (y : MPt × K5Dir), y ∈ D.parent (.graphDirectionInverse i s) →
      AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
        ((0 : ℂ), y))
    (hg : ∀ a b, AnalyticAt ℂ (fun v : ℂ × Point => g v.1 v.2 a b) ((0 : ℂ), (0 : Point)))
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
    tr3RaySide P Y S g i z₀ := by
  obtain ⟨-, geom0, aux0⟩ := hamp.self_of_nhds
  obtain ⟨hV, hS⟩ := tr2_launchRay_inputs_core (P := P) dom center0 geom0 aux0 i hz₀ hMo hEv
    hDe hGr hg
  obtain ⟨hzc, hzM, hq₀, -, -⟩ := tr3CompactSky_facts dom i hz₀
  have dom' := dom
  obtain ⟨hpt, -, -, -, -, hchartMoser, -, hballCore, _mg, -, hcp⟩ := dom'
  have hcoreParent : ∀ s x, x ∈ D.core s → x ∈ D.parent s := fun s _ hx => (hcp s).2.2.1 hx
  have h0ball : (0 : MPt) ∈ Metric.ball (0 : MPt) D.pointRadius := Metric.mem_ball_self hpt
  rcases hS0 : S 0 with ⟨U, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  have center0' := center0
  have geom0' := geom0
  rw [hS0] at center0' geom0'
  obtain ⟨hE0, -, -, -, -, hcentral, -⟩ := center0'
  have hU : U = D.chart := geom0'.1
  have hzU : z₀ ∈ U i := by
    rw [hU]
    exact hzc
  have hM0 : storedMoser (Y 0) i false z₀ = generationFlatToPhysical z₀ :=
    (hcentral i z₀ hzU hzM).1
  have hsky : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0 := hz₀.1
  have hhb : hitBase (P.physicalChart i) (storedMoser (Y 0) i false z₀) = 0 := by
    rw [hM0]
    funext p
    simp [hitBase, generationFlatToPhysical, hsky.1, hsky.2.1, hsky.2.2]
  have hx0 : launchRayStart P (Y 0) i z₀ = 0 := by
    unfold launchRayStart
    rw [hhb]
    exact hE0
  have hMc : ∀ s, ContinuousAt (fun v : ℂ × P9Pt => Y v.1 (.moser i false s) v.2)
      ((0 : ℂ), z₀) := fun s => (hMo s z₀ (hcoreParent _ _ (hchartMoser i s hzc))).continuousAt
  have hEc : ∀ s, ContinuousAt (fun v : ℂ × MPt => Y v.1 (.evaluation false s) v.2)
      ((0 : ℂ), (0 : MPt)) := fun s =>
    (hEv false s 0 (hcoreParent _ _ ((hballCore 0 h0ball).1 false s))).continuousAt
  have hstart := tr3LaunchRayStart_tendsto (P := P) i hsky hM0 hMc hEc hE0
  have hf : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)) :=
    hGr _ (hcoreParent _ _ (((hballCore 0 h0ball).2.2 i _ hq₀).1))
  have hW : ∀ s : Fin 2, AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)) := fun s =>
    hGDI s _ (hcoreParent _ _ (((hballCore 0 h0ball).2.2 i _ hq₀).2.2 s))
  have hV0 : AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2)
      (((0 : ℂ), launchRayAngle z₀), (0 : MPt)) := by
    have hV' := hV
    rw [hx0] at hV'
    exact hV'
  refine ⟨tr_launchStoredRay_exists hV hS, hV, hS, hx0, fun ρ X hρ hX => ?_⟩
  exact tr3_opticsRay_eqOn_storedRay i hamp hpt hq₀ hstart hf hW atMark hOn hK1 hV0 hρ hX

/-- The finite side of the ray statement at a point of the compact model sky. -/
private theorem tr3_launchRaySide_finite (to6_launchOnGraph_finite : T_6_3_to6_launch_on_graph_finite) (to7_launchFiniteSkyLabels_uniform : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_6_3_to7_launch_finite_sky_labels_uniform) (tr2_launchRay_inputs_core : T_6_3_tr2_launch_ray_inputs_core) (tr3_opticsRay_eqOn_storedRay : T_6_3_tr3_optics_ray_eq_on_stored_ray) (tr_launchStoredRay_exists : T_6_3_tr_launch_stored_ray_exists) (basic : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core)
    {Nst : ℕ} {P : GenerationPresentation} {Λ : ℂ}
    {D : GenerationDomains} {L : FiniteSourceMetricLift}
    {A : FinitePhysicalRayFlow} {normalized : ℂ → RayTuple K5Chart}
    {Y : ℂ → StoredRayTuple ℂ}
    (present : IsGenerationPresentation P) (hmetric : LaunchJointFiniteMetricFromItsStorage)
    (hT : IsLaunchFiniteMetricTransport Nst P Λ D L A) (dom : HasCommonSkyBuffer D)
    (center0 : IsActualCentralStorage D (Y 0) (normalized 0))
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
    tr3RaySide P Y normalized L.metric i z₀ := by
  have hg := hmetric P present Y normalized dom hT center0 regularity
    (germ.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1⟩)
  have g0 := germ.self_of_nhds
  have hOn := to6_launchOnGraph_finite hT dom center0 g0.2.2.2.1 regularity germ i atMark hz₀
  have hEv : ∀ (inv : Bool) (s : Index) (x : MPt), x ∈ D.parent (.evaluation inv s) →
      AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation inv s) v.2) ((0 : ℂ), x) :=
    fun inv s x hx => tr3Regular_at (base := (Set.univ : Set (GenerationParam 0))) (Tc := 0)
      (E := MPt) (parent := D.parent (.evaluation inv s))
      (Z := fun _ ε => Y ε (.evaluation inv s)) (regularity (.evaluation inv s))
      (Set.mem_univ 0) le_rfl hx
  have dom' := dom
  obtain ⟨hpt, -, -, -, -, -, -, hballCore, _mg, -, hcp⟩ := dom'
  have h0ball : (0 : MPt) ∈ Metric.ball (0 : MPt) D.pointRadius := Metric.mem_ball_self hpt
  have hEa : AnalyticAt ℂ (fun v : ℂ × MPt => storedEval (Y v.1) true v.2)
      ((0 : ℂ), (0 : MPt)) :=
    AnalyticAt.pi fun s => hEv true s 0 ((hcp _).2.2.1 ((hballCore 0 h0ball).1 true s))
  have center0' := center0
  rcases hS0 : normalized 0 with ⟨U, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  rw [hS0] at center0'
  obtain ⟨-, hEi0, -⟩ := center0'
  have hK1 := to7_launchFiniteSkyLabels_uniform basic atlas dom hT germ hEa.continuousAt hEi0
  exact (tr3_launchRaySide_of_core tr2_launchRay_inputs_core tr3_opticsRay_eqOn_storedRay tr_launchStoredRay_exists) dom i hz₀ (germ.mono fun _ h => ⟨h.2.1, h.2.2.2.1, h.2.2.1⟩)
    center0
    (fun s z hz => tr3Regular_at (base := (Set.univ : Set (GenerationParam 0))) (Tc := 0)
      (E := P9Pt) (parent := D.parent (.moser i false s))
      (Z := fun _ ε => Y ε (.moser i false s)) (regularity (.moser i false s))
      (Set.mem_univ 0) le_rfl hz)
    hEv
    (fun x hx => tr3Regular_at (base := (Set.univ : Set (GenerationParam 0))) (Tc := 0)
      (E := MPt) (parent := D.parent (.density false))
      (Z := fun _ ε => Y ε (.density false)) (regularity (.density false))
      (Set.mem_univ 0) le_rfl hx)
    (fun y hy => tr3Regular_at (base := (Set.univ : Set (GenerationParam 0))) (Tc := 0)
      (E := MPt × K5Dir) (parent := D.parent (.graph i))
      (Z := fun _ ε => Y ε (.graph i)) (regularity (.graph i))
      (Set.mem_univ 0) le_rfl hy)
    (fun s y hy => tr3Regular_at (base := (Set.univ : Set (GenerationParam 0))) (Tc := 0)
      (E := MPt × K5Dir) (parent := D.parent (.graphDirectionInverse i s))
      (Z := fun _ ε => Y ε (.graphDirectionInverse i s)) (regularity (.graphDirectionInverse i s))
      (Set.mem_univ 0) le_rfl hy)
    hg atMark hOn hK1

/-- The analytic side of the ray statement at a point of the compact model sky. K1 in the joint
form is the hypothesis `hK1` (TO8's `to8_launchAnalyticSkyLabels_uniform`, ninth version). -/
private theorem tr3_launchRaySide_analytic (to6_launchOnGraph_analytic : T_6_3_to6_launch_on_graph_analytic) (tr2_launchRay_inputs_core : T_6_3_tr2_launch_ray_inputs_core) (tr3_opticsRay_eqOn_storedRay : T_6_3_tr3_optics_ray_eq_on_stored_ray) (tr_launchStoredRay_exists : T_6_3_tr_launch_stored_ray_exists) {k : ℕ} {P : GenerationPresentation}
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
    tr3RaySide P (B.Y p) (B.ray p) (W.metric p) i z₀ := by
  have hOn := to6_launchOnGraph_analytic hWit hB hp i atMark hz₀
  obtain ⟨⟨-, -, hnb⟩, dom, hTc, -, -, hreg, -, -, hampB⟩ := hB
  have hTc0 : (0 : ℝ) ≤ B.Tc := by linarith
  have hball : Metric.closedBall (0 : ℂ) B.Tc ∈ 𝓝 (0 : ℂ) :=
    Metric.closedBall_mem_nhds 0 (by linarith)
  have hamp : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsLaunchChartNormalization P B.D (B.Y p ε) (W.ray p ε) (B.ray p ε) ∧
      IsStoredRayGeometry B.D (B.Y p ε) (B.ray p ε) ∧
      IsPrescribedAuxiliaryMetric B.D (B.Y p ε) (W.metric p ε) := by
    filter_upwards [hball] with ε hε
    obtain ⟨-, -, hN, hAux, hG, -⟩ := hampB p hp ε hε
    exact ⟨hN, hG, hAux⟩
  obtain ⟨-, -, -, -, -, -, center0, -⟩ := hampB p hp 0 (Metric.mem_closedBall_self hTc0)
  obtain ⟨hTb1, hTbin, hrad, hmet, -, -⟩ := hWit
  have hpb : p ∈ a.base := hnb hp
  have hTin : (0 : ℝ) < W.Tin := by linarith
  have hg : ∀ a' b', AnalyticAt ℂ (fun v : ℂ × Point => W.metric p v.1 v.2 a' b')
      ((0 : ℂ), (0 : Point)) := fun a' b' =>
    AnalyticAt.comp
      (g := fun v : GenerationParam k × ℂ × Point => W.metric v.1 v.2.1 v.2.2 a' b')
      (f := fun v : ℂ × Point => (p, v.1, v.2))
      (hmet a' b' (p, 0, 0) ⟨hpb, Metric.mem_ball_self hTin, Metric.mem_ball_self hrad⟩)
      (analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd))
  exact (tr3_launchRaySide_of_core tr2_launchRay_inputs_core tr3_opticsRay_eqOn_storedRay tr_launchStoredRay_exists) dom i hz₀ hamp center0
    (fun s z hz => tr3Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := P9Pt) (parent := B.D.parent (.moser i false s))
      (Z := fun p' ε => B.Y p' ε (.moser i false s)) (hreg (.moser i false s)) hp hTc0 hz)
    (fun inv s x hx => tr3Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := MPt) (parent := B.D.parent (.evaluation inv s))
      (Z := fun p' ε => B.Y p' ε (.evaluation inv s)) (hreg (.evaluation inv s)) hp hTc0 hx)
    (fun x hx => tr3Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := MPt) (parent := B.D.parent (.density false))
      (Z := fun p' ε => B.Y p' ε (.density false)) (hreg (.density false)) hp hTc0 hx)
    (fun y hy => tr3Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := MPt × K5Dir) (parent := B.D.parent (.graph i))
      (Z := fun p' ε => B.Y p' ε (.graph i)) (hreg (.graph i)) hp hTc0 hy)
    (fun s y hy => tr3Regular_at (base := B.nearby) (Tc := B.Tc)
      (E := MPt × K5Dir) (parent := B.D.parent (.graphDirectionInverse i s))
      (Z := fun p' ε => B.Y p' ε (.graphDirectionInverse i s))
      (hreg (.graphDirectionInverse i s)) hp hTc0 hy)
    hg atMark hOn hK1

/-- `LaunchRayJetAgreement` from the two sides, the field jets (`fieldJet`, read at the mark) and
the start jets (`startJet`). -/
private theorem tr3_launchRayJetAgreement_of_sides (tr2_launchRayJetAgreement_of_parts : T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_jet_coeff_clm_comp → T_6_3_tr2_launch_ray_jet_agreement_of_parts)
    (ode : T_6_jet_ode_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail) (clm : T_6_jet_coeff_clm_comp)
    {P : GenerationPresentation} {N : ℕ} {YF YB : ℂ → StoredRayTuple ℂ}
    {SF SB : ℂ → RayTuple K5Chart} {gF gB : ℂ → MetricField} {i : K5Chart} {z : P9Pt}
    (sideF : tr3RaySide P YF SF gF i z) (sideB : tr3RaySide P YB SB gB i z)
    (fieldJet : ∀ᶠ w : K5Dir × MPt in 𝓝 (launchRayAngle z, (0 : MPt)),
      ∀ k ≤ N, ampTaylorCoeff (fun ε => launchRayField (YF ε) (gF ε) i w.1 w.2 -
        launchRayField (YB ε) (gB ε) i w.1 w.2) k = 0)
    (startJet : ∀ᶠ z' in 𝓝 z, ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      launchRayStart P (YF ε) i z' - launchRayStart P (YB ε) i z') k = 0) :
    LaunchRayJetAgreement P N YF YB SF SB gF gB i z := by
  obtain ⟨⟨ρF, XF, hρF, rayF, anF⟩, hVF, hSF, h0F, idF⟩ := sideF
  obtain ⟨⟨ρB, XB, hρB, rayB, anB⟩, hVB, hSB, h0B, idB⟩ := sideB
  have fj : ∀ᶠ w : K5Dir × MPt in 𝓝 (launchRayAngle z, launchRayStart P (YF 0) i z),
      ∀ k ≤ N, ampTaylorCoeff (fun ε => launchRayField (YF ε) (gF ε) i w.1 w.2 -
        launchRayField (YB ε) (gB ε) i w.1 w.2) k = 0 := by
    rw [h0F]
    exact fieldJet
  exact tr2_launchRayJetAgreement_of_parts ode coeff series tail clm hρF hρB rayF rayB anF anB
    hVF hVB hSF hSB (h0B.trans h0F.symm) idF idB fj startJet

/-- `LaunchRayJetAgreement` at a point of the compact model sky, finite side against analytic
side. Remaining hypotheses: `fieldJet`, `startJet`, the metric interface, `atMark` (both sides),
K1 in the joint form on the analytic side. -/
private theorem tr3_launchRayJetAgreement_core (to6_launchOnGraph_analytic : T_6_3_to6_launch_on_graph_analytic) (to6_launchOnGraph_finite : T_6_3_to6_launch_on_graph_finite) (to7_launchFiniteSkyLabels_uniform : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_6_3_to7_launch_finite_sky_labels_uniform) (tr2_launchRay_inputs_core : T_6_3_tr2_launch_ray_inputs_core) (tr2_launchRayJetAgreement_of_parts : T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_jet_coeff_clm_comp → T_6_3_tr2_launch_ray_jet_agreement_of_parts) (tr3_opticsRay_eqOn_storedRay : T_6_3_tr3_optics_ray_eq_on_stored_ray) (tr_launchStoredRay_exists : T_6_3_tr_launch_stored_ray_exists)
    (ode : T_6_jet_ode_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail) (clm : T_6_jet_coeff_clm_comp)
    (basic : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core)
    {N Nst : ℕ} {P : GenerationPresentation} {Λ : ℂ}
    {D : GenerationDomains} {L : FiniteSourceMetricLift}
    {A : FinitePhysicalRayFlow} {normalized : ℂ → RayTuple K5Chart}
    {Y : ℂ → StoredRayTuple ℂ}
    (present : IsGenerationPresentation P) (hmetric : LaunchJointFiniteMetricFromItsStorage)
    (hT : IsLaunchFiniteMetricTransport Nst P Λ D L A) (dom : HasCommonSkyBuffer D)
    (center0 : IsActualCentralStorage D (Y 0) (normalized 0))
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
    {k : ℕ} {a : GenerationInput k} {W : CartanGenerationWitness k}
    {B : AnalyticGenerationNormalization k}
    (hWit : IsCartanGenerationWitness P a W) (hB : IsLaunchAnalyticNormalization P a W B)
    {p : GenerationParam k} (hp : p ∈ B.nearby) (i : K5Chart)
    (atMarkF : ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1))
    (atMarkB : ∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
      generationLaunchLabel (B.Y p 0) i 0 q = (q 0, q 1))
    {z₀ : P9Pt} (hz₀ : CompactModelSky z₀)
    (hK1B : ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match B.ray p w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u')
    (fieldJet : ∀ᶠ w : K5Dir × MPt in 𝓝 (launchRayAngle z₀, (0 : MPt)),
      ∀ k ≤ N, ampTaylorCoeff (fun ε => launchRayField (Y ε) (L.metric ε) i w.1 w.2 -
        launchRayField (B.Y p ε) (W.metric p ε) i w.1 w.2) k = 0)
    (startJet : ∀ᶠ z' in 𝓝 z₀, ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      launchRayStart P (Y ε) i z' - launchRayStart P (B.Y p ε) i z') k = 0) :
    LaunchRayJetAgreement P N Y (B.Y p) normalized (B.ray p) L.metric (W.metric p) i z₀ :=
  (tr3_launchRayJetAgreement_of_sides tr2_launchRayJetAgreement_of_parts) ode coeff series tail clm
    ((tr3_launchRaySide_finite to6_launchOnGraph_finite to7_launchFiniteSkyLabels_uniform tr2_launchRay_inputs_core tr3_opticsRay_eqOn_storedRay tr_launchStoredRay_exists) basic atlas present hmetric hT dom center0 regularity germ i atMarkF
      hz₀)
    ((tr3_launchRaySide_analytic to6_launchOnGraph_analytic tr2_launchRay_inputs_core tr3_opticsRay_eqOn_storedRay tr_launchStoredRay_exists) hWit hB hp i atMarkB hz₀ hK1B) fieldJet startJet

/-- The card `T_6_3_tr3_launch_ray_jet_agreement_core`. -/
theorem S_6_3_tr3_launch_ray_jet_agreement_core_v1
    (h1 : T_6_3_to6_launch_on_graph_analytic)
    (h2 : T_6_3_to6_launch_on_graph_finite)
    (h3 : T_6_3_to7_launch_finite_sky_labels_uniform)
    (h4 : T_6_3_tr2_launch_ray_inputs_core)
    (h5 : T_6_3_tr2_launch_ray_jet_agreement_of_parts)
    (h6 : T_6_3_tr3_optics_ray_eq_on_stored_ray)
    (h7 : T_6_3_tr_launch_stored_ray_exists)
    (h8 : T_6_jet_ode_congruent)
    (h9 : T_6_3_taylor_coeff_bound)
    (h10 : T_6_3_taylor_hasSum)
    (h11 : T_6_3_geometric_tail)
    (h12 : T_6_jet_coeff_clm_comp)
    (h13 : T_4_2_sky_basic)
    (h14 : T_4_2_hit_atlas_core)
    (h15 : T_6_3_launch_joint_finite_metric_from_storage) :
    T_6_3_tr3_launch_ray_jet_agreement_core := by
  unfold T_6_3_tr3_launch_ray_jet_agreement_core
  intro N Nst P Λ D L A normalized Y present hT dom center0 regularity germ k a W B hWit hB p hp i atMarkF atMarkB z₀ hz₀ hK1B fieldJet startJet
  exact @tr3_launchRayJetAgreement_core h1 h2 (fun _ _ => h3) h4 (fun _ _ _ _ _ => h5) h6 h7 h8 h9 h10 h11 h12 h13 h14 N Nst P Λ D L A normalized Y present h15 hT dom center0 regularity germ k a W B hWit hB p hp i atMarkF atMarkB z₀ hz₀ hK1B fieldJet startJet

end ProjectiveTwistorEinsteinGerms.Cards
