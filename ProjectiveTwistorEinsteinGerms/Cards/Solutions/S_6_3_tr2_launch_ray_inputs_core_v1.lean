module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr2_launch_ray_inputs_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr_analytic_at_partial_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr_launch_ray_field_analytic_at
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tr2CompactSky_facts {D : GenerationDomains} (dom : HasCommonSkyBuffer D)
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

private theorem tr2_hitBase_analyticAt (c : Bool × Bool) (w : P9Pt) : AnalyticAt ℂ (hitBase c) w := by
  refine AnalyticAt.pi (f := fun p (y : P9Pt) => hitBase c y p) fun p => ?_
  by_cases h0 : p = (p1Hat c.1, p1Hat c.2)
  · simpa only [hitBase, ite_eq_left h0] using
      (analyticAt_const (v := (0 : ℂ)) : AnalyticAt ℂ (fun _ : P9Pt => (0 : ℂ)) w)
  by_cases h1 : p = (p1Other c.1, p1Hat c.2)
  · simp only [hitBase, ite_eq_right h0, ite_eq_left h1]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt w
  by_cases h2 : p = (p1Hat c.1, p1Other c.2)
  · simp only [hitBase, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticAt w
  · simp only [hitBase, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt w

private theorem tr2_launchRayStart_analyticAt {P : GenerationPresentation} {Y : ℂ → StoredRayTuple ℂ}
    {i : K5Chart} {z : P9Pt}
    (hM : ∀ s, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.moser i false s) v.2) ((0 : ℂ), z))
    (hE : ∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation false s) v.2)
      ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (Y 0) i false z))) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) ((0 : ℂ), z) := by
  have hm : AnalyticAt ℂ (fun v : ℂ × P9Pt => storedMoser (Y v.1) i false v.2) ((0 : ℂ), z) :=
    AnalyticAt.pi hM
  have hh : AnalyticAt ℂ
      (fun v : ℂ × P9Pt => hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2))
      ((0 : ℂ), z) :=
    AnalyticAt.comp (g := hitBase (P.physicalChart i))
      (f := fun v : ℂ × P9Pt => storedMoser (Y v.1) i false v.2)
      (tr2_hitBase_analyticAt _ _) hm
  have hpair : AnalyticAt ℂ (fun v : ℂ × P9Pt =>
      (v.1, hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2))) ((0 : ℂ), z) :=
    analyticAt_fst.prod hh
  show AnalyticAt ℂ (fun v : ℂ × P9Pt => fun s =>
    Y v.1 (.evaluation false s) (hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2)))
    ((0 : ℂ), z)
  exact AnalyticAt.pi fun s =>
    AnalyticAt.comp (g := fun w : ℂ × MPt => Y w.1 (.evaluation false s) w.2)
      (f := fun v : ℂ × P9Pt =>
        (v.1, hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2))) (hE s) hpair

private theorem tr2_jacobian_family_analyticAt (tr_analyticAt_partial_fderiv : T_6_3_tr_analytic_at_partial_fderiv) {χ : ℂ → MPt → MPt} {v₀ : ℂ × MPt}
    (hχ : ∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => χ v.1 v.2 s) v₀) (a b : Index) :
    AnalyticAt ℂ (fun v : ℂ × MPt => ActualNonlinearMetricPullback.jacobian (χ v.1) v.2 a b)
      v₀ := by
  have hF : AnalyticAt ℂ (fun v : ℂ × MPt => χ v.1 v.2) v₀ := AnalyticAt.pi hχ
  have heq : (fun y : ℂ × MPt => fderiv ℂ (fun x => χ y.1 x a) y.2 (Pi.single b 1)) =ᶠ[𝓝 v₀]
      fun v : ℂ × MPt => ActualNonlinearMetricPullback.jacobian (χ v.1) v.2 a b := by
    filter_upwards [hF.eventually_analyticAt] with v hv
    have hloc : AnalyticAt ℂ (χ v.1) v.2 :=
      AnalyticAt.comp (g := fun w : ℂ × MPt => χ w.1 w.2) (f := fun y : MPt => (v.1, y)) hv
        (analyticAt_const.prod analyticAt_id)
    have hc0 := (hasFDerivAt_apply a (χ v.1 v.2)).comp v.2 hloc.differentiableAt.hasFDerivAt
    have hc : HasFDerivAt (fun y => χ v.1 y a)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).comp
          (fderiv ℂ (χ v.1) v.2)) v.2 := hc0
    rw [ActualNonlinearMetricPullback.jacobian_apply, hc.fderiv]
    rfl
  exact (tr_analyticAt_partial_fderiv (f := fun v : ℂ × MPt => χ v.1 v.2 a) (hχ a)
    (Pi.single b 1)).congr heq

private theorem tr2_generationAuxMetric_analyticAt (tr_analyticAt_partial_fderiv : T_6_3_tr_analytic_at_partial_fderiv) {Y : ℂ → StoredRayTuple ℂ} {g : ℂ → MetricField}
    {x₀ : MPt}
    (hσ : AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.density false) v.2) ((0 : ℂ), x₀))
    (hE : ∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation true s) v.2) ((0 : ℂ), x₀))
    (hg : ∀ a b, AnalyticAt ℂ (fun v : ℂ × Point => g v.1 v.2 a b)
      ((0 : ℂ), storedEval (Y 0) true x₀))
    (a b : Index) :
    AnalyticAt ℂ (fun v : ℂ × MPt => generationAuxMetric (Y v.1) (g v.1) v.2 a b)
      ((0 : ℂ), x₀) := by
  have hχ : AnalyticAt ℂ (fun v : ℂ × MPt => storedEval (Y v.1) true v.2) ((0 : ℂ), x₀) :=
    AnalyticAt.pi hE
  have hJ : ∀ c d, AnalyticAt ℂ (fun v : ℂ × MPt =>
      ActualNonlinearMetricPullback.jacobian (storedEval (Y v.1) true) v.2 c d) ((0 : ℂ), x₀) :=
    tr2_jacobian_family_analyticAt tr_analyticAt_partial_fderiv (χ := fun ε => storedEval (Y ε) true) hE
  have hG : ∀ c d, AnalyticAt ℂ (fun v : ℂ × MPt => g v.1 (storedEval (Y v.1) true v.2) c d)
      ((0 : ℂ), x₀) := fun c d =>
    AnalyticAt.comp (g := fun w : ℂ × Point => g w.1 w.2 c d)
      (f := fun v : ℂ × MPt => (v.1, storedEval (Y v.1) true v.2)) (hg c d)
      (analyticAt_fst.prod hχ)
  change AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.density false) v.2 ^ 2 *
    ∑ d : Index, (∑ c : Index,
      ActualNonlinearMetricPullback.jacobian (storedEval (Y v.1) true) v.2 c a *
        g v.1 (storedEval (Y v.1) true v.2) c d) *
      ActualNonlinearMetricPullback.jacobian (storedEval (Y v.1) true) v.2 d b) ((0 : ℂ), x₀)
  exact (hσ.fun_pow 2).fun_mul (Finset.analyticAt_fun_sum _ fun d _ =>
    (Finset.analyticAt_fun_sum _ fun c _ => (hJ c a).fun_mul (hG c d)).fun_mul (hJ d b))

private theorem tr2_launchRayField_analyticAt_of_components (tr_analyticAt_partial_fderiv : T_6_3_tr_analytic_at_partial_fderiv) (tr_launchRayField_analyticAt : T_6_3_tr_launch_ray_field_analytic_at) {Y : ℂ → StoredRayTuple ℂ}
    {g : ℂ → MetricField} {i : K5Chart} {q : K5Dir} {x₀ : MPt}
    (hσ : AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.density false) v.2) ((0 : ℂ), x₀))
    (hE : ∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation true s) v.2) ((0 : ℂ), x₀))
    (hg : ∀ a b, AnalyticAt ℂ (fun v : ℂ × Point => g v.1 v.2 a b)
      ((0 : ℂ), storedEval (Y 0) true x₀))
    (hgr : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2) ((0 : ℂ), (x₀, q)))
    (hdet : (generationAuxMetric (Y 0) (g 0) x₀).det ≠ 0) :
    AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2)
      (((0 : ℂ), q), x₀) := by
  have hε : AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => p.1.1) (((0 : ℂ), q), x₀) :=
    AnalyticAt.comp (g := fun a : ℂ × K5Dir => a.1) (f := fun p : (ℂ × K5Dir) × MPt => p.1)
      analyticAt_fst analyticAt_fst
  have hqa : AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => p.1.2) (((0 : ℂ), q), x₀) :=
    AnalyticAt.comp (g := fun a : ℂ × K5Dir => a.2) (f := fun p : (ℂ × K5Dir) × MPt => p.1)
      analyticAt_snd analyticAt_fst
  refine tr_launchRayField_analyticAt (Y := Y) (g := g) (i := i) (p₀ := (((0 : ℂ), q), x₀))
    (fun a b => ?_) hdet ?_
  · exact AnalyticAt.comp (g := fun v : ℂ × MPt => generationAuxMetric (Y v.1) (g v.1) v.2 a b)
      (f := fun p : (ℂ × K5Dir) × MPt => (p.1.1, p.2))
      ((tr2_generationAuxMetric_analyticAt tr_analyticAt_partial_fderiv) hσ hE hg a b) (hε.prod analyticAt_snd)
  · exact AnalyticAt.comp (g := fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2)
      (f := fun p : (ℂ × K5Dir) × MPt => (p.1.1, (p.2, p.1.2))) hgr
      (hε.prod (analyticAt_snd.prod hqa))

private theorem tr2_launchRay_inputs_core (tr_analyticAt_partial_fderiv : T_6_3_tr_analytic_at_partial_fderiv) (tr_launchRayField_analyticAt : T_6_3_tr_launch_ray_field_analytic_at) {P : GenerationPresentation} {D : GenerationDomains}
    {Y : ℂ → StoredRayTuple ℂ} {g : ℂ → MetricField} {S0 : RayTuple K5Chart}
    (dom : HasCommonSkyBuffer D) (center0 : IsActualCentralStorage D (Y 0) S0)
    (geom0 : IsStoredRayGeometry D (Y 0) S0) (aux0 : IsPrescribedAuxiliaryMetric D (Y 0) (g 0))
    (i : K5Chart) {z₀ : P9Pt} (hz₀ : CompactModelSky z₀)
    (hMo : ∀ (s : Fin 5) (z : P9Pt), z ∈ D.parent (.moser i false s) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.moser i false s) v.2) ((0 : ℂ), z))
    (hEv : ∀ (inv : Bool) (s : Index) (x : MPt), x ∈ D.parent (.evaluation inv s) →
      AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation inv s) v.2) ((0 : ℂ), x))
    (hDe : ∀ x : MPt, x ∈ D.parent (.density false) →
      AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.density false) v.2) ((0 : ℂ), x))
    (hGr : ∀ y : MPt × K5Dir, y ∈ D.parent (.graph i) →
      AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2) ((0 : ℂ), y))
    (hg : ∀ a b, AnalyticAt ℂ (fun v : ℂ × Point => g v.1 v.2 a b) ((0 : ℂ), (0 : Point))) :
    AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2)
        (((0 : ℂ), launchRayAngle z₀), launchRayStart P (Y 0) i z₀) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) ((0 : ℂ), z₀) := by
  obtain ⟨hzc, hzM, hq₀, -, -⟩ := tr2CompactSky_facts dom i hz₀
  have dom' := dom
  obtain ⟨hpt, -, -, -, -, hchartMoser, -, hballCore, _mg, -, hcp⟩ := dom'
  have hcoreParent : ∀ s x, x ∈ D.core s → x ∈ D.parent s := fun s _ hx => (hcp s).2.2.1 hx
  have h0ball : (0 : MPt) ∈ Metric.ball (0 : MPt) D.pointRadius := Metric.mem_ball_self hpt
  have hdet : (generationAuxMetric (Y 0) (g 0) 0).det ≠ 0 := (aux0 0 h0ball).1
  rcases hS0 : S0 with ⟨U, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  rw [hS0] at center0 geom0
  obtain ⟨hE0, hEi0, -, -, -, hcentral, -⟩ := center0
  have hU : U = D.chart := geom0.1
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
  have hg' : ∀ a b, AnalyticAt ℂ (fun v : ℂ × Point => g v.1 v.2 a b)
      ((0 : ℂ), storedEval (Y 0) true 0) := by
    rw [hEi0]
    exact hg
  refine ⟨?_, ?_⟩
  · rw [hx0]
    exact tr2_launchRayField_analyticAt_of_components tr_analyticAt_partial_fderiv tr_launchRayField_analyticAt (i := i) (q := launchRayAngle z₀)
      (x₀ := 0) (hDe 0 (hcoreParent _ _ ((hballCore 0 h0ball).2.1 false)))
      (fun s => hEv true s 0 (hcoreParent _ _ ((hballCore 0 h0ball).1 true s))) hg'
      (hGr _ (hcoreParent _ _ ((hballCore 0 h0ball).2.2 i _ hq₀).1)) hdet
  · refine tr2_launchRayStart_analyticAt
      (fun s => hMo s z₀ (hcoreParent _ _ (hchartMoser i s hzc))) ?_
    rw [hhb]
    exact fun s => hEv false s 0 (hcoreParent _ _ ((hballCore 0 h0ball).1 false s))

/-- The card `T_6_3_tr2_launch_ray_inputs_core`. -/
theorem S_6_3_tr2_launch_ray_inputs_core_v1
    (h1 : T_6_3_tr_analytic_at_partial_fderiv)
    (h2 : T_6_3_tr_launch_ray_field_analytic_at) :
    T_6_3_tr2_launch_ray_inputs_core := by
  unfold T_6_3_tr2_launch_ray_inputs_core
  intro P D Y g S0 dom center0 geom0 aux0 i z₀ hz₀ hMo hEv hDe hGr hg
  exact @tr2_launchRay_inputs_core h1 h2 P D Y g S0 dom center0 geom0 aux0 i z₀ hz₀ hMo hEv hDe hGr hg

end ProjectiveTwistorEinsteinGerms.Cards
