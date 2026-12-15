module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_joint_fundamental_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_shared_ray_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_mul
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Filter Set
open ActualMetricCovariantSlotCommutator
open MultiParameterNativeJets (analyticAt_coordinatePartial)
open scoped Topology BigOperators

private theorem h5Fund_ricci_analyticAt (g : ℂ → MetricField) (y : MPt)
    (hg : ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, y))
    (hdet : (g 0 y).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, y) := by
  have hraised : ∀ a p q m : Index, AnalyticAt ℂ (fun u : ℂ × MPt =>
      raisedCurvature (g u.1) (ordinaryMetricInverse (g u.1)) u.2 a p q m) (0, y) :=
    fun a p q m => by
      have conn := GenericAnalyticGeodesic.analyticAt_connection_joint g hg hdet
      unfold raisedCurvature
      exact ((analyticAt_coordinatePartial (conn p q m) a).fun_sub
        (analyticAt_coordinatePartial (conn a q m) p)).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          ((conn a n m).fun_mul (conn p q n)).fun_sub ((conn p n m).fun_mul (conn a q n)))
  unfold generationRicci WaveMetricGeometry.ricci curvature
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun e _ =>
      (GenericAnalyticGeodesic.analyticAt_inverse_component g hg hdet a e).fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hg e m).fun_mul (hraised a b c m))

private theorem h5Fund_ampAnalytic (coeff : T_6_amp_coeff_spatial_deriv)
    (g : ℂ → (P9Pt × ℂ) → ℂ) (y : (P9Pt × ℂ)) (h : AnalyticAt ℂ (fun v : ℂ × (P9Pt × ℂ) => g v.1 v.2) (0,y)) (k : ℕ) :
    AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => g ε x) k) y := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 h.eventually_analyticAt
  have ha : AnalyticOnNhd ℂ (fun v : ℂ × (P9Pt × ℂ) => g v.1 v.2)
      (ball (0 : ℂ) δ ×ˢ ball y δ) := fun v hv => hball (by rw [← ball_prod_same]; exact hv)
  exact (coeff (P9Pt × ℂ) _ δ _ isOpen_ball hδ ha).1 k y (mem_ball_self hδ)

set_option maxHeartbeats 500000 in
private theorem h5Fund_potential (cal : T_5_ft14_step_jet_calculus_v1)
    (comp : T_6_jet_multivariate_comp_inner) (clock : T_h_5_trial_shared_ray_clock_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {N : ℕ} {p : GenerationParam k}
    (h : HasNonCircularSec5TrialStageAt P a E N p)
    (i : K5Chart) (z : P9Pt) (hz : z ∈ (E.trial N p).chart i)
    (t : ℂ) (ht : t ∈ (E.trialReadout N p).rayDomain i z) :
    let R := E.trialReadout N p
    let K := fun v : ℂ × (P9Pt × ℂ) => h5TrialRayPolynomialPotential N R i v.1 v.2.1 v.2.2
    AnalyticAt ℂ K (0,z,t) ∧ K (0,z,t) = 0 ∧
    jetTrunc (N+1) (fun ε => K (ε,z,t)) =
      jetTrunc (N+1) (fun ε => ft14LightStageOptPot R.lift ε i z t) ∧
    AnalyticAt ℂ (fun ε => ft14LightStageOptPot R.lift ε i z t) 0 := by
  intro R K
  let C := E.trial N p
  obtain ⟨ρc, hρc, hDom, hProps, _⟩ := clock h
  obtain ⟨rpt,rdir,ρ,_Ropt,d,h55,_⟩ := h
  obtain ⟨hP,hGraph,_hCG,_hDen,_hd0,hCan,_⟩ := h55
  obtain ⟨xFlat,_tauFlat,xAnalytic,xDerivCoord,vAnalytic,_tauAnalytic⟩ := hProps
  have htB : t ∈ ball (0 : ℂ) ρ := by rwa [hCan.2.2.1] at ht
  have toClock (s : ℂ) (hs : s ∈ ball (0 : ℂ) ρ) : s ∈ ball (0 : ℂ) ρc := by
    rw [← congrFun (congrFun hDom i) z, hCan.2.2.1]
    exact hs
  have htC := toClock t htB
  let X := h5TrialRayPolynomial N R i
  let Y := fun ε : ℂ => R.lift.rayPoint ε i z
  let c := ft2RayPoint i z t
  have hc : c ∈ ball (0 : MPt) rpt := cal.2.2.2.2.2.2.2.1 hGraph.2.2.2.2.2.2.2.2.2 hz htB
  have hXA : AnalyticAt ℂ (fun v : (ℂ × P9Pt) × ℂ => X v.1.1 v.1.2 v.2) ((0,z),t) :=
    AnalyticAt.pi (xAnalytic i 0 z hz t htC)
  have hVA : AnalyticAt ℂ (fun v : (ℂ × P9Pt) × ℂ => deriv (X v.1.1 v.1.2) v.2) ((0,z),t) :=
    AnalyticAt.pi (vAnalytic i 0 z hz t htC)
  have hXY : X 0 z t = c := xFlat i z hz t htC
  have hYflat : Y 0 t = c := (cal.2.2.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan hz htB).1
  have hAuxFlat (y : MPt) (hy : y ∈ ball (0 : MPt) rpt) :
      R.lift.auxMetric 0 y = FixedTangent.metric :=
    cal.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan hy
  have hAuxAnalytic (a b : Index) :
      AnalyticAt ℂ (fun v : ℂ × MPt => R.lift.auxMetric v.1 v.2 a b) (0,c) :=
    hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 c (by rw [hCan.1]; exact hc) a b
  have hDet : (R.lift.auxMetric 0 c).det ≠ 0 := by
    rw [hAuxFlat c hc]
    exact (FixedTangent.metricOver_isUnit_det ℂ).ne_zero
  let A := fun (v : ℂ × (MPt × MPt)) => (1/2 : ℂ) * ∑ a : Index, ∑ b : Index,
    generationRicci (R.lift.auxMetric v.1) v.2.1 a b * v.2.2 a * v.2.2 b
  have hA (V : MPt) : AnalyticAt ℂ A (0,c,V) := by
    refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ => ?_)
    have r : AnalyticAt ℂ (fun v : ℂ × (MPt × MPt) =>
        generationRicci (R.lift.auxMetric v.1) v.2.1 a b) (0,c,V) :=
      AnalyticAt.comp
        (g := fun v : ℂ × MPt => generationRicci (R.lift.auxMetric v.1) v.2 a b)
        (f := fun v : ℂ × (MPt × MPt) => (v.1,v.2.1)) (x := (0,c,V))
        (h5Fund_ricci_analyticAt R.lift.auxMetric c hAuxAnalytic hDet a b)
        (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
    have hV (b : Index) : AnalyticAt ℂ (fun v : ℂ × (MPt × MPt) => v.2.2 b) (0,c,V) :=
      AnalyticAt.comp (f := fun v : ℂ × (MPt × MPt) => v.2.2)
        (g := (ContinuousLinearMap.proj b : MPt →L[ℂ] ℂ)) (x := (0,c,V))
        ((ContinuousLinearMap.proj b : MPt →L[ℂ] ℂ).analyticAt V)
        (analyticAt_snd.comp analyticAt_snd)
    exact (r.fun_mul (hV a)).fun_mul (hV b)
  have hK : AnalyticAt ℂ K (0,z,t) := by
    let adapt : ℂ × (P9Pt × ℂ) → (ℂ × P9Pt) × ℂ := fun v => ((v.1,v.2.1),v.2.2)
    have ha : AnalyticAt ℂ adapt (0,z,t) :=
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
    have hx : AnalyticAt ℂ (fun v : ℂ × (P9Pt × ℂ) => X v.1 v.2.1 v.2.2) (0,z,t) :=
      AnalyticAt.comp (f := adapt) (x := (0,z,t)) hXA ha
    have hv : AnalyticAt ℂ (fun v : ℂ × (P9Pt × ℂ) => deriv (X v.1 v.2.1) v.2.2) (0,z,t) :=
      AnalyticAt.comp (f := adapt) (x := (0,z,t)) hVA ha
    have harg : AnalyticAt ℂ (fun v : ℂ × (P9Pt × ℂ) =>
        (v.1,X v.1 v.2.1 v.2.2,deriv (X v.1 v.2.1) v.2.2)) (0,z,t) :=
      analyticAt_fst.prod (hx.prod hv)
    have ha' : AnalyticAt ℂ A (0,X 0 z t,deriv (X 0 z) t) := by
      rw [hXY]
      exact hA _
    exact AnalyticAt.comp (g := A) (x := (0,z,t)) (f := fun v : ℂ × (P9Pt × ℂ) =>
      (v.1,X v.1 v.2.1 v.2.2,deriv (X v.1 v.2.1) v.2.2)) ha' harg
  have hK0 : K (0,z,t) = 0 := by
    have hflat : (R.lift.auxMetric 0) =ᶠ[𝓝 c] fun _ => FixedTangent.metric :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hc) hAuxFlat
    have hzero (a b : Index) : generationRicci (R.lift.auxMetric 0) c a b = 0 :=
      (cal.2.2.2.2.2.2.2.2.2.1 hflat a b).trans (cal.2.2.2.2.2.2.2.2.2.2.1 c a b)
    change (1/2 : ℂ) * (∑ a : Index, ∑ b : Index,
      generationRicci (R.lift.auxMetric 0) (X 0 z t) a b *
        deriv (X 0 z) t a * deriv (X 0 z) t b) = 0
    rw [hXY]
    simp [hzero]
  have hReadAn := hCan.2.2.2.2.2.2.2.2.2.2.1
  have hYcoord (s : ℂ) (hs : s ∈ ball (0 : ℂ) ρ) (b : Index) :
      AnalyticAt ℂ (fun v : ℂ × ℂ => Y v.1 v.2 b) (0,s) :=
    (hReadAn.2.2.2.1 i z (Or.inl hz) s (by rw [hCan.2.2.1]; exact hs)).1 b
  have hXd (s : ℂ) (hs : s ∈ ball (0 : ℂ) ρ) (b : Index) :
      AnalyticAt ℂ (fun v : ℂ × ℂ => X v.1 z v.2 b) (0,s) :=
    AnalyticAt.comp (g := fun v : (ℂ × P9Pt) × ℂ => X v.1.1 v.1.2 v.2 b)
      (f := fun v : ℂ × ℂ => ((v.1,z),v.2)) (x := (0,s))
      (xAnalytic i 0 z hz s (toClock s hs) b)
      ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
  let P₁ := fun ε (b : Bool × Index) => if b.1 then deriv (X ε z) t b.2 else X ε z t b.2
  let P₂ := fun ε (b : Bool × Index) => if b.1 then deriv (Y ε) t b.2 else Y ε t b.2
  have hProj (Z : ℂ → ℂ → MPt)
      (hZ : ∀ b : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => Z v.1 v.2 b) (0,t)) (b : Index) :
      (fun ε => deriv (Z ε) t b) =ᶠ[𝓝 (0 : ℂ)] (fun ε => deriv (fun s => Z ε s b) t) := by
    have hn : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a : Index, AnalyticAt ℂ (fun s => Z ε s a) t := by
      rw [Filter.eventually_all]
      intro a
      have hc : ContinuousAt (fun ε : ℂ => (ε,t)) 0 := continuousAt_id.prodMk continuousAt_const
      exact (hc.eventually (hZ a).eventually_analyticAt).mono fun ε hε =>
        AnalyticAt.comp (f := fun s : ℂ => (ε,s)) hε (analyticAt_const.prod analyticAt_id)
    exact hn.mono fun ε hε => congrFun (cal.2.1.1 fun a => (hε a).differentiableAt.hasDerivAt).deriv b
  have hPA (Z : ℂ → ℂ → MPt)
      (hZ : ∀ b : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => Z v.1 v.2 b) (0,t)) :
      AnalyticAt ℂ (fun ε (b : Bool × Index) =>
        if b.1 then deriv (Z ε) t b.2 else Z ε t b.2) 0 := by
    refine AnalyticAt.pi fun ⟨b,a⟩ => ?_
    cases b
    · exact AnalyticAt.comp (f := fun ε : ℂ => (ε,t)) (hZ a) (analyticAt_id.prod analyticAt_const)
    · exact (AnalyticAt.comp (f := fun ε : ℂ => (ε,t)) (cal.2.1.2.1 (hZ a))
        (analyticAt_id.prod analyticAt_const)).congr (hProj Z hZ a).symm
  have hP₁ : AnalyticAt ℂ P₁ 0 := hPA (fun ε => X ε z) (hXd t htB)
  have hP₂ : AnalyticAt ℂ P₂ 0 := hPA Y (hYcoord t htB)
  have hXjet (s : ℂ) (b : Index) : jetTrunc (N+1) (fun ε => X ε z s b) =
      jetTrunc (N+1) (fun ε => Y ε s b) := cal.2.1.2.2.2.2.2.2.2.2.2.2.1 (N+1) _
  have hJ : jetTruncVec (N+1) P₁ = jetTruncVec (N+1) P₂ := by
    funext ⟨b,a⟩
    cases b
    · exact hXjet t a
    · change jetTrunc (N+1) (fun ε => deriv (X ε z) t a) =
          jetTrunc (N+1) (fun ε => deriv (Y ε) t a)
      rw [cal.1.2.1 (N+1) (hProj (fun ε => X ε z) (hXd t htB) a),
        cal.1.2.1 (N+1) (hProj Y (hYcoord t htB) a)]
      have hComp : ∀ᶠ s in 𝓝 t, jetTrunc (N+1) (fun ε => X ε z s a) =
          jetTrunc (N+1) (fun ε => Y ε s a) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds htB) fun s _ => hXjet s a
      exact cal.2.1.2.2.2.1 (N+1)
        (F := fun v : ℂ × ℂ => X v.1 z v.2 a) (G := fun v : ℂ × ℂ => Y v.1 v.2 a) (t₀ := t)
        (hXd t htB a) (hYcoord t htB a) hComp
  let W := fun v : ℂ × (Bool × Index → ℂ) =>
    (v.1, (fun a : Index => v.2 (false,a)), (fun a : Index => v.2 (true,a)))
  have hWA (ε : ℂ) (b : Bool × Index → ℂ) : AnalyticAt ℂ W (ε,b) := by
    have hSlot (u : Bool) (a : Index) :
        AnalyticAt ℂ (fun v : ℂ × (Bool × Index → ℂ) => v.2 (u,a)) (ε,b) :=
      AnalyticAt.comp (g := (ContinuousLinearMap.proj (u,a) : (Bool × Index → ℂ) →L[ℂ] ℂ))
        (f := Prod.snd) (x := (ε,b))
        ((ContinuousLinearMap.proj (u,a) : (Bool × Index → ℂ) →L[ℂ] ℂ).analyticAt b)
        analyticAt_snd
    have hPull (u : Bool) : AnalyticAt ℂ
        (fun v : ℂ × (Bool × Index → ℂ) => fun a : Index => v.2 (u,a)) (ε,b) :=
      AnalyticAt.pi (hSlot u)
    exact analyticAt_fst.prod ((hPull false).prod (hPull true))
  have hAP₁ : AnalyticAt ℂ (A ∘ W) (0,P₁ 0) := by
    refine AnalyticAt.comp (f := W) ?_ (hWA 0 (P₁ 0))
    change AnalyticAt ℂ A (0,X 0 z t,deriv (X 0 z) t)
    rw [hXY]
    exact hA _
  have hAP₂ : AnalyticAt ℂ (A ∘ W) (0,P₂ 0) := by
    refine AnalyticAt.comp (f := W) ?_ (hWA 0 (P₂ 0))
    change AnalyticAt ℂ A (0,Y 0 t,deriv (Y 0) t)
    rw [hYflat]
    exact hA _
  refine ⟨hK,hK0,comp (Bool × Index) (N+1) (A ∘ W) P₁ P₂ hP₁ hP₂ hAP₁ hJ,?_⟩
  exact AnalyticAt.comp (f := fun ε : ℂ => (ε,P₂ ε)) hAP₂ (analyticAt_id.prod hP₂)


theorem S_h_5_trial_joint_fundamental_v1_v1
    (clock : T_h_5_trial_shared_ray_clock_v1)
    (cal : T_5_ft14_step_jet_calculus_v1)
    (comp : T_6_jet_multivariate_comp_inner)
    (amp : T_6_amp_coeff_spatial_deriv)
    (basic : T_5_jet_coeff_basic)
    (prod : T_5_jet_coeff_mul)
    (coeff : T_6_jet_coeff_trunc_formula) : T_h_5_trial_joint_fundamental_v1 := by
  intro k P a E N p h C R i z hz t ht
  have hStage := h
  obtain ⟨rpt,rdir,ρ,_Ropt,d,h55,_⟩ := h
  obtain ⟨_hP,hGraph,_hCG,_hDen,_hd0,hCan,_⟩ := h55
  let M := N+1
  let D := ball (0 : ℂ) ρ
  let W := C.chart i ×ˢ D
  let K := fun ε x s => h5TrialRayPolynomialPotential N R i ε x s
  let F := fun n a b (v : P9Pt × ℂ) =>
    ampTaylorCoeff (fun ε => R.lift.fundamental ε i v.2 v.1 a b) n
  have hρ : 0 < ρ := hGraph.2.2.2.2.2.2.2.2.2.1
  have ho : IsOpen (C.chart i) := by
    rw [← (hGraph.1.2.2.1 i).1]
    exact (hGraph.1.2.1 i i).1
  have hDom : R.rayDomain = fun _ _ => D := hCan.2.2.1
  have toDom (x : P9Pt) (s : ℂ) (hs : s ∈ D) : s ∈ R.rayDomain i x := by rwa [hDom]
  have hK (x : P9Pt) (hx : x ∈ C.chart i) (s : ℂ) (hs : s ∈ D) :=
    h5Fund_potential cal comp clock hStage i x hx s (toDom x s hs)
  have hKa (n : ℕ) :
      AnalyticOnNhd ℂ (fun v : P9Pt × ℂ => ampTaylorCoeff (fun ε => K ε v.1 v.2) n) W :=
    fun v hv => h5Fund_ampAnalytic amp _ v (hK _ hv.1 _ hv.2).1 n
  obtain ⟨_,_,_,_,_,_,_,_,_,_hStage,hAn,_hSym,_hFlat,_hHit,_hInit,hOde⟩ := hCan
  have hFAt (x : P9Pt) (hx : x ∈ C.chart i) (s : ℂ) (hs : s ∈ D) (j b : Fin 2) :
      AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.fundamental v.1 i v.2 x j b) (0,s) :=
    (hAn.2.2.2.1 i x (Or.inl hx) s (toDom x s hs)).2.2.1 j b
  have hF0 (x : P9Pt) (hx : x ∈ C.chart i) (n : ℕ) (hn : n ≤ M) (j b : Fin 2) :
      F n j b (x,0) = if n = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) j b else 0 := by
    have ef : (fun ε => R.lift.fundamental ε i 0 x j b) =ᶠ[𝓝 (0 : ℂ)]
        fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) j b :=
      (hOde i x hx).mono fun ε hε => congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m j b) hε.2.2.1
    have hf := cal.1.2.1 M ef
    rw [cal.1.2.2.1] at hf
    have he := congrArg (fun m => jetCoeff M m n) hf
    rw [coeff,ite_eq_left hn] at he
    change F n j b (x,0) = _
    exact he.trans ((basic M).2.2.2.1 _ _)
  have hFDeriv (x : P9Pt) (hx : x ∈ C.chart i) (s : ℂ) (hs : s ∈ D)
      (n : ℕ) (hn : n ≤ M) (b : Fin 2) :
      HasDerivAt (fun t => F n 0 b (x,t)) (F n 1 b (x,s)) s ∧
      HasDerivAt (fun t => F n 1 b (x,t))
        (-(∑ r ∈ Finset.range n, ampTaylorCoeff (fun ε => K ε x s) (r+1) *
          F (n-(r+1)) 0 b (x,s))) s := by
    obtain ⟨h₀, d₀⟩ := cal.2.1.2.2.1 (hFAt x hx s hs 0 b) n
    obtain ⟨h₁, d₁⟩ := cal.2.1.2.2.1 (hFAt x hx s hs 1 b) n
    have row0 : (fun ε => deriv (fun t => R.lift.fundamental ε i t x 0 b) s) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => R.lift.fundamental ε i s x 1 b :=
      (hOde i x hx).mono fun ε hε => ((hε.2.2.2 s hs b).1).deriv
    have row1 : (fun ε => deriv (fun t => R.lift.fundamental ε i t x 1 b) s) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => -(ft14LightStageOptPot R.lift ε i x s * R.lift.fundamental ε i s x 0 b) :=
      (hOde i x hx).mono fun ε hε => ((hε.2.2.2 s hs b).2).deriv
    have hEq0 := (cal.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 M _ _).1 (cal.1.2.1 M row0) n hn
    have eq1 := cal.1.2.1 M row1
    let Kraw := fun ε => ft14LightStageOptPot R.lift ε i x s
    let Fraw := fun ε => R.lift.fundamental ε i s x 0 b
    have aF : AnalyticAt ℂ Fraw 0 :=
      AnalyticAt.comp (f := fun ε : ℂ => (ε,s)) (hFAt x hx s hs 0 b) (analyticAt_id.prod analyticAt_const)
    have aK : AnalyticAt ℂ Kraw 0 := (hK x hx s hs).2.2.2
    have eqJ : jetTrunc M (fun ε => deriv (fun t => R.lift.fundamental ε i t x 1 b) s) =
        (-1 : ℂ) • (jetTrunc M (fun ε => K ε x s) * jetTrunc M Fraw) := by
      rw [eq1]
      change jetTrunc M (fun ε => -(Kraw ε * Fraw ε)) = _
      rw [cal.1.2.2.2.2.2.2.2.1 M (aK.fun_mul aF),
        cal.1.2.2.2.2.2.2.1 M aK aF, ← (hK x hx s hs).2.2.1]
      simp only [neg_smul,one_smul]
      rfl
    have hE := congrArg (fun a => jetCoeff M a n) eqJ
    rw [coeff,ite_eq_left hn] at hE
    have cCoef (f : ℂ → ℂ) (m : ℕ) (hm : m ≤ M) :=
      (coeff M f m).trans (ite_eq_left hm)
    have hzero : ampTaylorCoeff (fun ε => K ε x s) 0 = 0 := by
      simpa only [ampTaylorCoeff,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,iteratedDeriv_zero]
        using (hK x hx s hs).2.1
    have hmul := prod M (jetTrunc M (fun ε => K ε x s)) (jetTrunc M Fraw) n hn
    rw [Finset.sum_range_succ'] at hmul
    rw [cCoef (fun ε => K ε x s) 0 (Nat.zero_le M),hzero,zero_mul,add_zero] at hmul
    have hsums : (∑ r ∈ Finset.range n, jetCoeff M (jetTrunc M (fun ε => K ε x s)) (r+1) *
        jetCoeff M (jetTrunc M Fraw) (n-(r+1))) =
        ∑ r ∈ Finset.range n, ampTaylorCoeff (fun ε => K ε x s) (r+1) *
          F (n-(r+1)) 0 b (x,s) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.1 hr
      rw [cCoef _ _ (by omega),cCoef _ _ (by omega)]
    rw [hsums] at hmul
    rw [(basic M).2.1,hmul] at hE
    have e0 : deriv (fun t => F n 0 b (x,t)) s = F n 1 b (x,s) := d₀.trans hEq0
    have df0 : HasDerivAt (fun t => F n 0 b (x,t))
        (deriv (fun t => F n 0 b (x,t)) s) s := h₀.differentiableAt.hasDerivAt
    rw [e0] at df0
    refine ⟨df0,?_⟩
    have hresult : deriv (fun t => F n 1 b (x,t)) s =
        -(∑ r ∈ Finset.range n, ampTaylorCoeff (fun ε => K ε x s) (r+1) *
          F (n-(r+1)) 0 b (x,s)) := by
      exact d₁.trans (by simpa only [neg_mul,one_mul] using hE)
    have df1 : HasDerivAt (fun t => F n 1 b (x,t))
        (deriv (fun t => F n 1 b (x,t)) s) s := h₁.differentiableAt.hasDerivAt
    rw [hresult] at df1
    exact df1
  have hFam (n : ℕ) (hn : n ≤ M) (j b : Fin 2) : AnalyticOnNhd ℂ (F n j b) W := by
    induction n using Nat.strong_induction_on generalizing j b with
    | h n ih =>
      let V := fun v : P9Pt × ℂ => -(∑ r ∈ Finset.range n,
        ampTaylorCoeff (fun ε => K ε v.1 v.2) (r+1) * F (n-(r+1)) 0 b v)
      have hV : AnalyticOnNhd ℂ V W := fun v hv =>
        (Finset.analyticAt_fun_sum (Finset.range n) fun r hr => by
          have hr' := Finset.mem_range.1 hr
          exact (hKa (r+1) v hv).mul ((ih (n-(r+1)) (by omega) (by omega) 0 b) v hv)).neg
      let init (a : Fin 2) := fun _ : P9Pt => if n = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) a b else 0
      have hP₁ : AnalyticOnNhd ℂ (F n 1 b) W :=
        cal.2.1.2.2.2.2.2.2.2.2.2.2.2 (f := fun x t => F n 1 b (x,t)) (f0 := init 1) (h := V)
          ho hρ analyticOnNhd_const hV
          (fun x hx => hF0 x hx n hn 1 b) (fun x hx s hs => (hFDeriv x hx s hs n hn b).2)
      have hP₀ : AnalyticOnNhd ℂ (F n 0 b) W :=
        cal.2.1.2.2.2.2.2.2.2.2.2.2.2 (f := fun x t => F n 0 b (x,t)) (f0 := init 0) (h := F n 1 b)
          ho hρ analyticOnNhd_const hP₁
          (fun x hx => hF0 x hx n hn 0 b) (fun x hx s hs => (hFDeriv x hx s hs n hn b).1)
      fin_cases j
      · exact hP₀
      · exact hP₁
  have htD : t ∈ D := by simpa only [hDom] using ht
  obtain ⟨hA,_,hEq,hRawA⟩ := hK z hz t htD
  refine ⟨hA,hEq,hRawA,fun j b => ⟨?_,?_,?_⟩⟩
  · rw [hDom]
    exact fun n hn => hFam n hn j b
  · refine Finset.analyticAt_fun_sum (Finset.range (M+1)) fun n hn => ?_
    have hBase : AnalyticAt ℂ (F n j b) (z,t) :=
      hFam n (by have hn' := Finset.mem_range.1 hn; omega) j b (z,t) ⟨hz,htD⟩
    have hTerm : AnalyticAt ℂ (fun v : ℂ × (P9Pt × ℂ) => F n j b v.2) (0,z,t) :=
      AnalyticAt.comp (f := Prod.snd) (x := (0,z,t)) hBase analyticAt_snd
    exact hTerm.fun_mul (analyticAt_fst.pow n)
  · exact cal.2.1.2.2.2.2.2.2.2.2.2.2.1 M _

end ProjectiveTwistorEinsteinGerms.Cards

end
