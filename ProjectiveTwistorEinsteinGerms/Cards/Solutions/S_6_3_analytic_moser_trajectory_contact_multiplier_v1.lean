module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_moser_trajectory_contact_multiplier
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_time_field_path_composition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_contact_moser_rate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_generation_flat_model_form
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_moser_path_with_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_moser_trajectory_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_contact_moser_multiplier_from_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_contact_moser_pullback_has_deriv_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_eventually_actual_moser_path_in_open
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_segment_lift
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open AnalyticRadialLift Filter Set

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

local notation "Covector" => (P9Pt →L[ℂ] ℂ)

private def firstCoordinatePath : MoserPath →L[ℂ] C(Segment, ℂ) := by
  let e : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let L : MoserPath →ₗ[ℂ] C(Segment, ℂ) :=
    { toFun := fun f => ⟨fun s => e (f s), e.continuous.comp f.continuous⟩
      map_add' := fun f g => by ext s; exact e.map_add (f s) (g s)
      map_smul' := fun c f => by ext s; exact e.map_smul c (f s) }
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := MoserPath)
    (F := C(Segment, ℂ)) (σ := RingHom.id ℂ) L ‖e‖ (fun f => ?_)
  apply (ContinuousMap.norm_le (L f) (mul_nonneg (norm_nonneg e) (norm_nonneg f))).mpr
  intro s
  exact (e.le_opNorm (f s)).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm s) (norm_nonneg e))

private theorem analyticMoserRate_along_path (actualMoserTimeField_pathComposition : T_holo_segment_lift → T_6_3_actual_moser_time_field_path_composition)
    (lift : T_holo_segment_lift) {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (R : U × ℂ × P9Pt → ℂ) (p : U) (z : P9Pt) (Φ : U × P9Pt → MoserPath)
    (hΦ : AnalyticAt ℂ Φ (p,z)) (hΦ0 : Φ (p,z) = ContinuousMap.const Segment z)
    (hR : ∀ s : Segment, AnalyticAt ℂ R (p,((s : ℝ) : ℂ),z)) :
    ∃ r : U × P9Pt → C(Segment, ℂ), AnalyticAt ℂ r (p,z) ∧
      ∀ᶠ q in 𝓝 (p,z), ∀ s : Segment, r q s = R (q.1,((s : ℝ) : ℂ),Φ q s) := by
  let e : ℂ →L[ℂ] P9Pt := ContinuousLinearMap.toSpanSingleton ℂ (PrescribedMoserField.basis 0)
  let inject : U × ℂ × P9Pt → P9Pt := fun q => e (R q)
  have hI (s : Segment) : AnalyticAt ℂ inject (p,((s : ℝ) : ℂ),z) := by
    have hEval : AnalyticAt ℂ (fun r : ℂ => e r) (R (p,((s : ℝ) : ℂ),z)) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ) (F := P9Pt) e _
    exact hEval.comp (f := R) (x := (p,((s : ℝ) : ℂ),z)) (hR s)
  obtain ⟨N,hN,hNeq⟩ := actualMoserTimeField_pathComposition lift inject p z hI
  let usePath := fun q : U × P9Pt => (q.1,Φ q)
  have hUse : AnalyticAt ℂ usePath (p,z) := analyticAt_fst.prod hΦ
  have hN' : AnalyticAt ℂ N (usePath (p,z)) := by
    change AnalyticAt ℂ N (p,Φ (p,z))
    rw [hΦ0]
    exact hN
  have hProj : AnalyticAt ℂ (fun f : MoserPath => firstCoordinatePath f) (N (usePath (p,z))) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := MoserPath) (F := C(Segment, ℂ)) firstCoordinatePath _
  let r := fun q => firstCoordinatePath (N (usePath q))
  have hR' : AnalyticAt ℂ r (p,z) :=
    hProj.comp (f := fun q => N (usePath q)) (x := (p,z)) (hN'.comp (f := usePath) (x := (p,z)) hUse)
  have hs : ∀ᶠ q in 𝓝 (p,z),
      ∀ s : Segment, N (usePath q) s = inject (q.1,((s : ℝ) : ℂ),Φ q s) := by
    have hv := hUse.continuousAt.tendsto
    change Tendsto usePath (𝓝 (p,z)) (𝓝 (p,Φ (p,z))) at hv
    rw [hΦ0] at hv
    exact hv.eventually hNeq
  refine ⟨r,hR',?_⟩
  filter_upwards [hs] with q hq
  intro s
  change N (usePath q) s 0 = _
  rw [hq s]
  simp [inject, e, PrescribedMoserField.basis, ContinuousLinearMap.toSpanSingleton_apply]

set_option maxHeartbeats 1400000 in
/-- The full initialized trajectory for the prescribed field gives the
multiplicative contact identity on a joint parameter and spatial germ.
The multiplier is the exponential of the actual real scalar integral. -/
private theorem analyticMoserTrajectory_contactMultiplier (actualMoserTimeField_pathComposition : T_holo_segment_lift → T_6_3_actual_moser_time_field_path_composition) (analyticAt_contactMoserRate : T_6_3_analytic_at_contact_moser_rate) (analyticAt_generationFlatModelForm : T_6_3_analytic_at_generation_flat_model_form) (analyticMoserPath_with_velocity : T_holo_segment_lift → T_6_3_analytic_moser_path_with_velocity) (analyticMoserTrajectory_variation : T_6_3_analytic_moser_trajectory_variation) (contactMoserMultiplier_from_derivative : T_6_3_contact_moser_multiplier_from_derivative) (contactMoserPullback_hasDerivAt : T_6_3_contact_moser_pullback_has_deriv_at) (eventually_actualMoser_path_in_open : T_6_3_eventually_actual_moser_path_in_open)
    (lift : T_holo_segment_lift) {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (γ : U → P9Pt → Covector) (θ : ℂ → ℂ) (ν : ℂ) (Y : U × ℂ × P9Pt → P9Pt)
    (p : U) (z : P9Pt) (initial endpoint : Segment)
    (ha : 0 < (initial : ℝ)) (hb : (endpoint : ℝ) < 1) (hab : (initial : ℝ) ≤ (endpoint : ℝ))
    (hθ0 : θ ((initial : ℝ) : ℂ) = 0)
    (hθ : ∀ s : ℂ, AnalyticAt ℂ θ s)
    (hClock : ∀ s : ℝ, HasDerivAt (fun t : ℝ => θ (t : ℂ)) ν s)
    (hγ : AnalyticAt ℂ (fun q : U × P9Pt => γ q.1 q.2) (p,z))
    (hγ0 : γ p z = 0)
    (hY : ∀ s : Segment, AnalyticAt ℂ Y (p,((s : ℝ) : ℂ),z))
    (hY0 : ∀ s : Segment, Y (p,((s : ℝ) : ℂ),z) = 0)
    (hYd : ∀ s : Segment, HasFDerivAt (fun w => Y (p,((s : ℝ) : ℂ),w)) (0 : P9Pt →L[ℂ] P9Pt) z)
    (hContact : ∀ s : Segment, ∀ᶠ q in 𝓝 (p,((s : ℝ) : ℂ),z),
      let α := generationMoserPathForm (γ q.1) (θ q.2.1)
      α q.2.2 (Y q) = 0 ∧
      ∀ w, α q.2.2 w = 0 → formDeriv α q.2.2 (Y q) w = -(ν * γ q.1 q.2.2 w)) :
    ∃ (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ),
      AnalyticAt ℂ Φ (p,z) ∧ Φ (p,z) = ContinuousMap.const Segment z ∧
      (∀ s : Segment, HasFDerivAt (fun w => Φ (p,w) s) (ContinuousLinearMap.id ℂ P9Pt) z) ∧
      (∀ᶠ q in 𝓝 (p,z), ∀ s : Segment, Φ q s = q.2 +
        (∫ t in (initial : ℝ)..(s : ℝ),
          Y (q.1, ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ),
            Φ q (Set.projIcc 0 1 zero_le_one t)))) ∧
      AnalyticAt ℂ m (p,z) ∧
      ∀ᶠ q in 𝓝 (p,z),
        m q = contactMoserMultiplier (initial : ℝ)
          (fun t => contactMoserRate (γ q.1) (θ (t : ℂ)) ν
            (fun w => Y (q.1,(t : ℂ),w)) (Φ q (Set.projIcc 0 1 zero_le_one t)))
          (endpoint : ℝ) ∧ m q ≠ 0 ∧
        (∀ w : P9Pt, generationMoserPathForm (γ q.1) (θ ((endpoint : ℝ) : ℂ))
          (Φ q endpoint) (fderiv ℂ (fun x => Φ (q.1,x) endpoint) q.2 w) =
            m q * k5AlphaCLM q.2 w) := by
  obtain ⟨Φ,V,hΦ,hΦ0,hV,hEquation,hIntegral,hJet⟩ :=
    analyticMoserPath_with_velocity lift Y p z initial hY hY0 hYd
  let e := PrescribedMoserField.basis 0
  let α := fun q : U × ℂ × P9Pt => generationMoserPathForm (γ q.1) (θ q.2.1)
  let read := fun q : U × ℂ × P9Pt => contactMoserRate (γ q.1) (θ q.2.1) ν
    (fun w => Y (q.1,q.2.1,w)) q.2.2
  let cut := fun q : U × ℂ × P9Pt => (q.1,q.2.2)
  let G := fun q : U × P9Pt => γ q.1 q.2
  have hCut (q : U × ℂ × P9Pt) : AnalyticAt ℂ cut q :=
    analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)
  have hPivot (s : Segment) : α (p,((s : ℝ) : ℂ),z) z e ≠ 0 := by
    change (k5AlphaCLM z + θ ((s : ℝ) : ℂ) • γ p z) e ≠ 0
    rw [hγ0]
    simp [k5AlphaCLM, e, PrescribedMoserField.basis]
  have hα (s : Segment) : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => α q q.2.2)
      (p,((s : ℝ) : ℂ),z) := by
    have hSpace : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => q.2.2) (p,((s : ℝ) : ℂ),z) :=
      analyticAt_snd.comp analyticAt_snd
    have hTime : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => q.2.1) (p,((s : ℝ) : ℂ),z) :=
      analyticAt_fst.comp analyticAt_snd
    have hΘ : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => θ q.2.1) (p,((s : ℝ) : ℂ),z) :=
      (hθ ((s : ℝ) : ℂ)).comp (f := fun q : U × ℂ × P9Pt => q.2.1) (x := (p,((s : ℝ) : ℂ),z)) hTime
    exact ((analyticAt_generationFlatModelForm z).comp hSpace).fun_add
      (hΘ.fun_smul
        (hγ.comp (f := cut) (x := (p,((s : ℝ) : ℂ),z)) (hCut _)))
  have hRead (s : Segment) : AnalyticAt ℂ read (p,((s : ℝ) : ℂ),z) := by
    let split := fun q : U × ℂ × P9Pt => ((q.1,q.2.1),q.2.2)
    let merge := fun q : (U × ℂ) × P9Pt => (q.1.1,q.1.2,q.2)
    let untime := fun q : (U × ℂ) × P9Pt => (q.1.1,q.2)
    have hsplit : AnalyticAt ℂ split (p,((s : ℝ) : ℂ),z) :=
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod (analyticAt_snd.comp analyticAt_snd)
    have hmerge : AnalyticAt ℂ merge ((p,((s : ℝ) : ℂ)),z) :=
      (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    have huntime : AnalyticAt ℂ untime ((p,((s : ℝ) : ℂ)),z) :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have hH := analyticAt_contactMoserRate
      (fun (q : U × ℂ) => γ q.1) (fun q => θ q.2) ν
      (fun q w => Y (q.1,q.2,w)) ((p,((s : ℝ) : ℂ)),z)
      (hγ.comp (f := untime) (x := ((p,((s : ℝ) : ℂ)),z)) huntime)
      ((hθ ((s : ℝ) : ℂ)).comp (f := Prod.snd) (x := (p,((s : ℝ) : ℂ))) analyticAt_snd)
      ((hY s).comp (f := merge) (x := ((p,((s : ℝ) : ℂ)),z)) hmerge) (hPivot s)
    exact hH.comp (f := split) (x := (p,((s : ℝ) : ℂ),z)) hsplit
  obtain ⟨r,hr,hR⟩ := (analyticMoserRate_along_path actualMoserTimeField_pathComposition) lift read p z Φ hΦ hΦ0 hRead
  let P := VolterraPrimitive.primitiveCLM (F := ℂ)
  let I : C(Segment, ℂ) →L[ℂ] ℂ :=
    ((ContinuousMap.evalCLM ℂ endpoint).comp P) - ((ContinuousMap.evalCLM ℂ initial).comp P)
  let m := fun q => Complex.exp (I (r q))
  have hIntegrate : AnalyticAt ℂ (fun q => I (r q)) (p,z) := by
    have hEval : AnalyticAt ℂ (fun w : C(Segment, ℂ) => I w) (r (p,z)) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := C(Segment, ℂ)) (F := ℂ) I _
    exact hEval.comp (f := r) (x := (p,z)) hr
  have hm : AnalyticAt ℂ m (p,z) := hIntegrate.cexp
  let points := {q : U × ℂ × P9Pt | AnalyticAt ℂ G (cut q) ∧ AnalyticAt ℂ Y q ∧
      α q q.2.2 e ≠ 0 ∧ α q q.2.2 (Y q) = 0 ∧
        ∀ v, α q q.2.2 v = 0 → formDeriv (α q) q.2.2 (Y q) v = -(ν * γ q.1 q.2.2 v)}
  have ho (s : Segment) : (p,((s : ℝ) : ℂ),z) ∈ interior points := by
    have hc : ContinuousAt cut (p,((s : ℝ) : ℂ),z) := (hCut _).continuousAt
    have hCenter : ∀ᶠ q in 𝓝 (p,((s : ℝ) : ℂ),z), AnalyticAt ℂ G (cut q) :=
      hc.tendsto.eventually hγ.eventually_analyticAt
    have hDen : AnalyticAt ℂ (fun q => α q q.2.2 e) (p,((s : ℝ) : ℂ),z) :=
      ((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp (hα s)
    exact mem_interior_iff_mem_nhds.mpr
      (hCenter.and ((hY s).eventually_analyticAt.and
        ((hDen.continuousAt.eventually_ne (hPivot s)).and (hContact s))))
  have hPath := eventually_actualMoser_path_in_open p z Φ hΦ.continuousAt hΦ0 _ isOpen_interior ho
  refine ⟨Φ,m,hΦ,hΦ0,hJet,hIntegral,hm,?_⟩
  filter_upwards [hΦ.eventually_analyticAt,hV.eventually_analyticAt,hEquation.eventually_nhds,hPath,hR]
    with q hqΦ hqV hqEq hqPath hqR
  let clip := Set.projIcc (0 : ℝ) 1 zero_le_one
  let x := fun t => Φ q (clip t)
  let F := fun (t : ℝ) (w : P9Pt) => Y (q.1,(t : ℂ),w)
  let rate := fun t => r q (clip t)
  let J := fun t => fderiv ℂ (fun w => Φ (q.1,w) (clip t)) q.2
  have hp (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (q.1,(t : ℂ),x t) ∈ interior points := by
    have h := hqPath (clip t)
    have hClip : (clip t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht))
    change (q.1,((clip t : ℝ) : ℂ),x t) ∈ interior points at h
    rwa [hClip] at h
  have hDiff (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℂ (F t) (x t) :=
    ((interior_subset (hp t ht)).2.1.comp
      (f := fun w : P9Pt => (q.1,(t : ℂ),w)) (x := x t)
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt
  have hSliceP : AnalyticAt ℂ (fun w => Φ (q.1,w)) q.2 :=
    hqΦ.comp (f := fun w : P9Pt => (q.1,w)) (x := q.2) (analyticAt_const.prod analyticAt_id)
  have hSliceV : AnalyticAt ℂ (fun w => V (q.1,w)) q.2 :=
    hqV.comp (f := fun w : P9Pt => (q.1,w)) (x := q.2) (analyticAt_const.prod analyticAt_id)
  have hSliceEq : ∀ᶠ w in 𝓝 q.2, Φ (q.1,w) =
      ContinuousMap.const Segment w + moserPrimitiveFrom initial (V (q.1,w)) ∧
        ∀ t : Segment, V (q.1,w) t = F (t : ℝ) (Φ (q.1,w) t) :=
    ((continuousAt_const.prodMk continuousAt_id :
      ContinuousAt (fun w : P9Pt => (q.1,w)) q.2).tendsto.eventually hqEq)
  obtain ⟨hStart,hStartD,hVar⟩ := analyticMoserTrajectory_variation
    (fun w => Φ (q.1,w)) (fun w => V (q.1,w)) F initial q.2
    hSliceP.differentiableAt hSliceV.differentiableAt hSliceEq hDiff
  have hCont : Continuous rate := (r q).continuous.comp continuous_projIcc
  have hMult : m q = contactMoserMultiplier (initial : ℝ) rate (endpoint : ℝ) := by
    change Complex.exp ((∫ t in (0 : ℝ)..(endpoint : ℝ), rate t) -
      (∫ t in (0 : ℝ)..(initial : ℝ), rate t)) = _
    rw [intervalIntegral.integral_interval_sub_left (hCont.intervalIntegrable _ _)
      (hCont.intervalIntegrable _ _)]
    rfl
  have hRate (t : ℝ) (ht : t ∈ Set.Icc (initial : ℝ) (endpoint : ℝ)) :
      rate t = contactMoserRate (γ q.1) (θ (t : ℂ)) ν (F t) (x t) := by
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    have he := hqR (clip t)
    have hc : (clip t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht'))
    change rate t = contactMoserRate (γ q.1) (θ ((clip t : ℝ) : ℂ)) ν
      (F (clip t)) (x t) at he
    rwa [hc] at he
  have hExact : m q = contactMoserMultiplier (initial : ℝ)
      (fun t => contactMoserRate (γ q.1) (θ (t : ℂ)) ν (F t) (x t)) (endpoint : ℝ) := by
    rw [hMult]
    unfold contactMoserMultiplier
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    exact hRate
  refine ⟨hExact,Complex.exp_ne_zero _,?_⟩
  intro v
  let β := fun (t : ℝ) => generationMoserPathForm (γ q.1) (θ (t : ℂ)) (x t) (J t v)
  have hβ (t : ℝ) (ht : t ∈ Set.Icc (initial : ℝ) (endpoint : ℝ)) :
      HasDerivAt β (rate t * β t) t := by
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    have hInside := interior_subset (hp t ht')
    have hG : DifferentiableAt ℂ (γ q.1) (x t) :=
      (hInside.1.comp (f := fun w : P9Pt => (q.1,w)) (x := x t)
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hLocal : ∀ᶠ u in 𝓝 (x t), generationMoserPathForm (γ q.1) (θ (t : ℂ)) u (F t u) = 0 := by
      have hc : ContinuousAt (fun w : P9Pt => (q.1,(t : ℂ),w)) (x t) :=
        continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
      filter_upwards [hc.tendsto (isOpen_interior.mem_nhds (hp t ht'))] with w hw
      exact (interior_subset hw).2.2.2.1
    have h := contactMoserPullback_hasDerivAt (γ q.1) (fun s : ℝ => θ (s : ℂ)) ν F x J t v
      hG (hClock t) (hVar t ht').1 (hDiff t ht') ((hVar t ht').2 v)
      hLocal hInside.2.2.1 hInside.2.2.2.2
    rw [hRate t ht]
    exact h
  have hβ0 : β (initial : ℝ) = k5AlphaCLM q.2 v := by
    have hx : x (initial : ℝ) = q.2 := hStart
    have hJ : J (initial : ℝ) = ContinuousLinearMap.id ℂ P9Pt := hStartD
    change generationMoserPathForm (γ q.1) (θ ((initial : ℝ) : ℂ)) (x (initial : ℝ)) (J (initial : ℝ) v) = _
    rw [hx,hJ,hθ0]
    simp [generationMoserPathForm]
  have ht : (endpoint : ℝ) ∈ Set.Icc (initial : ℝ) (endpoint : ℝ) := ⟨hab,le_rfl⟩
  have h := (contactMoserMultiplier_from_derivative hab rate β hCont hβ).2 (endpoint : ℝ) ht
  rw [hβ0,← hMult] at h
  have hClip : clip (endpoint : ℝ) = endpoint := Set.projIcc_of_mem zero_le_one endpoint.2
  simpa only [β,x,J,hClip] using h

/-- The card `T_6_3_analytic_moser_trajectory_contact_multiplier`. -/
theorem S_6_3_analytic_moser_trajectory_contact_multiplier_v1
    (card_h1 : T_6_3_actual_moser_time_field_path_composition)
    (card_h2 : T_6_3_analytic_at_contact_moser_rate)
    (card_h3 : T_6_3_analytic_at_generation_flat_model_form)
    (card_h4 : T_6_3_analytic_moser_path_with_velocity)
    (card_h5 : T_6_3_analytic_moser_trajectory_variation)
    (card_h6 : T_6_3_contact_moser_multiplier_from_derivative)
    (card_h7 : T_6_3_contact_moser_pullback_has_deriv_at)
    (card_h8 : T_6_3_eventually_actual_moser_path_in_open)
    (card_h9 : T_holo_segment_lift) :
    T_6_3_analytic_moser_trajectory_contact_multiplier := by
  unfold T_6_3_analytic_moser_trajectory_contact_multiplier
  intro U x_3 x_4 x_5 γ θ ν Y p z initial endpoint ha hb hab hθ0 hθ hClock hγ hγ0 hY hY0 hYd hContact
  exact @analyticMoserTrajectory_contactMultiplier (fun _ => card_h1) card_h2 card_h3 (fun _ => card_h4) card_h5 card_h6 card_h7 card_h8 card_h9 U x_3 x_4 x_5 γ θ ν Y p z initial endpoint ha hb hab hθ0 hθ hClock hγ hγ0 hY hY0 hYd hContact

end ProjectiveTwistorEinsteinGerms.Cards
