module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_moser_path_with_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_time_field_path_composition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_segment_lift
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open AnalyticRadialLift Filter

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

private def parameterShear {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (L : E →L[ℂ] X) : (E × X) ≃L[ℂ] (E × X) where
  toFun v := (v.1, v.2 - L v.1)
  invFun v := (v.1, v.2 + L v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by
    apply Prod.ext
    · rfl
    · change u.2 + v.2 - L (u.1 + v.1) = (u.2 - L u.1) + (v.2 - L v.1)
      rw [map_add]
      abel
  map_smul' c v := by
    apply Prod.ext
    · rfl
    · change c • v.2 - L (c • v.1) = c • (v.2 - L v.1)
      rw [map_smul, smul_sub]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (L.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (L.continuous.comp continuous_fst))

private theorem analytic_fixedPoint_of_zero_stateDerivative
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (A : E × X → X) (q₀ : E) (x₀ : X) (hA : AnalyticAt ℂ A (q₀,x₀))
    (hFix : A (q₀,x₀) = x₀)
    (hD : HasFDerivAt (fun x => A (q₀,x)) (0 : X →L[ℂ] X) x₀) :
    ∃ f : E → X, AnalyticAt ℂ f q₀ ∧ f q₀ = x₀ ∧
      ∀ᶠ q in 𝓝 q₀, f q = A (q,f q) := by
  let B := fun v : E × X => (v.1, v.2 - A v)
  have hB : AnalyticAt ℂ B (q₀,x₀) := analyticAt_fst.prod (analyticAt_snd.fun_sub hA)
  let dA := fderiv ℂ A (q₀,x₀)
  let L := dA.comp (ContinuousLinearMap.inl ℂ E X)
  have hs : HasFDerivAt (fun x : X => (q₀,x)) (ContinuousLinearMap.inr ℂ E X) x₀ :=
    (hasFDerivAt_const q₀ x₀).prodMk (hasFDerivAt_id (𝕜 := ℂ) x₀)
  have hVert : dA.comp (ContinuousLinearMap.inr ℂ E X) = 0 :=
    (hA.differentiableAt.hasFDerivAt.comp x₀ hs).unique hD
  have hDA (v : E × X) : dA v = L v.1 := by
    have hv : dA (0,v.2) = 0 := congrArg (fun T : X →L[ℂ] X => T v.2) hVert
    calc
      dA v = dA ((v.1, 0) + (0,v.2)) := by simp
      _ = L v.1 := by rw [map_add, hv, add_zero]; rfl
  have hStrict : HasStrictFDerivAt B (parameterShear L).toContinuousLinearMap (q₀,x₀) := by
    have hRaw := (hasStrictFDerivAt_fst (p := (q₀,x₀))).prodMk
      (hasStrictFDerivAt_snd.sub hA.hasStrictFDerivAt)
    apply hRaw.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext
    · rfl
    · exact congrArg (fun w => v.2 - w) (hDA v)
  let e := hStrict.toOpenPartialHomeomorph B
  have hb : e (q₀,x₀) = (q₀,0) := by change (q₀,x₀ - A (q₀,x₀)) = _; rw [hFix, sub_self]
  have hsrc : (q₀,x₀) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hinv : AnalyticAt ℂ e.symm (q₀,0) := by
    rw [← hb]
    exact e.analyticAt_symm' hsrc hB hStrict.hasFDerivAt.fderiv
  let pull := fun q : E => e.symm (q,(0 : X))
  let f := fun q => (pull q).2
  have hpull : AnalyticAt ℂ pull q₀ :=
    hinv.comp (f := fun q : E => (q,0)) (x := q₀) (analyticAt_id.prod analyticAt_const)
  have hpull0 : pull q₀ = (q₀,x₀) := by
    change e.symm (q₀,(0 : X)) = (q₀,x₀)
    rw [← hb]
    exact e.left_inv hsrc
  have hfv : f q₀ = x₀ := congrArg Prod.snd hpull0
  have hRight := e.eventually_right_inverse' hsrc
  rw [hb] at hRight
  have hpair : ContinuousAt (fun q : E => (q,(0 : X))) q₀ :=
    continuousAt_id.prodMk continuousAt_const
  refine ⟨f, analyticAt_snd.comp hpull, hfv, ?_⟩
  filter_upwards [hpair.tendsto.eventually hRight] with q hq
  have hFirst : (pull q).1 = q := congrArg Prod.fst hq
  have hSecond : (pull q).2 - A (pull q) = 0 := congrArg Prod.snd hq
  have heq : pull q = (q, f q) := Prod.ext hFirst rfl
  exact sub_eq_zero.mp (by rw [heq] at hSecond; exact hSecond)

set_option maxHeartbeats 900000 in
/-- Construct the analytic family of trajectories on the entire segment
from the actual prescribed time-dependent field. A stationary trajectory
whose spatial field derivative is zero has the identity first jet in the
initial point, at every time of this same trajectory. -/
private theorem analyticMoserPath_with_velocity (actualMoserTimeField_pathComposition : T_holo_segment_lift → T_6_3_actual_moser_time_field_path_composition)
    (lift : T_holo_segment_lift) {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (Y : U × ℂ × P9Pt → P9Pt) (p₀ : U) (z₀ : P9Pt) (initial : Segment)
    (hY : ∀ t : Segment, AnalyticAt ℂ Y (p₀, ((t : ℝ) : ℂ), z₀))
    (hZero : ∀ t : Segment, Y (p₀, ((t : ℝ) : ℂ), z₀) = 0)
    (hJet : ∀ t : Segment,
      HasFDerivAt (fun w => Y (p₀, ((t : ℝ) : ℂ), w)) (0 : P9Pt →L[ℂ] P9Pt) z₀) :
    ∃ Φ V : U × P9Pt → MoserPath, AnalyticAt ℂ Φ (p₀,z₀) ∧
      Φ (p₀,z₀) = ContinuousMap.const Segment z₀ ∧
      AnalyticAt ℂ V (p₀,z₀) ∧
      (∀ᶠ q in 𝓝 (p₀,z₀),
        Φ q = ContinuousMap.const Segment q.2 + moserPrimitiveFrom initial (V q) ∧
        ∀ t : Segment, V q t = Y (q.1, ((t : ℝ) : ℂ), Φ q t)) ∧
      (∀ᶠ q in 𝓝 (p₀,z₀), ∀ t : Segment, Φ q t = q.2 +
        (∫ s in (initial : ℝ)..(t : ℝ),
          Y (q.1, ((Set.projIcc 0 1 zero_le_one s : ℝ) : ℂ),
            Φ q (Set.projIcc 0 1 zero_le_one s)))) ∧
      ∀ t : Segment, HasFDerivAt (fun w => Φ (p₀,w) t) (ContinuousLinearMap.id ℂ P9Pt) z₀ := by
  obtain ⟨N,hN,hNeq⟩ := actualMoserTimeField_pathComposition lift Y p₀ z₀ hY
  let c := ContinuousMap.const Segment z₀
  let P := moserPrimitiveFrom initial
  have hNc : N (p₀,c) = 0 := by
    apply ContinuousMap.ext
    intro s
    exact (hNeq.self_of_nhds s).trans (hZero s)
  have hNear : ∀ᶠ h in 𝓝 c, ∀ t : Segment, N (p₀,h) t = Y (p₀, ((t : ℝ) : ℂ), h t) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hNeq
  let state := fun h : MoserPath => N (p₀,h)
  have hState : AnalyticAt ℂ state c :=
    hN.comp (f := fun h : MoserPath => (p₀,h)) (x := c) (analyticAt_const.prod analyticAt_id)
  have hStateJet : HasFDerivAt state (0 : MoserPath →L[ℂ] MoserPath) c := by
    have hD := hState.differentiableAt.hasFDerivAt
    have he : fderiv ℂ state c = 0 := by
      apply ContinuousLinearMap.ext
      intro h
      apply ContinuousMap.ext
      intro s
      let ev : MoserPath →L[ℂ] P9Pt := ContinuousMap.evalCLM ℂ s
      have hev (f : MoserPath) : ev f = f s := rfl
      have hComp : HasFDerivAt (fun f : MoserPath => Y (p₀, ((s : ℝ) : ℂ), f s))
          (0 : MoserPath →L[ℂ] P9Pt) c := by
        simpa only [ContinuousLinearMap.zero_comp, Function.comp_def, hev] using
          (hJet s).comp c (ev.hasFDerivAt (x := c))
      have hComp' : HasFDerivAt (fun f => state f s) (0 : MoserPath →L[ℂ] P9Pt) c :=
        hComp.congr_of_eventuallyEq (hNear.mono (fun f hf => hf s))
      have hj := ((ev.hasFDerivAt).comp c hD).unique hComp'
      exact congrArg (fun T : MoserPath →L[ℂ] P9Pt => T h) hj
    rwa [he] at hD
  let A := fun v : (U × P9Pt) × MoserPath => constantMoserPath v.1.2 + P (N (v.1.1,v.2))
  have hNA : AnalyticAt ℂ (fun v : (U × P9Pt) × MoserPath => N (v.1.1,v.2)) ((p₀,z₀),c) :=
    hN.comp (f := fun v : (U × P9Pt) × MoserPath => (v.1.1,v.2)) (x := ((p₀,z₀),c))
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
  have hXA : AnalyticAt ℂ (fun v : (U × P9Pt) × MoserPath => constantMoserPath v.1.2) ((p₀,z₀),c) :=
    (constantMoserPath.analyticAt z₀).comp
      (f := fun v : (U × P9Pt) × MoserPath => v.1.2) (x := ((p₀,z₀),c))
      (analyticAt_snd.comp analyticAt_fst)
  have hA : AnalyticAt ℂ A ((p₀,z₀),c) := hXA.fun_add ((P.analyticAt _).comp hNA)
  have hAc : A ((p₀,z₀),c) = c := by
    change c + P (N (p₀,c)) = c
    rw [hNc,map_zero,add_zero]
  have hStateA : HasFDerivAt (fun h => A ((p₀,z₀),h)) (0 : MoserPath →L[ℂ] MoserPath) c := by
    change HasFDerivAt (fun h => c + P (state h)) (0 : MoserPath →L[ℂ] MoserPath) c
    have h := (hasFDerivAt_const c c).fun_add ((P.hasFDerivAt).comp c hStateJet)
    simpa only [ContinuousLinearMap.comp_zero, add_zero, Function.comp_def] using h
  obtain ⟨Φ,hΦ,hΦc,hΦeq⟩ := analytic_fixedPoint_of_zero_stateDerivative A (p₀,z₀) c hA hAc hStateA
  have hParam : AnalyticAt ℂ (fun w => Φ (p₀,w)) z₀ :=
    hΦ.comp (f := fun w => (p₀,w)) (x := z₀) (analyticAt_const.prod analyticAt_id)
  have hCompose : HasFDerivAt (fun w => P (N (p₀,Φ (p₀,w)))) (0 : P9Pt →L[ℂ] MoserPath) z₀ := by
    have hh : HasFDerivAt state (0 : MoserPath →L[ℂ] MoserPath) (Φ (p₀,z₀)) := by
      rw [hΦc]
      exact hStateJet
    have h := (P.hasFDerivAt).comp z₀ (hh.comp z₀ hParam.differentiableAt.hasFDerivAt)
    simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, Function.comp_def] using h
  have hΦD : HasFDerivAt (fun w => Φ (p₀,w)) constantMoserPath z₀ := by
    have h := constantMoserPath.hasFDerivAt.fun_add hCompose
    rw [add_zero] at h
    apply h.congr_of_eventuallyEq
    have hc : ContinuousAt (fun w : P9Pt => (p₀,w)) z₀ := continuousAt_const.prodMk continuousAt_id
    exact (hc.tendsto.eventually hΦeq).mono fun _ hw => hw
  have hActual : ∀ᶠ q in 𝓝 (p₀,z₀), ∀ t : Segment,
      N (q.1,Φ q) t = Y (q.1, ((t : ℝ) : ℂ), Φ q t) := by
    have ht := (continuous_fst.continuousAt.prodMk hΦ.continuousAt).tendsto
    rw [hΦc] at ht
    exact ht.eventually hNeq
  let V := fun q => N (q.1,Φ q)
  have hV : AnalyticAt ℂ V (p₀,z₀) := by
    have hN' : AnalyticAt ℂ N (p₀,Φ (p₀,z₀)) := by rw [hΦc]; exact hN
    exact hN'.comp (f := fun q => (q.1,Φ q)) (x := (p₀,z₀)) (analyticAt_fst.prod hΦ)
  refine ⟨Φ,V,hΦ,hΦc,hV,?_,?_,?_⟩
  · exact hΦeq.and hActual
  · filter_upwards [hΦeq,hActual] with q hq heq
    intro t
    have he (s : ℝ) : N (q.1,Φ q) (Set.projIcc 0 1 zero_le_one s) =
        Y (q.1, ((Set.projIcc 0 1 zero_le_one s : ℝ) : ℂ), Φ q (Set.projIcc 0 1 zero_le_one s)) :=
      heq (Set.projIcc 0 1 zero_le_one s)
    have hcont : Continuous (fun s : ℝ => N (q.1,Φ q) (Set.projIcc 0 1 zero_le_one s)) :=
      (N (q.1,Φ q)).continuous.comp continuous_projIcc
    have h := congrArg (fun w : MoserPath => w t) hq
    change Φ q t = q.2 + ((∫ s in (0 : ℝ)..(t : ℝ),
        N (q.1,Φ q) (Set.projIcc 0 1 zero_le_one s)) -
      (∫ s in (0 : ℝ)..(initial : ℝ), N (q.1,Φ q) (Set.projIcc 0 1 zero_le_one s))) at h
    rw [intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)] at h
    simpa only [he] using h
  · intro t
    let ev : MoserPath →L[ℂ] P9Pt := ContinuousMap.evalCLM ℂ t
    have h := ev.hasFDerivAt.comp z₀ hΦD
    have he : ev.comp constantMoserPath = ContinuousLinearMap.id ℂ P9Pt :=
      ContinuousLinearMap.ext (fun _ => rfl)
    have hev (f : MoserPath) : ev f = f t := rfl
    simpa only [he, Function.comp_def, hev] using h

/-- The card `T_6_3_analytic_moser_path_with_velocity`. -/
theorem S_6_3_analytic_moser_path_with_velocity_v1
    (card_h1 : T_6_3_actual_moser_time_field_path_composition)
    (card_h2 : T_holo_segment_lift) :
    T_6_3_analytic_moser_path_with_velocity := by
  unfold T_6_3_analytic_moser_path_with_velocity
  intro U x_3 x_4 x_5 Y p₀ z₀ initial hY hZero hJet
  exact @analyticMoserPath_with_velocity (fun _ => card_h1) card_h2 U x_3 x_4 x_5 Y p₀ z₀ initial hY hZero hJet

end ProjectiveTwistorEinsteinGerms.Cards
