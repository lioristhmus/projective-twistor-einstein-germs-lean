module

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

private def constantInSecondTime : MoserPath →L[ℂ] C(Segment, MoserPath) := by
  let L : MoserPath →ₗ[ℂ] C(Segment, MoserPath) :=
    { toFun := fun f => ⟨fun s => constantMoserPath (f s), constantMoserPath.continuous.comp f.continuous⟩
      map_add' := fun _ _ => by ext s t; rfl
      map_smul' := fun _ _ => by ext s t; rfl }
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := MoserPath)
    (F := C(Segment, MoserPath)) (σ := RingHom.id ℂ) L 1 (fun f => ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le (L f) (norm_nonneg f)).mpr
  intro s
  change ‖constantMoserPath (f s)‖ ≤ ‖f‖
  exact (ContinuousMap.norm_le (constantMoserPath (f s)) (norm_nonneg f)).mpr (fun _ => f.norm_coe_le_norm s)

private def diagonalMoserPath : C(Segment, MoserPath) →L[ℂ] MoserPath := by
  let L : C(Segment, MoserPath) →ₗ[ℂ] MoserPath :=
    { toFun := fun f => ⟨fun s => f s s, continuous_eval.comp (f.continuous.prodMk continuous_id)⟩
      map_add' := fun _ _ => by ext s; rfl
      map_smul' := fun _ _ => by ext s; rfl }
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := C(Segment, MoserPath))
    (F := MoserPath) (σ := RingHom.id ℂ) L 1 (fun f => ?_)
  rw [one_mul]
  exact (ContinuousMap.norm_le (L f) (norm_nonneg f)).mpr
    (fun s => ((f s).norm_coe_le_norm s).trans (f.norm_coe_le_norm s))

/-- Composition with the prescribed time-dependent field is holomorphic in
the original parameters and the trajectory near the stationary central
trajectory. The identity holds at every time in the compact segment. -/
private theorem actualMoserTimeField_pathComposition (lift : T_holo_segment_lift)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (Y : U × ℂ × P9Pt → P9Pt) (p₀ : U) (z₀ : P9Pt)
    (hY : ∀ t : Segment, AnalyticAt ℂ Y (p₀, ((t : ℝ) : ℂ), z₀)) :
    ∃ N : U × MoserPath → MoserPath,
      AnalyticAt ℂ N (p₀, ContinuousMap.const Segment z₀) ∧
      ∀ᶠ q in 𝓝 (p₀, ContinuousMap.const Segment z₀),
        ∀ t : Segment, N q t = Y (q.1, ((t : ℝ) : ℂ), q.2 t) := by
  let B := fun q : (U × P9Pt) × ℂ => Y (q.1.1,q.2,q.1.2)
  have hB (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : AnalyticAt ℂ B ((p₀,z₀),(s : ℂ)) :=
    (hY ⟨s,hs⟩).comp (f := fun q : (U × P9Pt) × ℂ => (q.1.1,q.2,q.1.2))
      (x := ((p₀,z₀),(s : ℂ)))
      ((analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_snd.prod (analyticAt_snd.comp analyticAt_fst)))
  obtain ⟨L,hL,hLe⟩ := lift (U × P9Pt) P9Pt B (p₀,z₀) hB
  let c := ContinuousMap.const Segment z₀
  let s₀ : Segment := ⟨0,le_rfl,zero_le_one⟩
  let A := fun q : U × MoserPath => L (q.1,q.2 s₀)
  let ev : MoserPath →L[ℂ] P9Pt := ContinuousMap.evalCLM ℂ s₀
  have heval : AnalyticAt ℂ (fun q : U × MoserPath => q.2 s₀) (p₀,c) := by
    have he (f : MoserPath) : ev f = f s₀ := rfl
    simpa only [Function.comp_def, he] using
      (ev.analyticAt c).comp (f := fun q : U × MoserPath => q.2) (x := (p₀,c)) analyticAt_snd
  have hA : AnalyticAt ℂ A (p₀,c) :=
    hL.comp (f := fun q : U × MoserPath => (q.1,q.2 s₀)) (x := (p₀,c))
      (analyticAt_fst.prod heval)
  obtain ⟨M,r,hr,hM,hMe⟩ :=
    AnalyticPathComposition.exists_path_composition_common_ball A p₀ c hA
  let enter := fun q : U × MoserPath => (q.1,constantInSecondTime q.2)
  have hConstPath : AnalyticAt ℂ (fun f : MoserPath => constantInSecondTime f) c :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := MoserPath) (F := C(Segment, MoserPath))
      constantInSecondTime c
  have hConst : AnalyticAt ℂ (fun q : U × MoserPath => constantInSecondTime q.2) (p₀,c) := by
    simpa only [Function.comp_def] using
      hConstPath.comp (f := fun q : U × MoserPath => q.2) (x := (p₀,c)) analyticAt_snd
  have henter : AnalyticAt ℂ enter (p₀,c) := analyticAt_fst.prod hConst
  have hcenter : enter (p₀,c) = (p₀,ContinuousMap.const Segment c) := by
    apply Prod.ext rfl
    ext s t
    rfl
  have hM' : AnalyticAt ℂ M (enter (p₀,c)) := hcenter.symm ▸ hM
  let N := fun q => diagonalMoserPath (M (enter q))
  have hDiagonal : AnalyticAt ℂ (fun f : C(Segment, MoserPath) => diagonalMoserPath f)
      (M (enter (p₀,c))) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := C(Segment, MoserPath)) (F := MoserPath)
      diagonalMoserPath _
  have hN : AnalyticAt ℂ N (p₀,c) :=
    hDiagonal.comp (f := fun q => M (enter q)) (x := (p₀,c))
      (hM'.comp (f := enter) (x := (p₀,c)) henter)
  have hEnterNear : ∀ᶠ q in 𝓝 (p₀,c),
      enter q ∈ Metric.ball (p₀,ContinuousMap.const Segment c) r :=
    henter.continuousAt (by rw [hcenter]; exact Metric.ball_mem_nhds _ hr)
  obtain ⟨ρ,hρ,hLρ⟩ := Metric.eventually_nhds_iff.mp hLe
  refine ⟨N,hN,?_⟩
  filter_upwards [hEnterNear, Metric.ball_mem_nhds (p₀,c) hρ] with q hq hq'
  intro s
  have hs : (q.1,q.2 s) ∈ Metric.ball (p₀,z₀) ρ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq' ⊢
    exact ⟨hq'.1, (ContinuousMap.dist_apply_le_dist s).trans_lt hq'.2⟩
  change M (enter q) s s = _
  rw [hMe _ hq s]
  change L (q.1,q.2 s) s = _
  exact hLρ hs s

/-- The card `T_6_3_actual_moser_time_field_path_composition`. -/
theorem S_6_3_actual_moser_time_field_path_composition_v1
    (card_h1 : T_holo_segment_lift) :
    T_6_3_actual_moser_time_field_path_composition := by
  unfold T_6_3_actual_moser_time_field_path_composition
  intro U x_3 x_4 Y p₀ z₀ hY
  exact @actualMoserTimeField_pathComposition card_h1 U x_3 x_4 Y p₀ z₀ hY

end ProjectiveTwistorEinsteinGerms.Cards
