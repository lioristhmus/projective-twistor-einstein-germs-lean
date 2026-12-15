module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_vertical_density_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_induced_isometry
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_vertical_density_evaluation_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Matrix Set Filter
open scoped Topology

private theorem metric_from_actual_map
    (hRecog : T_4_3_ray_comparison_induced_isometry)
    {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k)
    (hW : IsCartanGenerationWitness P a W) (hB : IsLaunchAnalyticNormalization P a W B)
    (p : GenerationParam k) (hp : p ∈ B.nearby) (ε : ℂ) (hε : ε ∈ Metric.closedBall (0 : ℂ) B.Tc)
    (g : MetricField) (hg : RayRecoversT (B.ray p ε) g) :
    g =ᶠ[𝓝 (0 : MPt)] ActualNonlinearMetricPullback.pullback
      (storedEval (B.Y p ε) true) (W.metric p ε) := by
  obtain ⟨hNear,_,_,hTcTb,_,_,_,_,hAt⟩ := hB
  have hεW : ε ∈ Metric.closedBall (0 : ℂ) W.Tb :=
    Metric.closedBall_subset_closedBall hTcTb.le hε
  obtain ⟨_,_,_,_,_,hWAt⟩ := hW
  obtain ⟨_,_,_,_,_,_,_,_,hWo,hWr,_,_⟩ := hWAt p (hNear.2.2 hp) ε hεW
  obtain ⟨_,_,_,_,_,_,_,_,hBo,hCmp,hBase,_,_,_,_⟩ := hAt p hp ε hε
  have hIso := hRecog (ε*a.label p) K5Chart inferInstance (B.ray p ε) hBo
    K5Chart inferInstance (W.ray p ε) hWo g (W.metric p ε) hg hWr (B.comparison p ε) hCmp
  filter_upwards [hIso.2.2.2,hBase,hBase.eventually_nhds] with x hgx hx hnx
  have hDer : ActualNonlinearMetricPullback.jacobian (RayHom.base (B.comparison p ε)) x =
      ActualNonlinearMetricPullback.jacobian (storedEval (B.Y p ε) true) x := by
    unfold ActualNonlinearMetricPullback.jacobian
    have hh : RayHom.base (B.comparison p ε) =ᶠ[𝓝 x] storedEval (B.Y p ε) true := hnx
    rw [hh.fderiv_eq]
  rw [← hgx]
  unfold ActualNonlinearMetricPullback.pullback
  rw [hDer,hx]

theorem S_h_5_an49_vertical_density_readout_v1_v1
    (hSym : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    (hChart : T_4_2_ray_atlas_chart)
    (hRecog : T_4_3_ray_comparison_induced_isometry) (hEval : T_h_5_vertical_density_evaluation_v1) :
    T_h_5_an49_vertical_density_readout_v1 := by
  intro k P a W B hW hB p hp ε hε Y S C g hC hg hgS
  have hgEq := metric_from_actual_map hRecog P a W B hW hB p hp ε hε g hgS
  have hFrame := hEval (ε*a.label p) C g hC hg
  obtain ⟨_,_,_,_,_,_,_,_,hAt⟩ := hB
  obtain ⟨_,_,_,_,_,_,_,hOpt,hS,_,_,_,_,_,_⟩ := hAt p hp ε hε
  change IsLaunchFreshStoredOptics P B.D Y S (W.metric p ε) at hOpt
  change IsRayObjectT (ε*a.label p) S at hS
  rcases S with ⟨U,O,φ,α,c,Q,G₀,H,I,Y₀,T₀⟩
  intro hOv hφ hα hQ
  have hAtl : IsHoloAtlas 5 U O φ := hS.1.1.1
  obtain ⟨Wc,hWc,hChartC⟩ := hC.1.2.2.1
  have hWCev : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ Wc := hWc
  have hData := hgEq.and (hQ.and (hWCev.and hFrame))
  obtain ⟨U₀,hSub,hU₀,h0⟩ := mem_nhds_iff.mp hData
  refine ⟨U₀,hU₀,h0,fun x hx => (hSub hx).1,?_⟩
  intro i j z hz
  obtain ⟨a,b,X,w,e,f,U₁,G,F,unit,si,sj,hGraph,hHit,_,hFund,
    hStart,hEnd,hCov,hUnit,hLabel,hOptical,hCauchy,hReadS,hReadT,_,_,_⟩ :=
      hOpt i j z (hOv i j hz)
  refine ⟨a,b,X,w,e,f,U₁,G,F,unit,si,sj,hHit,hGraph,hFund,hStart,hEnd,hUnit,hLabel,hOptical,hCauchy,hReadS,hReadT,?_⟩
  intro s hs hxs hi
  let x := X s
  let q := w s
  obtain ⟨j₀,hHol⟩ := hChartC a b (x,q) ⟨(hSub hxs).2.2.1,mem_univ q⟩
  have hHolI := (hChart (MPt × (ℂ × ℂ)) K5Chart 5 C.U C.O C.phi _ (x,q) i j₀
    hC.1.1 hHol hi).1
  have hIncl : Tendsto (fun y : MPt => (y,q)) (𝓝 x) (𝓝 (x,q)) :=
    continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  have hPointEv : (fun y => atlasCoord φ (C.Q y a b q) i) =ᶠ[𝓝 x]
      fun y => atlasCoord φ (Q y a b q) i := by
    filter_upwards [hU₀.mem_nhds hxs, hIncl.eventually hHolI.1] with y hy hCi
    have hSame : AtlasSame O φ (C.Q y a b q) (Q y a b q) := (hSub hy).2.1 a b q
    have hStd : AtlasSame O φ (C.Q y a b q) (i,atlasCoord φ (C.Q y a b q) i) :=
      ⟨hOv _ _ hCi,rfl⟩
    exact (hTrans hAtl (hSym hAtl hSame) hStd).2.symm
  have hKod (v : MPt) :
      skyKod C.phi C.alpha C.Q x v a b q i = skyKod φ α Q x v a b q i := by
    unfold skyKod
    rw [hα,hφ,hPointEv.eq_of_nhds,hPointEv.fderiv_eq]
  let M := generationAuxMetric Y (W.metric p ε) x
  have hM : M = (Y (.density false) x)^2 • g x := by
    change (Y (.density false) x)^2 • ActualNonlinearMetricPullback.pullback
      (storedEval Y true) (W.metric p ε) x = _
    rw [(hSub hxs).1]
  exact (hSub hxs).2.2.2.2.2.2 a b q i hi (Y (.density false) x) M (deriv X s)
    hM (fun v => (hCov s hs v).trans (hKod v).symm)

end ProjectiveTwistorEinsteinGerms.Cards
end
