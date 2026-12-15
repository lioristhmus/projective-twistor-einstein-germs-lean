module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_stored_joint_launch_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_k5_alpha_fderiv_jet1_comp
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology

private theorem sjComponent {k : ℕ} {B : AnalyticGenerationNormalization k}
    (hBuf : HasCommonSkyBuffer B.D) (i : K5Chart)
    (f : GenerationParam k → ℂ → MPt × K5Dir → ℂ)
    (hAn : componentAnalyticOn (E := MPt × K5Dir) B.nearby B.Tc (B.D.parent (.graph i)) f ∨
      ∃ j : Fin 2, componentAnalyticOn (E := MPt × K5Dir) B.nearby B.Tc (B.D.parent (.graphDirectionInverse i j)) f)
    (s : H1StoredSkyBaseV1 k × K5Dir)
    (hp : s.1.1.1 ∈ B.nearby) (hε : s.1.1.2 ∈ closedBall 0 B.Tc)
    (hx : s.1.2 ∈ ball 0 B.D.pointRadius) (hq : s.2 ∈ ball 0 B.D.directionRadius) :
    AnalyticAt ℂ (fun z : H1StoredSkyBaseV1 k × K5Dir => f z.1.1.1 z.1.1.2 (z.1.2,z.2)) s := by
  let lift (z : H1StoredSkyBaseV1 k × K5Dir) :
      GenerationParam k × ℂ × (MPt × K5Dir) := (z.1.1.1,z.1.1.2,(z.1.2,z.2))
  have hLift : AnalyticAt ℂ lift s :=
    (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).prod
      ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)).prod
        ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
  obtain ⟨_,_,_,_,_,_,_,hCore,margin,_,hPar⟩ := hBuf
  have hb := (hCore s.1.2 hx).2.2 i s.2 (by simpa only [mem_ball, dist_zero_right] using hq)
  rcases hAn with ha | ⟨j,ha⟩
  · exact (ha (lift s) ⟨hp,hε,(hPar (.graph i)).2.2.1 hb.1⟩).comp hLift
  · exact (ha (lift s) ⟨hp,hε,(hPar (.graphDirectionInverse i j)).2.2.1 (hb.2.2 j)⟩).comp hLift

private theorem sjCenter {D : GenerationDomains} {P : GenerationPresentation}
    {Y : StoredRayTuple ℂ} {physical S : RayTuple K5Chart}
    (hBuf : HasCommonSkyBuffer D)
    (hLaunch : IsLaunchChartNormalization P D Y physical S)
    (hCenter : IsActualCentralStorage D Y S) (hZero : CentralDirectionStorage Y)
    (i : K5Chart)
    (hAn : AnalyticOnNhd ℂ (fun q : K5Dir =>
      ![(generationLaunchLabel Y i 0 q).1,(generationLaunchLabel Y i 0 q).2])
      (ball 0 D.directionRadius)) :
    ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      (![ (generationLaunchLabel Y i 0 q).1, (generationLaunchLabel Y i 0 q).2 ] : K5Dir) = q := by
  rcases physical with ⟨U₀,O₀,φ₀,α₀,c₀,Q₀,G₀,H₀,I₀,Y₀,T₀⟩
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Ys,Ts⟩
  let A (q : K5Dir) : K5Dir := ![(generationLaunchLabel Y i 0 q).1,(generationLaunchLabel Y i 0 q).2]
  have hA₀ : A 0 = 0 := by
    funext j
    fin_cases j <;> simp [A, generationLaunchLabel, hZero i 0, hZero i 1]
  have hRad : 0 < D.directionRadius := lt_trans zero_lt_one hBuf.2.1
  have h0 : (0 : K5Dir) ∈ ball 0 D.directionRadius := mem_ball_self hRad
  have hSeed : A =ᶠ[𝓝 (0 : K5Dir)] id := by
    have hAVis : ∀ᶠ q in 𝓝 (0 : K5Dir), A q ∈ ball 0 D.directionRadius := by
      have ha : ContinuousAt A (0 : K5Dir) := (hAn 0 h0).continuousAt
      exact ha.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [hA₀]))
    filter_upwards [isOpen_ball.mem_nhds h0,hAVis] with q hq hAq
    have hqn : ‖q‖ < D.directionRadius := by simpa only [mem_ball, dist_zero_right] using hq
    have hAqn : ‖A q‖ < D.directionRadius := by simpa only [mem_ball, dist_zero_right] using hAq
    have hL := (hLaunch.2.2 0 (mem_ball_self hBuf.1)).2.2.2.2 i q hqn
    have hC := hCenter.2.2.2.2.1 i (A q) hAqn
    have hCoord : atlasCoord φ (Q 0 i.2 i.1 (A q 0,A q 1)) i =
        k5Jet1 (fun q' => Y (.graph i) (0,q')) q := hL.2.1.2.trans hL.2.2.2.2.2.2
    have he := hC.2.symm.trans hCoord
    funext j
    fin_cases j
    · exact congrFun he 2
    · exact congrFun he 4
  have hEq := hAn.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_id : AnalyticOnNhd ℂ (id : K5Dir → K5Dir) (ball 0 D.directionRadius))
    (convex_ball (0 : K5Dir) D.directionRadius).isPreconnected h0 hSeed
  exact fun q hq => hEq (by simpa only [mem_ball, dist_zero_right] using hq)

private theorem sjDerivSlice {k : ℕ} (G : H1StoredSkyBaseV1 k × K5Dir → ℂ)
    (s : H1StoredSkyBaseV1 k × K5Dir) (h : DifferentiableAt ℂ G s) (v : MPt) :
    fderiv ℂ (fun x : MPt => G ((s.1.1,x),s.2)) s.1.2 v = fderiv ℂ G s (((0,v),0)) := by
  let L₁ : MPt →L[ℂ] H1StoredSkyBaseV1 k :=
    (0 : MPt →L[ℂ] GenerationParam k × ℂ).prod (ContinuousLinearMap.id ℂ MPt)
  let L : MPt →L[ℂ] H1StoredSkyBaseV1 k × K5Dir := L₁.prod 0
  have h₁ : HasFDerivAt (fun x : MPt => (s.1.1,x)) L₁ s.1.2 :=
    (hasFDerivAt_const s.1.1 s.1.2).prodMk (hasFDerivAt_id s.1.2)
  have h₂ : HasFDerivAt (fun x : MPt => ((s.1.1,x),s.2)) L s.1.2 :=
    h₁.prodMk (hasFDerivAt_const s.2 s.1.2)
  exact congrArg (fun D : MPt →L[ℂ] ℂ => D v) (h.hasFDerivAt.comp s.1.2 h₂).fderiv

theorem S_h_1_stored_joint_launch_sky_v1_v1
    (hInverse : T_6_2_compact_parameter_inverse) (hJet : T_6_3_to5_k5_alpha_fderiv_jet1_comp) :
    T_h_1_stored_joint_launch_sky_v1 := by
  intro k P a W B hInp hB i S Core Dom A G H
  have hBuf := hB.2.1
  have hTc := hB.2.2.1
  have hStored := hB.2.2.2.2.2.1
  have hFiber := hB.2.2.2.2.2.2.2.2
  have hA s (hp : s.1.1.1 ∈ B.nearby) (hε : s.1.1.2 ∈ closedBall 0 B.Tc)
      (hx : s.1.2 ∈ ball 0 B.D.pointRadius) (hq : s.2 ∈ ball 0 B.D.directionRadius) :
      AnalyticAt ℂ A s := by
    have hc j : AnalyticAt ℂ
        (fun t : S => B.Y t.1.1.1 t.1.1.2 (.graphDirectionInverse i j) (t.1.2,t.2)) s :=
      sjComponent hBuf i (fun p ε => B.Y p ε (.graphDirectionInverse i j))
        (Or.inr ⟨j,hStored (.graphDirectionInverse i j)⟩) s hp hε hx hq
    refine AnalyticAt.pi fun j => ?_
    fin_cases j
    · exact (hc 0).neg
    · exact (hc 1).neg
  have hAdom : AnalyticOnNhd ℂ A Dom := fun s hs =>
    hA s hs.1.1.1 (ball_subset_closedBall hs.1.1.2) hs.1.2 hs.2
  have hGdom : AnalyticOnNhd ℂ G Dom := fun s hs =>
    sjComponent hBuf i (fun p ε => B.Y p ε (.graph i)) (Or.inl (hStored (.graph i))) s
      hs.1.1.1 (ball_subset_closedBall hs.1.1.2) hs.1.2 hs.2
  have hCenter p (hp : p ∈ B.nearby) ε (hε : ε ∈ closedBall (0 : ℂ) B.Tc) :
      ∀ q : K5Dir, ‖q‖ < B.D.directionRadius → A (((p,ε),0),q) = q := by
    obtain ⟨_,_,hL,_,_,_,hC,_,_,_,_,hZ,_,_,_⟩ := hFiber p hp ε hε
    refine sjCenter hBuf hL hC hZ i ?_
    intro q hq
    have hSlice : AnalyticAt ℂ (fun w : K5Dir => (((p,ε),(0 : MPt)),w)) q :=
      analyticAt_const.prod analyticAt_id
    exact (hA (((p,ε),0),q) hp hε (mem_ball_self hBuf.1) hq).comp_of_eq hSlice rfl
  refine ⟨hCenter,?_⟩
  have hCoreCompact : IsCompact Core :=
    (((hInp.2.1).prod (isCompact_closedBall (0 : ℂ) 1)).prod isCompact_singleton).prod
      (isCompact_closedBall (0 : K5Dir) 1)
  have hDomOpen : IsOpen Dom :=
    (((hB.1.1).prod isOpen_ball).prod isOpen_ball).prod isOpen_ball
  have hCoreDom : Core ⊆ Dom := by
    intro s hs
    have he : s.1.2 = 0 := hs.1.2
    refine ⟨⟨⟨hB.1.2.1 hs.1.1.1, ?_⟩, ?_⟩, ?_⟩
    · exact closedBall_subset_ball hTc hs.1.1.2
    · rw [he]
      exact mem_ball_self hBuf.1
    · exact closedBall_subset_ball hBuf.2.1 hs.2
  have hHcore : ∀ s ∈ Core, H s = s := by
    intro s hs
    refine Prod.ext ?_ ?_
    · rfl
    change A s = s.2
    have he : s.1.2 = 0 := hs.1.2
    rcases s with ⟨⟨⟨p,ε⟩,x⟩,q⟩
    change x = 0 at he
    subst x
    exact hCenter p (hB.1.2.1 hs.1.1.1) ε (ball_subset_closedBall (hCoreDom hs).1.1.2) q
      (by simpa only [mem_ball,dist_zero_right] using (hCoreDom hs).2)
  have hInvD s (hs : s ∈ Core) : ∃ L : K5Dir ≃L[ℂ] K5Dir,
      HasFDerivAt (fun q => A (s.1,q)) (L : K5Dir →L[ℂ] K5Dir) s.2 := by
    refine ⟨ContinuousLinearEquiv.refl ℂ K5Dir,?_⟩
    have he : s.1.2 = 0 := hs.1.2
    rcases s with ⟨⟨⟨p,ε⟩,x⟩,q⟩
    change x = 0 at he
    subst x
    have hn := isOpen_ball.mem_nhds (hCoreDom hs).2
    have hh : (fun w => A (((p,ε),0),w)) =ᶠ[𝓝 q] id := by
      exact Filter.Eventually.mono hn fun w hw =>
        hCenter p (hCoreDom hs).1.1.1 ε (ball_subset_closedBall (hCoreDom hs).1.1.2) w
          (by simpa only [mem_ball,dist_zero_right] using hw)
    exact (hasFDerivAt_id q).congr_of_eventuallyEq hh
  obtain ⟨U₀,V₀,J,hUo,hUCore,hVo,hVImage,hMaps,hLeft,hRight,hJ⟩ := hInverse A Core hCoreCompact
    (fun s hs t ht he => (hHcore s hs).symm.trans (he.trans (hHcore t ht)))
    (fun s hs => hAdom s (hCoreDom hs)) hInvD
  let L (s : S) := (s.1,J s)
  have hL0 : ∀ s ∈ Core, L s = s := by
    intro s hs
    refine Prod.ext ?_ ?_
    · rfl
    have he : J (H s) = s.2 := hLeft s (hUCore hs)
    rw [hHcore s hs] at he
    exact he
  let V := V₀ ∩ (L ⁻¹' Dom) ∩ Dom
  let U := Dom ∩ (H ⁻¹' V) ∩ U₀
  have hVo' : IsOpen V :=
    ((continuous_fst.continuousOn.prodMk hJ.continuousOn).isOpen_inter_preimage hVo hDomOpen).inter hDomOpen
  have hUo' : IsOpen U :=
    ((continuous_fst.continuousOn.prodMk hAdom.continuousOn).isOpen_inter_preimage hDomOpen hVo').inter hUo
  have hCV : Core ⊆ V := fun s hs => ⟨⟨hVImage ⟨s,hs,hHcore s hs⟩,
    by change L s ∈ Dom; rw [hL0 s hs]; exact hCoreDom hs⟩,hCoreDom hs⟩
  have hCU : Core ⊆ U := fun s hs => ⟨⟨hCoreDom hs,
    by change H s ∈ V; rw [hHcore s hs]; exact hCV hs⟩,hUCore hs⟩
  have hJ' : AnalyticOnNhd ℂ J V := hJ.mono fun s hs => hs.1.1
  have hLmap : MapsTo L V U := by
    intro s hs
    have he : H (L s) = s := by
      refine Prod.ext ?_ (hRight s hs.1.1)
      rfl
    exact ⟨⟨hs.1.2,by change H (L s) ∈ V; rwa [he]⟩,hMaps hs.1.1⟩
  refine ⟨U,V,J,hUo',hVo',hCU,hCV,fun _ hs => hs.1.1,fun _ hs => hs.2,fun _ hs => hs.1.2,
    hLmap,fun s hs => hLeft s hs.2,fun s hs => hRight s hs.1.1,hJ',?_,?_⟩
  · intro s hs
    let t := s.1.1
    let ψ (x : MPt) : K5Dir := J ((t,x),s.2)
    let q := J s
    have hSlice : AnalyticAt ℂ (fun x : MPt => ((t,x),s.2)) s.1.2 :=
      (analyticAt_const.prod analyticAt_id).prod analyticAt_const
    have hψ : AnalyticAt ℂ ψ s.1.2 := (hJ' s hs).comp_of_eq hSlice rfl
    have hEv : ∀ᶠ x : MPt in 𝓝 s.1.2, ((t,x),s.2) ∈ V :=
      hSlice.continuousAt.preimage_mem_nhds (hVo'.mem_nhds hs)
    have fb := hFiber t.1 (hLmap hs).1.1.1.1.1 t.2 (ball_subset_closedBall (hLmap hs).1.1.1.1.2)
    have hLaunch := fb.2.2.1
    have hGeom := fb.2.2.2.2.1
    generalize hr : B.ray s.1.1.1 s.1.1.2 = R at hLaunch hGeom ⊢
    generalize hp : W.ray t.1 t.2 = R₀ at hLaunch
    rcases R₀ with ⟨U₀,O₀,φ₀,α₀,c₀,Q₀,G₀,H₀,I₀,Y₀,T₀⟩
    rcases R with ⟨Uᵣ,Oᵣ,φ,α,c,Q,Rg,Rh,Ri,Ry,Rt⟩
    have hCoord (x : MPt) (hx : ((t,x),s.2) ∈ V) :
        AtlasInChart Oᵣ (Q x i.2 i.1 (s.2 0,s.2 1)) i ∧
          atlasCoord φ (Q x i.2 i.1 (s.2 0,s.2 1)) i =
            k5Jet1 (fun q => G ((t,x),q)) (ψ x) := by
      have hc := hLmap hx
      have hx' : x ∈ ball (0 : MPt) B.D.pointRadius := hc.1.1.1.2
      have hq : ‖ψ x‖ < B.D.directionRadius := by
        simpa only [mem_ball, dist_zero_right] using hc.1.1.2
      have hL := (hLaunch.2.2 x hx').2.2.2.2 i (ψ x) hq
      have hEq := hRight ((t,x),s.2) hx.1.1
      have hLabel : generationLaunchLabel (B.Y t.1 t.2) i x (ψ x) = (s.2 0,s.2 1) :=
        Prod.ext (congrFun hEq 0) (congrFun hEq 1)
      have hl := hL.2.1
      change AtlasSame Oᵣ φ (Q x i.2 i.1 (generationLaunchLabel _ i x (ψ x))) _ at hl
      rw [hLabel] at hl
      exact ⟨hl.1,hl.2.trans hL.2.2.2.2.2.2⟩
    have hc := hCoord s.1.2 hs
    have hAt : (s.1,q) ∈ Dom := (hLmap hs).1.1
    have hf : AnalyticAt ℂ
        (fun xq : MPt × K5Dir => G ((t,xq.1),xq.2)) (s.1.2,q) :=
      (hGdom (s.1,q) hAt).comp_of_eq
        ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd) rfl
    let z := atlasCoord φ (Q s.1.2 i.2 i.1 (s.2 0,s.2 1)) i
    have hz : z ∈ Uᵣ i := by
      let p := Q s.1.2 i.2 i.1 (s.2 0,s.2 1)
      have hAtl := hGeom.2.2.2.2.2.2.2.1
      exact (hAtl.2.1 i p.1).2 (hAtl.2.2.2.2.1 p.1 i hc.1)
    have hα := hLaunch.1 i z hz
    have hEq : (fun x => atlasCoord φ (Q x i.2 i.1 (s.2 0,s.2 1)) i) =ᶠ[𝓝 s.1.2]
        (fun x => k5Jet1 (fun q => G ((t,x),q)) (ψ x)) :=
      Filter.Eventually.mono hEv fun x hx => (hCoord x hx).2
    refine ⟨hc.1,hc.2,?_⟩
    intro v
    change α i z (fderiv ℂ (fun x => atlasCoord φ (Q x i.2 i.1 (s.2 0,s.2 1)) i) s.1.2 v) = _
    have hzEq : z = k5Jet1 (fun q => G ((t,s.1.2),q)) (ψ s.1.2) := hc.2
    rw [hα,hzEq,hEq.fderiv_eq]
    exact (hJet hf hψ.differentiableAt v).trans (sjDerivSlice G (s.1,q) (hGdom _ hAt).differentiableAt v)
  · intro v s hs
    have hAn : AnalyticAt ℂ L s := analyticAt_fst.prod (hJ' s hs)
    have hf := (hGdom.fderiv (L s) (hLmap hs).1.1).comp hAn
    exact ((ContinuousLinearMap.apply ℂ ℂ ((((0 : GenerationParam k × ℂ),v),0) : S)).analyticAt _).comp hf

end ProjectiveTwistorEinsteinGerms.Cards

end
