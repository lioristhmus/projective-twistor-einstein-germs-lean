module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_object_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_frame_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ActualNonlinearMetricPullback Filter Set
open scoped Topology

private abbrev AngularPoint := ℂ × ℂ
private abbrev IncidencePoint := MPt × AngularPoint
private abbrev RayConnection := MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)
private abbrev RayVec := Fin 6 → ℂ
private abbrev RayMat := Matrix (Fin 6) (Fin 6) ℂ
private abbrev TangentMat := Matrix FixedTangent.Index FixedTangent.Index ℂ

private def pullbackIncidence (F : MPt → MPt) (p : IncidencePoint) : IncidencePoint := (F p.1,p.2)

private def pullbackIncidenceCLM (L : MPt →L[ℂ] MPt) : IncidencePoint →L[ℂ] IncidencePoint :=
  (L.comp (ContinuousLinearMap.fst ℂ MPt AngularPoint)).prod (ContinuousLinearMap.snd ℂ MPt AngularPoint)

private theorem pullbackIncidence_deriv {F : MPt → MPt} {p : IncidencePoint}
    (hF : DifferentiableAt ℂ F p.1) :
    HasFDerivAt (pullbackIncidence F) (pullbackIncidenceCLM (fderiv ℂ F p.1)) p :=
  (hF.hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd

private theorem rayJacobian_unit {F : MPt → MPt} (hF : AnalyticAt ℂ F 0)
    (hD : HasFDerivAt F (ContinuousLinearMap.id ℂ MPt) 0) :
    ∀ᶠ x in 𝓝 (0 : MPt), IsUnit (jacobian F x).det := by
  classical
  have h0 : jacobian F 0 = (1 : TangentMat) := by
    unfold jacobian
    rw [hD.fderiv]
    exact LinearMap.toMatrix'_id
  have hc : ContinuousAt (jacobian F) 0 :=
    continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => (jacobian_analytic F hF a b).continuousAt
  have hDet : Continuous (Matrix.det : TangentMat → ℂ) := continuous_id.matrix_det
  have hc' : ContinuousAt (fun y => (jacobian F y).det) 0 := hDet.continuousAt.comp hc
  exact (hc'.eventually_ne (show (jacobian F 0).det ≠ 0 by simp [h0])).mono
    fun _ hx => isUnit_iff_ne_zero.mpr hx

private theorem rayJacobian_bijective (F : MPt → MPt) (x : MPt) (hJ : IsUnit (jacobian F x).det) :
    Function.Bijective (fderiv ℂ F x) := by
  classical
  have hL (v : MPt) : (jacobian F x).mulVec v = fderiv ℂ F x v :=
    LinearMap.toMatrix'_mulVec _ _
  refine ⟨?_,?_⟩
  · intro u v h
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hJ)
    simpa only [hL] using h
  · intro v
    refine ⟨((jacobian F x)⁻¹).mulVec v, ?_⟩
    rw [← hL, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mulVec]

private theorem pullback_skyKod {ι : Type} {φ α}
    {Q : MPt → Bool → Bool → AngularPoint → ι × (Fin 5 → ℂ)}
    {F : MPt → MPt} {x : MPt} {a b : Bool} {z : AngularPoint} {j : ι}
    (hF : DifferentiableAt ℂ F x)
    (hq : DifferentiableAt ℂ (fun p : IncidencePoint => atlasCoord φ (Q p.1 a b p.2) j) (F x,z))
    (v : MPt) :
    skyKod φ α (fun y => Q (F y)) x v a b z j =
      skyKod φ α Q (F x) (fderiv ℂ F x v) a b z j := by
  have hp : DifferentiableAt ℂ (fun y : MPt => (y,z)) (F x) :=
    (hasFDerivAt_prodMk_left (F x) z).differentiableAt
  have hd : DifferentiableAt ℂ (fun y => atlasCoord φ (Q y a b z) j) (F x) :=
    hq.fun_comp' (F x) hp
  have hDeriv : fderiv ℂ (fun y => atlasCoord φ (Q (F y) a b z) j) x =
      (fderiv ℂ (fun y => atlasCoord φ (Q y a b z) j) (F x)).comp (fderiv ℂ F x) :=
    (hd.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  unfold skyKod
  rw [hDeriv]
  rfl

private theorem ray_sky_incidence_pullback {ι : Type} {U O φ α c}
    {Q : MPt → Bool → Bool → AngularPoint → ι × (Fin 5 → ℂ)}
    {F : MPt → MPt}
    (hChart : T_4_3_sky_coord_chart) (hS : IsSkyIncidence U O φ α c Q)
    (hF : AnalyticAt ℂ F 0) (hF0 : F 0 = 0)
    (hD : HasFDerivAt F (ContinuousLinearMap.id ℂ MPt) 0) :
    IsSkyIncidence U O φ α c (fun x => Q (F x)) := by
  have hFt : Tendsto F (𝓝 (0 : MPt)) (𝓝 0) := by
    simpa only [hF0] using hF.continuousAt.tendsto
  refine ⟨hS.1,hS.2.1,?_,?_⟩
  · obtain ⟨W,hW,hHol⟩ := hS.2.2.1
    have hWf : ∀ᶠ x in 𝓝 (0 : MPt), F x ∈ W :=
      hFt.eventually (show ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W from hW)
    refine ⟨{x | F x ∈ W ∧ AnalyticAt ℂ F x},hWf.and hF.eventually_analyticAt,?_⟩
    intro a b p hp
    obtain ⟨j,hj⟩ := hHol a b (F p.1,p.2) ⟨hp.1.1,mem_univ _⟩
    have hd := (pullbackIncidence_deriv (p := p) hp.1.2.differentiableAt).differentiableAt
    have hq : DifferentiableAt ℂ
        (fun s : IncidencePoint => atlasCoord φ (Q s.1 a b s.2) j) (F p.1,p.2) := hj.2
    exact ⟨j,hd.continuousAt.tendsto.eventually hj.1,hq.fun_comp' p hd⟩
  · have hOld := hFt.eventually (hS.2.2.2.and (hChart ι U O φ α c Q hS))
    filter_upwards [hOld,hF.eventually_analyticAt,rayJacobian_unit hF hD] with x hx hFx hDx
    have hBij := rayJacobian_bijective F x hDx
    have hKod a b z j (hj : AtlasInChart O (Q (F x) a b z) j) (v : MPt) :
        skyKod φ α (fun y => Q (F y)) x v a b z j =
          skyKod φ α Q (F x) (fderiv ℂ F x v) a b z j :=
      pullback_skyKod hFx.differentiableAt ((hx.2 a b z j hj).2.differentiableAt (by decide)) v
    refine ⟨hx.1.1,hx.1.2.1,hx.1.2.2.1,hx.1.2.2.2.1,?_,?_,?_⟩
    · intro v hv
      apply hBij.1
      rw [map_zero]
      apply hx.1.2.2.2.2.1
      intro a b z j hj
      rw [← hKod a b z j hj v]
      exact hv a b z j hj
    · intro s hs
      obtain ⟨v,hv⟩ := hx.1.2.2.2.2.2.1 s hs
      obtain ⟨u,hu⟩ := hBij.2 v
      exact ⟨u,fun a b z j hj => (hv a b z j hj).trans (by rw [hKod a b z j hj u,hu])⟩
    · intro a b z j hj y
      let q := fun p : IncidencePoint => atlasCoord φ (Q p.1 a b p.2) j
      obtain ⟨⟨v,w⟩,hvw⟩ := hx.1.2.2.2.2.2.2 a b z j hj y
      obtain ⟨u,hu⟩ := hBij.2 v
      refine ⟨(u,w),?_⟩
      have hd : DifferentiableAt ℂ q (F x,z) := (hx.2 a b z j hj).2.differentiableAt (by decide)
      change fderiv ℂ (q ∘ pullbackIncidence F) (x,z) (u,w) = y
      rw [(hd.hasFDerivAt.comp (x,z) (pullbackIncidence_deriv hFx.differentiableAt)).fderiv]
      change fderiv ℂ q (F x,z) (fderiv ℂ F x u,w) = y
      rw [hu]
      exact hvw

private theorem ray_frame_at_pullback {ι : Type} {O φ Q G H I Y T E A ιI ξ Hm} {F : MPt → MPt}
    {x : MPt} (hF : AnalyticAt ℂ F x)
    (hCharts : ∀ (a b : Bool) (z : AngularPoint) (i : ι), AtlasInChart O (Q (F x) a b z) i →
      DifferentiableAt ℂ (fun p : IncidencePoint => atlasCoord φ (Q p.1 a b p.2) i) (F x,z))
    (hR : IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm (F x)) :
    IsRayFrameAt O φ (fun y => Q (F y)) G H I Y T (fun y => E (F y))
      (rayPullbackConnection F A) (ιI ∘ F) (ξ ∘ F) (Hm ∘ F) x := by
  refine ⟨hR.1,hR.2.1.comp x hF.differentiableAt, fun l k =>
    ((hR.2.2.1 l k).comp x hF.differentiableAt).clm_comp hF.fderiv.differentiableAt,?_⟩
  intro a b z i hi
  obtain ⟨he,hed,hiEval,hxEval,hhEval,hdq⟩ := hR.2.2.2 a b z i hi
  have hProd := pullbackIncidence_deriv (p := (x,z)) hF.differentiableAt
  refine ⟨he,fun k => (hed k).fun_comp' (x,z) hProd.differentiableAt,hiEval,hxEval,hhEval,?_⟩
  intro v w hKer k
  let q := fun p : IncidencePoint => atlasCoord φ (Q p.1 a b p.2) i
  let e := fun p : IncidencePoint => E p.1 k a b p.2 i
  have hQ := (hCharts a b z i hi).hasFDerivAt.comp (x,z) hProd
  change fderiv ℂ (q ∘ pullbackIncidence F) (x,z) (v,w) = 0 at hKer
  rw [hQ.fderiv] at hKer
  change fderiv ℂ q (F x,z) (fderiv ℂ F x v,w) = 0 at hKer
  change fderiv ℂ (e ∘ pullbackIncidence F) (x,z) (v,w) = _
  rw [((hed k).hasFDerivAt.comp (x,z) hProd).fderiv]
  exact hdq (fderiv ℂ F x v) w hKer k

private theorem ray_regular_normal_pullback {Λ : ℂ} {F : MPt → MPt} {A : RayConnection}
    {ιI ξ : MPt → RayVec} {Hm : MPt → RayMat} {x : MPt}
    (hJ : IsUnit (jacobian F x).det)
    (hR : IsRegularNormalAt Λ A ιI ξ Hm (F x))
    (hθ : ∀ v, rayTheta (rayPullbackConnection F A) (ξ ∘ F) x v =
      rayTheta A ξ (F x) (fderiv ℂ F x v))
    (hK : ∀ v w, rayCurv (rayPullbackConnection F A) x v w =
      rayCurv A (F x) (fderiv ℂ F x v) (fderiv ℂ F x w)) :
    IsRegularNormalAt Λ (rayPullbackConnection F A) (ιI ∘ F) (ξ ∘ F) (Hm ∘ F) x := by
  let L := fderiv ℂ F x
  let J := jacobian F x
  have hJac (v : MPt) : J.mulVec v = L v := LinearMap.toMatrix'_mulVec _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro u v h
    rw [hθ,hθ] at h
    exact (rayJacobian_bijective F x hJ).1 (hR.1 h)
  · intro v
    simpa only [hθ,Function.comp_apply] using hR.2.1 (L v)
  · intro v w
    rw [hK]
    exact hR.2.2.1 (L v) (L w)
  · intro w u
    obtain ⟨M,hM,hTrace⟩ := hR.2.2.2 (L w) (L u)
    refine ⟨J⁻¹ * M * J, ?_, ?_⟩
    · intro v
      have hConj : J * (J⁻¹ * M * J) = M * J := by
        rw [← Matrix.mul_assoc J (J⁻¹ * M) J, Matrix.mul_nonsing_inv_cancel_left _ _ hJ]
      rw [hθ, ← hJac, Matrix.mulVec_mulVec, hConj, ← Matrix.mulVec_mulVec, hJac]
      simpa only [hK,hθ,Function.comp_apply] using hM (L v)
    · rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mul, hTrace]

/-- The chartwise frame is moved only in its base variable. Regular normality
uses derivative conjugacy of the middle curvature and invariance of its trace. -/
theorem S_4_3_ray_object_pullback_v1
    (hCov : T_4_3_ray_frame_pullback) (hChart : T_4_3_sky_coord_chart) :
    T_4_3_ray_object_pullback := by
  intro Λ ι S F hF hF0 hD hS
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  change IsRayObject Λ U O φ α c Q G H I Y T at hS
  let QF := fun x : MPt => Q (F x)
  have hFt : Tendsto F (𝓝 (0 : MPt)) (𝓝 0) := by
    simpa only [hF0] using hF.continuousAt.tendsto
  obtain ⟨hData,hNormal,hRul₁,hRul₂⟩ := hS
  have hInc : IsSkyIncidence U O φ α c Q := hData.1
  have happ := hChart ι U O φ α c Q hInc
  have hAppF := hFt.eventually happ
  have hDataF : IsRayData Λ U O φ α c QF G H I Y T := by
    obtain ⟨_,hG,hH,hI,hAffine,hII,hFiber,hCent,hTwist⟩ := hData
    exact ⟨ray_sky_incidence_pullback hChart hInc hF hF0 hD,
      hG,hH,hI,hAffine,hII,hFiber,(by simpa only [QF,hF0] using hCent),
      hFt.eventually hTwist⟩
  have hKod0 a b z i (hi : AtlasInChart O (Q 0 a b z) i) (v : MPt) :
      skyKod φ α QF 0 v a b z i = skyKod φ α Q 0 v a b z i := by
    have hq := (happ.self_of_nhds a b z i hi).2.differentiableAt (by decide)
    have hq' : DifferentiableAt ℂ (fun p : IncidencePoint => atlasCoord φ (Q p.1 a b p.2) i)
        (F 0,z) := by rwa [hF0]
    change skyKod φ α (fun x => Q (F x)) 0 v a b z i = _
    rw [pullback_skyKod hF.differentiableAt hq' v, hF0,hD.fderiv]
    rfl
  constructor
  · change IsRayObject Λ U O φ α c QF G H I Y T
    refine ⟨hDataF,?_,?_,?_⟩
    · obtain ⟨E,A,ιI,ξ,Hm,hRn,hMark⟩ := hNormal
      refine ⟨fun y => E (F y),rayPullbackConnection F A,ιI ∘ F,ξ ∘ F,Hm ∘ F,?_,?_⟩
      · filter_upwards [hFt.eventually hRn,hF.eventually_analyticAt,hAppF,rayJacobian_unit hF hD]
          with x hRx hFx hCx hJx
        have h := hCov F A ξ Hm x hFx hRx.1.2.2.1 hRx.1.2.1
        exact ⟨ray_frame_at_pullback hFx (fun a b z i hi => (hCx a b z i hi).2.differentiableAt
          (by decide)) hRx.1,ray_regular_normal_pullback hJx hRx.2 h.2.1 h.2.2.1⟩
      · have hR0 := hRn.self_of_nhds.1
        rw [← hF0] at hR0
        rw [← (hCov F A ξ Hm 0 hF hR0.2.2.1 hR0.2.1).2.2.2]
        have hJ : jacobian F 0 = 1 := by
          unfold jacobian
          rw [hD.fderiv]
          exact LinearMap.toMatrix'_id
        simpa only [pullback,hJ,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,hF0] using hMark
    · intro b z₂
      obtain ⟨π,hπ,h⟩ := hRul₁ b z₂
      refine ⟨π,hπ,?_⟩
      intro a z₁ j hj
      have hj' : AtlasInChart O (Q 0 a b (z₁,z₂)) j := by simpa only [QF,hF0] using hj
      obtain ⟨lam,hl⟩ := h a z₁ j hj'
      exact ⟨lam,fun v => (hKod0 a b (z₁,z₂) j hj' v).trans (hl v)⟩
    · intro a z₁
      obtain ⟨lam,hlam,h⟩ := hRul₂ a z₁
      refine ⟨lam,hlam,?_⟩
      intro b z₂ j hj
      have hj' : AtlasInChart O (Q 0 a b (z₁,z₂)) j := by simpa only [QF,hF0] using hj
      obtain ⟨π,hp⟩ := h b z₂ j hj'
      exact ⟨π,fun v => (hKod0 a b (z₁,z₂) j hj' v).trans (hp v)⟩
  · intro g hg
    change RayRecovers O φ Q G H I Y T g at hg
    change RayRecovers O φ QF G H I Y T (pullback F g)
    obtain ⟨E,A,ιI,ξ,Hm,hFrame,hg⟩ := hg
    refine ⟨fun y => E (F y),rayPullbackConnection F A,ιI ∘ F,ξ ∘ F,Hm ∘ F,?_,?_⟩
    · filter_upwards [hAppF,hFt.eventually hFrame,hF.eventually_analyticAt] with x hC hRx hFx
      exact ray_frame_at_pullback hFx
        (fun a b z i hi => (hC a b z i hi).2.differentiableAt (by decide)) hRx
    · filter_upwards [hFt.eventually hg,hFt.eventually hFrame,hF.eventually_analyticAt]
        with x hgx hRx hFx
      have h := (hCov F A ξ Hm x hFx hRx.2.2.1 hRx.2.1).2.2.2
      simpa only [pullback,hgx] using h

end ProjectiveTwistorEinsteinGerms.Cards
