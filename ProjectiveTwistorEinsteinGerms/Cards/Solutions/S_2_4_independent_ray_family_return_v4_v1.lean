module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_independent_ray_family_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_independent_ray_family_registration_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_marked_isometry_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_family_uniform_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_mark_isometry_lifts_ray_comparison

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology


open ActualNonlinearMetricPullback ActualMetricCovariantSlotCommutator
open ActualFullRiemannJets ActualPointMarkedScalarProjection
set_option maxHeartbeats 1200000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ}

private theorem inverse (p : GenerationParam k) (g : R4Base k → MPt)
    (ha : AnalyticAt ℂ g (p,0))
    (h : ∀ᶠ q in 𝓝 p, g (q,0) = 0 ∧
      HasFDerivAt (fun x => g (q,x)) (ContinuousLinearMap.id ℂ MPt) 0) :
    ∃ r : R4Base k → MPt, AnalyticAt ℂ r (p,0) ∧
      (∀ᶠ t : R4Base k in 𝓝 (p,0), g (t.1,r t) = t.2 ∧ r (t.1,g t) = t.2) ∧
      ∀ᶠ q in 𝓝 p, r (q,0) = 0 ∧ AnalyticAt ℂ (fun x => r (q,x)) 0 ∧
        (fun x => g (q,r (q,x))) =ᶠ[𝓝 (0 : MPt)] (fun x => x) := by
  let o : R4Base k := (p,0)
  let D := fderiv ℂ g o
  have hori : HasFDerivAt (fun q => g (q,0)) (0 : GenerationParam k →L[ℂ] MPt) p :=
    (hasFDerivAt_const (𝕜 := ℂ) (0 : MPt) p).congr_of_eventuallyEq (h.mono fun _ hh => hh.1)
  have e : D = ContinuousLinearMap.snd ℂ (GenerationParam k) MPt := by
    have hL := (ha.differentiableAt.hasFDerivAt.comp p
      (f := fun q : GenerationParam k => (q,(0 : MPt))) (hasFDerivAt_prodMk_left p 0)).unique hori
    have hR := (ha.differentiableAt.hasFDerivAt.comp 0
      (f := fun x : MPt => (p,x)) (hasFDerivAt_prodMk_right p 0)).unique h.self_of_nhds.2
    apply ContinuousLinearMap.ext
    rintro ⟨a,b⟩
    have e1 : D (a,0) = 0 :=
      congrArg (fun H : GenerationParam k →L[ℂ] MPt => H a) hL
    have e2 : D (0,b) = b := congrArg (fun H : MPt →L[ℂ] MPt => H b) hR
    change D (a,b) = b
    calc
      D (a,b) = D ((a,0) + (0,b)) := by simp
      _ = b := by rw [map_add,e1,e2,zero_add]
  let A (t : R4Base k) := (t.1,g t)
  have aa : AnalyticAt ℂ A o := analyticAt_fst.prod ha
  let E := ContinuousLinearEquiv.refl ℂ (R4Base k)
  have hd : HasFDerivAt A E.toContinuousLinearMap o := by
    have et : E.toContinuousLinearMap = (ContinuousLinearMap.fst ℂ (GenerationParam k) MPt).prod D :=
      by rw [e]; exact ContinuousLinearMap.ext fun _ => rfl
    rw [et]
    exact hasFDerivAt_fst.prodMk ha.differentiableAt.hasFDerivAt
  have sd : HasStrictFDerivAt A E.toContinuousLinearMap o :=
    hd.fderiv ▸ aa.hasStrictFDerivAt
  let u := sd.toOpenPartialHomeomorph A
  have h0 : o ∈ u.source := sd.mem_toOpenPartialHomeomorph_source
  have hg : AnalyticAt ℂ u.symm (A o) := u.analyticAt_symm' h0 aa hd.fderiv
  have hzero : A o = o := Prod.ext rfl h.self_of_nhds.1
  have ht : o ∈ u.target := hzero ▸ (show A o ∈ u.target from u.map_source h0)
  rw [hzero] at hg
  let r (t : R4Base k) := (u.symm t).2
  have hr : AnalyticAt ℂ r o := analyticAt_snd.comp hg
  refine ⟨r,hr,?_,?_⟩
  · filter_upwards [u.open_target.mem_nhds ht,u.open_source.mem_nhds h0] with t h1 h2
    have hu : A (u.symm t) = t := u.right_inv h1
    have et : (t.1,r t) = u.symm t := Prod.ext (congrArg Prod.fst hu).symm rfl
    refine ⟨?_,congrArg Prod.snd (u.left_inv h2)⟩
    rw [et]
    exact congrArg Prod.snd hu
  have co : Tendsto (fun q => (q,(0 : MPt))) (𝓝 p) (𝓝 o) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [h,co.eventually (u.open_source.mem_nhds h0),
    co.eventually (u.open_target.mem_nhds ht),co.eventually hr.eventually_analyticAt] with q hq hs ht' hqa
  have fq : u (q,0) = (q,0) := Prod.ext rfl hq.1
  have rq := u.left_inv hs
  rw [fq] at rq
  refine ⟨congrArg Prod.snd rq,hqa.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,?_⟩
  have c : Tendsto (fun x => (q,x)) (𝓝 (0 : MPt)) (𝓝 (q,0)) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.eventually (u.open_target.mem_nhds ht')] with x hx
  have ur : A (u.symm (q,x)) = (q,x) := u.right_inv hx
  have e : (u.symm (q,x)).1 = q := congrArg Prod.fst ur
  have w : (q,r (q,x)) = u.symm (q,x) := Prod.ext e.symm rfl
  rw [w]
  exact congrArg Prod.snd ur

private theorem back (g : MetricField) (χ ψ : Point → Point)
    (hχ : AnalyticAt ℂ χ 0) (hψ : AnalyticAt ℂ ψ 0)
    (hψ0 : ψ 0 = 0)
    (hD : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0)
    (hRight : (fun x => χ (ψ x)) =ᶠ[𝓝 (0 : Point)] (fun x => x)) :
    IsFixedMarkIsometryVia ψ g (pullback χ g) := by
  have hDχ : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) (ψ 0) := by rwa [hψ0]
  have hf := (hDχ.comp 0 hψ.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (fun x => χ (ψ x)) 0 =
    (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ ψ 0) at hf
  have hId : fderiv ℂ (fun x : Point => x) 0 = ContinuousLinearMap.id ℂ Point :=
    (hasFDerivAt_id (0 : Point)).fderiv
  rw [ContinuousLinearMap.id_comp, hRight.fderiv_eq, hId] at hf
  have hDψ : HasFDerivAt ψ (ContinuousLinearMap.id ℂ Point) 0 := by
    rw [hf]
    exact hψ.differentiableAt.hasFDerivAt
  exact ⟨hψ, hψ0, hDψ,
    (OriginalAnalyticFormalRealization.pullback_comp_germ ψ χ g hψ hψ0 hχ).symm.trans
      (OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id (fun x => χ (ψ x)) g hRight)⟩

private theorem exists_cartan_for_scaled (hCartan : T_6_1_cartan_family_uniform_geometry_v1)
    (P : GenerationPresentation) {n : ℕ} (b : GenerationInput n) (hb : IsGenerationInput b) :
    ∃ Wc : CartanGenerationWitness n, IsCartanGenerationWitness P b Wc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, Wc, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hWc, _⟩ :=
    hCartan (2 : ℝ) (3 : ℝ) (by norm_num) (by norm_num) P n b hb
  exact ⟨Wc,hWc⟩

theorem S_2_4_independent_ray_family_return_v4_v1
    (reg : T_4_3_independent_ray_family_registration_v4)
    (mi : T_8_1_marked_isometry_family_v4)
    (cart : T_6_1_cartan_family_uniform_geometry_v1)
    (lift : T_4_3_fixed_mark_isometry_lifts_ray_comparison) :
    T_2_4_independent_ray_family_return_v4 := by
  intro k ι ii Ω L S hS K hk hn hΩ
  obtain ⟨a,g,r,C,R,ha,hb,he,hl,hcl,hc,hr,hC,hR,hg,hm,hd,ht⟩ :=
    reg S hS K hk hn hΩ
  refine ⟨a,g,r,C,R,ha,hb,he,hl,hcl,hc,hr,hC,hR,hg,hm,hd,ht,?_⟩
  intro P
  refine ⟨exists_cartan_for_scaled cart P a ha,?_⟩
  intro B hB p hp
  have ba : a.base ∈ 𝓝 p := ha.1.mem_nhds hp
  have b1 : (1 : ℂ) ∈ ball 0 B.Tin := by
    simpa using (show (1 : ℝ) < B.Tin from hB.1.trans hB.2.1)
  have b2 : (1 : ℂ) ∈ closedBall 0 B.Tb := by simpa using hB.1.le
  let Y := fun q => B.metric q 1
  have hh : ∀ q ∈ a.base,
      IsMarkedEinsteinGerm (L q) (Y q) ∧
      IsMarkedNormalEinsteinOn (L q) (Y q) B.radius ∧
      IsRayObjectT (L q) (B.ray q 1) ∧ RayRecoversT (B.ray q 1) (Y q) ∧
      germPlusRecord (L q) (Y q) = generationPlus (a.input q) ∧
      germMinusRecord (L q) (Y q) = generationMinus (a.input q) := by
    intro q hq
    obtain ⟨h1,h2,_,_,_,_,_,_,h3,h4,h5,h6⟩ := hB.2.2.2.2.2 q hq 1 b2
    simp only [one_mul, hl,one_smul] at h1 h2 h3 h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  have aY : ∀ i j, AnalyticAt ℂ (fun t : R4Base k => Y t.1 t.2 i j) (p,0) := by
    intro i j
    have e : AnalyticAt ℂ (fun t : R4Base k => (t.1, (1 : ℂ),t.2)) (p,0) :=
      analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
    have hh' := (hB.2.2.2.1 i j (p,1,0) ⟨hp,b1,mem_ball_self hB.2.2.1⟩).comp_of_eq e rfl
    exact hh'
  obtain ⟨f,af,hf⟩ := mi p L g Y (fun i j => hg i j _ ⟨hp,mem_ball_self hr⟩) aY (by
    filter_upwards [IsOpen.mem_nhds (ha.1.prod isOpen_ball)
      (show (p,(0 : MPt)) ∈ a.base ×ˢ ball (0 : MPt) r from ⟨hp,mem_ball_self hr⟩)] with t ht
    exact hm _ ht.1 _ ht.2) (by
    filter_upwards [IsOpen.mem_nhds (ha.1.prod isOpen_ball)
      (show (p,(0 : MPt)) ∈ a.base ×ˢ ball (0 : MPt) B.radius from
        ⟨hp,mem_ball_self hB.2.2.1⟩)] with t ht
    have h := (hh _ ht.1).2.1.2.2 _ ht.2
    exact ⟨h.2.1,h.2.2.1⟩) (by
    filter_upwards [ba] with q hq
    obtain ⟨h1,h2,_,h3,h4,_⟩ := hd _ hq
    obtain ⟨h5,_,_,_,h6,h7⟩ := hh _ hq
    exact ⟨h1,h5,h3.symm.trans h6.symm,h4.symm.trans h7.symm⟩)
  obtain ⟨u,au,hfu,hu⟩ := inverse p f af (hf.mono fun _ e => ⟨e.2.1,e.2.2.1⟩)
  refine ⟨f,u,af,au,hfu,?_⟩
  filter_upwards [ba,hf,hu] with q hq h₁ h₂
  obtain ⟨_,_,hY,hBq,h5,h6⟩ := hh q hq
  have h₃ : IsFixedMarkIsometryVia (fun x => u (q,x)) (Y q) (g q) := by
    obtain ⟨h,hz,hD,hp⟩ := back (Y q) (fun x => f (q,x)) _ h₁.1 h₂.2.1
      h₂.1 h₁.2.2.1 h₂.2.2
    exact ⟨h,hz,hD,(OriginalAnalyticFormalRealization.pullback_congr_germ
      _ _ _ h hz h₁.2.2.2.symm).trans hp⟩
  have hs := hS.2.2.1 q (hcl (subset_closure hq))
  obtain ⟨h,e₁,f₁⟩ := lift (L q) ι ii _ hs K5Chart inferInstance _ hY _ _
    (hd _ hq).2.1 hBq _ h₁
  obtain ⟨j,e₂,f₂⟩ := lift (L q) K5Chart inferInstance _ hY ι ii _ hs _ _
    hBq (hd _ hq).2.1 _ h₃
  exact ⟨hq,hY,hBq,h5,h6,h₁,h₃,h,j,e₁,e₂,f₁,f₂⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
