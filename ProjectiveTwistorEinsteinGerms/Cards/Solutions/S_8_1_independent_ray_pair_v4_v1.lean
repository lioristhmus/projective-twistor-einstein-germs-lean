module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_independent_ray_pair_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_independent_ray_family_registration_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_marked_isometry_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_affine_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_mark_isometry_lifts_ray_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix




set_option maxHeartbeats 1800000
set_option maxRecDepth 2048

variable {ι : Type}
private theorem calib (ca : T_8_1_contact_dual_calibration_v1)
    [Fintype ι] {S : RayTuple ι} {l : ℂ} (h : IsRayObjectT l S) :
    ∃ V R, IsContactDualTranslation S V R ∧
      ∀ a b z i, r4Sees S 0 a b z i → r4Coord S 0 a b z i ∈ V i := by
  obtain ⟨V,R,hV,hR⟩ := (ca.2.1 l ι inferInstance S h).1
  refine ⟨V,R,hV,?_⟩
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact hR



private theorem localReg (reg : T_4_3_independent_ray_family_registration_v4)
    [Fintype ι] {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι) (h : IsIndependentRayFamilyV4 Ω L S)
    (p : GenerationParam k) (hp : p ∈ Ω) :
    ∃ g : GenerationParam k → MetricField,
      (∀ i j, AnalyticAt ℂ (fun t : R4Base k => g t.1 t.2 i j) (p,0)) ∧
      (∀ᶠ t : R4Base k in 𝓝 (p,0), (g t.1 t.2).det ≠ 0 ∧
        (∀ i j, g t.1 t.2 i j = g t.1 t.2 j i)) ∧
      (∀ᶠ q in 𝓝 p, IsMarkedEinsteinGerm (L q) (g q) ∧ RayRecoversT (S q) (g q)) := by
  obtain ⟨a,g,r,_,_,ha,_,hK,_,_,_,rp,_,_,ag,nd,rec',_⟩ :=
    reg S h {p} isCompact_singleton (singleton_nonempty p) (singleton_subset_iff.mpr hp)
  have hp' : p ∈ a.base := ha.2.2.2.1 (by rw [hK]; exact mem_singleton p)
  have ev : ∀ᶠ t : R4Base k in 𝓝 (p,0), t ∈ a.base ×ˢ ball (0 : MPt) r :=
    prod_mem_nhds (ha.1.mem_nhds hp') (ball_mem_nhds _ rp)
  refine ⟨g,fun i j => ag i j _ ev.self_of_nhds,ev.mono (fun _ e => nd _ e.1 _ e.2),?_⟩
  filter_upwards [ha.1.mem_nhds hp'] with q hq
  exact ⟨(rec' q hq).1,(rec' q hq).2.1⟩

private theorem over {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] [CompleteSpace P] {p : P} {w : R4Y} {K : P × R4Y → R4Y}
    (hk : AnalyticAt ℂ K (p,w)) {A : P81SourceComparison} {α β}
    (ha' : A.IsContactAffine α β) (hw : w ∈ A.ray.source)
    (e : ∀ᶠ x in 𝓝 w, A.ray x = K (p,x)) :
    ∃ R : P × R4Y → R4Y,
      let f := fun x : P × R4Y => (x.1,K x)
      let g := fun x : P × R4Y => (x.1,R x)
      AnalyticAt ℂ g (f (p,w)) ∧
      (∀ᶠ t in 𝓝 (p,w), g (f t) = t) ∧
      (∀ᶠ t in 𝓝 (f (p,w)), f (g t) = t) := by
  let o := (p,w)
  let M (t : P × R4Y) := (t.1,K t)
  have ha : AnalyticAt ℂ M o := analyticAt_fst.prod hk
  let L := fderiv ℂ M o
  let r (t : P × R4Y) := A.ray.symm t.2
  have ct : AnalyticAt ℂ r (M o) := by
    have ag := ha'.2.1 _ (A.ray.map_source hw)
    exact ag.comp_of_eq analyticAt_snd e.self_of_nhds.symm
  have vertical (v : R4Y) : fderiv ℂ r (M o) (L (0,v)) = v := by
    have hh := HasFDerivAt.comp (g := r) (f := M) o ct.differentiableAt.hasFDerivAt ha.differentiableAt.hasFDerivAt
    have ht := hh.comp w (f := fun x : R4Y => (p,x)) (hasFDerivAt_prodMk_right p w)
    have ee : (r ∘ M) ∘ (fun x : R4Y => (p,x)) =ᶠ[𝓝 w] id := by
      filter_upwards [e,A.ray.open_source.mem_nhds hw] with x eq hx
      change A.ray.symm (K (p,x)) = x
      rw [← eq,A.ray.left_inv hx]
    have hv := (ht.congr_of_eventuallyEq ee.symm).unique (hasFDerivAt_id (𝕜 := ℂ) w)
    exact congrArg (fun f : R4Y →L[ℂ] R4Y => f v) hv
  have first (t : P × R4Y) : (L t).1 = t.1 := by
    have hh := hasFDerivAt_fst.comp o (f := M) ha.differentiableAt.hasFDerivAt
    have tt : HasFDerivAt (fun t : P × R4Y => t.1) (ContinuousLinearMap.fst ℂ P R4Y) o :=
      hasFDerivAt_fst
    exact congrArg (fun H : P × R4Y →L[ℂ] P => H t) (hh.unique tt)
  have inj : Function.Injective L := by
    intro t t' he
    have eq1 : t.1 = t'.1 := by rw [← first,he,first]
    have e : t - t' = (0,(t - t').2) := Prod.ext (sub_eq_zero.mpr eq1) rfl
    have e0 : L (0,(t - t').2) = 0 := by rw [← e,map_sub,he,sub_self]
    have e1 := vertical (t - t').2
    rw [e0,map_zero] at e1
    exact sub_eq_zero.mp (e.trans (Prod.ext rfl e1.symm))
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have ed : HasFDerivAt M e.toContinuousLinearMap o := by
    exact ha.differentiableAt.hasFDerivAt
  have sd : HasStrictFDerivAt M e.toContinuousLinearMap o :=
    ed.fderiv ▸ ha.hasStrictFDerivAt
  let g := sd.toOpenPartialHomeomorph M
  have h0 : o ∈ g.source := sd.mem_toOpenPartialHomeomorph_source
  have hg : AnalyticAt ℂ g.symm (M o) := g.analyticAt_symm' h0 ha ed.fderiv
  let N (t : P × R4Y) := (t.1,(g.symm t).2)
  have eq : ∀ᶠ t in 𝓝 (M o), N t = g.symm t := by
    filter_upwards [g.open_target.mem_nhds (g.map_source h0)] with t ht
    have eq : M (g.symm t) = t := g.right_inv ht
    have e1 := congrArg Prod.fst eq
    exact Prod.ext e1.symm rfl
  refine ⟨fun t => (g.symm t).2,analyticAt_fst.prod (analyticAt_snd.comp hg),?_,?_⟩
  · filter_upwards [g.open_source.mem_nhds h0] with t ht
    change N (M t) = t
    have e : g.symm (M t) = t := g.left_inv ht
    have q := congrArg Prod.snd e
    exact Prod.ext rfl q
  · filter_upwards [eq,g.open_target.mem_nhds (g.map_source h0)] with t ht hm
    change M (N t) = t
    rw [ht]
    exact g.right_inv hm


theorem S_8_1_independent_ray_pair_v4_v1
    (reg : T_4_3_independent_ray_family_registration_v4) (mi : T_8_1_marked_isometry_family_v4)
    (fam : T_8_1_joint_affine_family_v4) (lift : T_4_3_fixed_mark_isometry_lifts_ray_comparison)
    (ca : T_8_1_contact_dual_calibration_v1) :
    T_8_1_independent_ray_pair_v4 := by
  intro ι κ ii ik k Ω L S T hS hT p hp aS aT r
  obtain ⟨g,ag,ng,rg⟩ := localReg reg S hS p hp
  obtain ⟨h,ah,nh,rh⟩ := localReg reg T hT p hp
  obtain ⟨f,af,hf⟩ := mi p L g h ag ah ng nh (by
    filter_upwards [rg,rh,r] with q x y er
    exact ⟨x.1,y.1,er _ _ x.2 y.2⟩)
  have comp' : ∀ᶠ q in 𝓝 p, ∃ h : RayHom ι κ, IsRayComparisonT (S q) (T q) h ∧
      h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) := by
    filter_upwards [rg,rh,hf,hS.1.mem_nhds hp] with q x y z hq
    obtain ⟨c,hc,hf⟩ := lift (L q) ι ii (S q) (hS.2.2.1 q hq) κ ik (T q) (hT.2.2.1 q hq)
      _ _ x.2 y.2 _ z
    refine ⟨c,hc,?_⟩
    rcases c with ⟨_,_,_,_,_,_⟩
    exact hf
  refine ⟨g,h,f,af,fun i j => ⟨ag i j,ah i j⟩,?_,?_⟩
  · filter_upwards [rg,rh,hf,comp'] with q x y z c
    exact ⟨x.2,y.2,z,c⟩
  intro a b z i hi y
  obtain ⟨c,e,w,j,F,K,d,u,ht,aF,hF,hK,k0,hd,d0,hu,rep,root⟩ :=
    fam S T hS hT p hp aS aT f af (hf.mono fun _ i => ⟨i.2.1,i.2.2.1⟩) comp' a b z i hi
  refine ⟨c,e,w,j,F,K,d,u,ht,aF,hF,hK,k0,hd,d0,hu,?_,rep,root⟩
  obtain ⟨b,hb,he⟩ := comp'.self_of_nhds
  obtain ⟨V,R,hV,sv⟩ := calib ca (hS.2.2.1 p hp)
  obtain ⟨W,U,hW,sw⟩ := calib ca (hT.2.2.1 p hp)
  obtain ⟨A,hA,hsrc,_,eg,_⟩ := rep.self_of_nhds b hb he V W R U hV hW sv sw
  obtain ⟨K',hin,left,right⟩ := over hK hA hsrc (eg.mono fun _ m => m.1)
  let M (t : GenerationParam k × R4Y) := (t.1,K t)
  let N (t : GenerationParam k × R4Y) := (t.1,K' t)
  let o := (p,y p)
  have eu : N (M o) = o := left.self_of_nhds
  have dn : AnalyticAt ℂ (d ∘ N) (M o) := hd.comp_of_eq hin eu
  refine ⟨K',hin,dn,hu.comp_of_eq hin eu,?_,?_⟩
  · filter_upwards [left,hd.continuousAt.eventually_ne d0] with x hx hne
    refine ⟨hx,hne,fun t => ?_⟩
    rw [hx,add_sub_cancel_right,mul_inv_cancel_left₀ hne]
  · have nn : (d ∘ N) (M o) ≠ 0 := by rw [Function.comp_apply,eu]; exact d0
    filter_upwards [right,dn.continuousAt.eventually_ne nn] with x hx hne
    refine ⟨hx,hne,fun t => ?_⟩
    change d (N x) ≠ 0 at hne
    change (d (N x))⁻¹ * (d (N x) * (t - u (N x))) + u (N x) = t
    rw [inv_mul_cancel_left₀ hne,sub_add_cancel]

end ProjectiveTwistorEinsteinGerms.Cards
