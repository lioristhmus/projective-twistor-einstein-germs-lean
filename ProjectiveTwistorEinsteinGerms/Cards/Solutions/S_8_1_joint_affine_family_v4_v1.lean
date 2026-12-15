module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_affine_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_ray_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_incidence_section_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_represented_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_calibrated_affine_clock_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_affine_coefficients_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix



variable {ι κ : Type} {k : ℕ}

private theorem atlasSame_symm_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]; exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private theorem atlasSame_trans_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2


private theorem unique {S : RayTuple ι} {T : RayTuple κ} {h : RayHom ι κ} {l : ℂ}
    (hs : IsRayObjectT l S) (ht : IsRayObjectT l T) (hc : IsRayComparisonT S T h)
    {r : ι × R4Y} {j : κ} {x y : R4Y}
    (hx : AtlasMapsTo (r4O S) (r4Phi S) (r4O T) (r4Phi T) h.2.1 h.2.2.2.1 r (j,x))
    (hy : AtlasMapsTo (r4O S) (r4Phi S) (r4O T) (r4Phi T) h.2.1 h.2.2.2.1 r (j,y)) :
    x = y := by
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,Z⟩
  rcases T with ⟨U',O',φ',α',c',Q',G',H',I',Y',Z'⟩
  rcases h with ⟨ψ,V,V',f,g,B⟩
  have h₁ := hs.1.1.1
  have h₂ := ht.1.1.1
  obtain ⟨u,su,vu,eu⟩ := hx
  obtain ⟨v,sv,vv,ev⟩ := hy
  have ef := hc.2.2.2.2.2.1.1 u v vu vv (atlasSame_trans_o3 h₁ (atlasSame_symm_o3 h₁ su) sv)
  have eq := atlasSame_trans_o3 h₂ (atlasSame_symm_o3 h₂ eu) (atlasSame_trans_o3 h₂ ef ev)
  have xx : x ∈ O' j j := eq.1
  rw [(h₂.2.2.1 j).1] at xx
  exact ((h₂.2.2.1 j).2 x xx).symm.trans eq.2

private theorem data {S : RayTuple ι} {l : ℂ} (h : IsRayObjectT l S) :
    ∃ E D u v H, ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt (r4O S) (r4Phi S) (r4Q S)
      (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S) E D u v H x := by
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  obtain ⟨E,D,u,v,H,e,_⟩ := h.2.1
  exact ⟨E,D,u,v,H,e.mono fun _ m => m.1⟩

private theorem calib (ca : T_8_1_contact_dual_calibration_v1)
    [Fintype ι] {S : RayTuple ι} {l : ℂ} (h : IsRayObjectT l S) :
    ∃ V R, IsContactDualTranslation S V R ∧
      ∀ a b z i, r4Sees S 0 a b z i → r4Coord S 0 a b z i ∈ V i := by
  obtain ⟨V,R,hV,hR⟩ := (ca.2.1 l ι inferInstance S h).1
  refine ⟨V,R,hV,?_⟩
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact hR

private theorem dom {S : RayTuple ι} {V R} (h : IsContactDualTranslation S V R) :
    ∀ i, IsOpen (V i) := by
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact fun i => (h.1.1 i).1

private theorem mark {S : RayTuple ι} {T : RayTuple κ} {h : RayHom ι κ}
    (hh : IsRayComparisonT S T h) : h.1 0 = 0 ∧ ContinuousAt h.1 0 := by
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases T with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases h with ⟨_,_,_,_,_,_⟩
  exact ⟨hh.2.1,hh.1.continuousAt⟩

private theorem alpha (sub : T_8_1_incidence_section_v4)
    {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ} {S : GenerationParam k → RayTuple ι}
    {p : GenerationParam k} {a b : Bool} {z : R4Z} {i : ι}
    (h : IsIndependentRayFamilyV4 Ω L S) (hp : p ∈ Ω) (hi : r4Sees (S p) 0 a b z i)
    (ha : AnalyticAt ℂ (fun w : R4Base k × R4Z =>
        r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) :
    AnalyticAt ℂ (fun w : GenerationParam k × R4Y => r4Alpha (S w.1) i w.2)
      (p,r4Coord (S p) 0 a b z i) := by
  obtain ⟨s,hs,h0,_,hsec⟩ := sub S h p hp a b z i hi
  let g (t : GenerationParam k × R4Y) := ((t.1,(s t).1),(s t).2)
  let o := (p,r4Coord (S p) 0 a b z i)
  have ag : AnalyticAt ℂ g o := (analyticAt_fst.prod (analyticAt_fst.comp hs)).prod
    (analyticAt_snd.comp hs)
  have e : g o = ((p,(0 : MPt)),z) := by
    change s o = (0,z) at h0
    simp only [g,h0]
    rfl
  apply (ha.comp_of_eq ag e).congr
  filter_upwards [hsec] with y hy
  exact congrArg (r4Alpha (S y.1) i) hy.2

private theorem cont {S : GenerationParam k → RayTuple ι} {Ω L}
    (h : IsIndependentRayFamilyV4 Ω L S) {q} (hq : q ∈ Ω)
    {a b z i} (hi : r4Sees (S q) 0 a b z i) :
    ContinuousAt (fun v : MPt × R4Z => r4Coord (S q) v.1 a b v.2 i) (0,z) := by
  have ct := ((h.2.2.2 q hq).2 _ _ _ _ hi).2.1.continuousAt
  have ct' : ContinuousAt (fun v : MPt × R4Z => ((q,v.1),v.2)) (0,z) :=
    (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
  exact ct.comp_of_eq ct' rfl

set_option maxHeartbeats 1800000 in
theorem S_8_1_joint_affine_family_v4_v1
    (kr : T_8_1_joint_ray_comparison_v4) (sub : T_8_1_incidence_section_v4)
    (rep : T_8_1_represented_comparison_v4) (clk : T_8_1_joint_calibrated_affine_clock_v4)
    (du : T_8_1_joint_affine_coefficients_v4) (ca : T_8_1_contact_dual_calibration_v1) :
    T_8_1_joint_affine_family_v4 := by
  intro ι κ ii ik k Ω L S T hS hT p hp as' at' f hf hj ex a b z i hi y
  obtain ⟨c,e,w,j,F,K,ht,ha,F0,hK,K0,map'⟩ := kr S T hS hT p hp as' at' f hf hj
    ex.self_of_nhds a b z i hi
  obtain ⟨l,τ,nτ,aτ,P,hP,evτ⟩ := clk S hS p hp as' a b z i hi
  obtain ⟨_,σ,_,aσ,Q,hQ,evσ⟩ := clk T hT p hp at' c e w j ht
  obtain ⟨s,hs,h0,hq,sec'⟩ := sub S hS p hp a b z i hi
  let g (t : GenerationParam k × R4Y) := ((t.1,(s t).1),(s t).2)
  let o := (p,y p)
  have ag : AnalyticAt ℂ g o := (analyticAt_fst.prod (analyticAt_fst.comp hs)).prod
    (analyticAt_snd.comp hs)
  have g0 : g o = ((p,(0 : MPt)),z) := by
    change s o = (0,z) at h0
    simp only [g,h0]
    rfl
  let g' (t : R4Base k × R4Z) := ((t.1.1,f t.1),F t)
  have ag' : AnalyticAt ℂ g' ((p,0),z) :=
    ((analyticAt_fst.comp analyticAt_fst).prod (hf.comp (x := ((p,0),z)) (f := fun t : R4Base k × R4Z => t.1) analyticAt_fst)).prod ha
  have g0' : g' ((p,0),z) = ((p,0),w) := by simp only [g',hj.self_of_nhds.1,F0]
  let r := τ ∘ g
  let r' := (σ ∘ g') ∘ g
  have ar : AnalyticAt ℂ r o := aτ.comp_of_eq ag g0
  have ar' : AnalyticAt ℂ r' o := (aσ.comp_of_eq ag' g0').comp_of_eq ag g0
  have ct : ContinuousAt y p := ((hS.2.2.2 p hp).2 _ _ _ _ hi).2.1.continuousAt.comp_of_eq
    (show ContinuousAt (fun q => ((q,(0 : MPt)),z)) p from
      (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const) rfl
  have ct' : Tendsto (fun q => (q,y q)) (𝓝 p) (𝓝 o) := continuousAt_id.prodMk ct
  have fq : ∀ᶠ t in 𝓝 ((p,(0 : MPt)),z), F t ∈ Q :=
    ha.continuousAt.preimage_mem_nhds (F0.symm ▸ hQ)
  have real : ∀ᶠ q in 𝓝 p, ∀ h : RayHom ι κ, IsRayComparisonT (S q) (T q) h →
        h.1 =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) →
        ∀ V W R U, IsContactDualTranslation (S q) V R → IsContactDualTranslation (T q) W U →
        (∀ a b z i, r4Sees (S q) 0 a b z i → r4Coord (S q) 0 a b z i ∈ V i) →
        (∀ a b z i, r4Sees (T q) 0 a b z i → r4Coord (T q) 0 a b z i ∈ W i) →
        ∃ A : P81SourceComparison,
          A.IsContactAffine (r4Alpha (S q) i) (r4Alpha (T q) j) ∧ y q ∈ A.ray.source ∧
          (∃ (i' : ι) (j' : κ) (P B Q : P81SourceComparison),
            IsCalibratedChartTransition (S q) V R i i' P ∧
            IsProp81ChartComparison (S q) (T q) V R W U h i' j' B ∧
            IsCalibratedChartTransition (T q) W U j j' Q ∧
            A = (P.comp B).comp Q.inverse) ∧
          ((A.ray : R4Y → R4Y) =ᶠ[𝓝 (y q)] fun t => K (q,t)) ∧
          (∀ᶠ t in 𝓝 (y q), (A.affine (t,r (q,t))).2 = r' (q,t)) ∧
          (∀ᶠ v : MPt × R4Z in 𝓝 (0,z),
            A.ray (r4Coord (S q) v.1 a b v.2 i) =
              r4Coord (T q) (f (q,v.1)) c e (F ((q,v.1),v.2)) j) := by
    have cf : Tendsto (fun q => ((q,(0 : MPt)),z)) (𝓝 p) (𝓝 ((p,0),z)) :=
      (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
    filter_upwards [hS.1.mem_nhds hp,hj,hq,map',evτ,evσ,ct'.eventually hs.eventually_analyticAt,
      ct'.eventually sec'.eventually_nhds,cf.eventually fq.eventually_nhds] with
      q hqo hfo hsq hm lτ lσ hsq' scq fq'
    intro h hh he V W R U hV hW sv sw
    have os := hS.2.2.1 q hqo
    have ot := hT.2.2.1 q hqo
    obtain ⟨im,mm⟩ := hm h hh he
    let v := F ((q,0),z)
    obtain ⟨a1,a2,m1⟩ := im.self_of_nhds
    change r4Sees (T q) (f (q,0)) c e v j at a2
    change AtlasMapsTo _ _ _ _ _ _ (i,y q) (j,r4Coord (T q) (f (q,0)) c e v j) at m1
    rw [hfo.1] at a2 m1
    obtain ⟨A,hA,hsrc,_,chain,am,ae⟩ :=
      rep os ot hh V W R U hV hW sv sw a b z i c e v j a1 a2 m1
    have eg : (A.ray : R4Y → R4Y) =ᶠ[𝓝 (y q)] fun t => K (q,t) := by
      filter_upwards [A.ray.open_source.mem_nhds hsrc,mm] with x hx mx
      exact unique os ot hh (am x hx) mx
    let pt (x : MPt × R4Z) := r4Coord (S q) x.1 a b x.2 i
    let an (x : MPt × R4Z) := F ((q,x.1),x.2)
    have de : ∀ᶠ x : MPt × R4Z in 𝓝 (0,z),
        pt x ∈ A.ray.source ∧ A.ray (pt x) = r4Coord (T q) (f (q,x.1)) c e (an x) j := by
      have pp : ∀ᶠ x in 𝓝 ((0 : MPt),z), pt x ∈ A.ray.source :=
        (cont hS hqo a1).preimage_mem_nhds (A.ray.open_source.mem_nhds hsrc)
      filter_upwards [pp,im] with x hx mx
      exact ⟨hx,unique os ot hh (am _ hx) mx.2.2⟩
    refine ⟨A,hA,hsrc,chain,eg,?_,de.mono fun _ m => m.2⟩
    obtain ⟨E,D,m,n,H,hE⟩ := data os
    obtain ⟨J,D',m',n',H',hJ⟩ := data ot
    have zm := mark hh
    have ch : Tendsto h.1 (𝓝 0) (𝓝 0) := by simpa only [zm.1] using zm.2.tendsto
    have cp : Tendsto (fun t => (q,t)) (𝓝 (y q)) (𝓝 (q,y q)) :=
      continuousAt_const.prodMk continuousAt_id
    have cs : Tendsto (fun t => s (q,t)) (𝓝 (y q)) (𝓝 (0,z)) := by
      have ee : s (q,y q) = (0,z) := hsq
      rw [← ee]
      exact hsq'.continuousAt.tendsto.comp cp
    have xs : Tendsto (fun t => (s (q,t)).1) (𝓝 (y q)) (𝓝 0) :=
      (continuousAt_fst (p := ((0 : MPt),z))).tendsto.comp cs
    have xt : Tendsto (fun t => (s (q,t)).2) (𝓝 (y q)) (𝓝 z) :=
      (continuousAt_snd (p := ((0 : MPt),z))).tendsto.comp cs
    have cq : Tendsto (fun t => g (q,t)) (𝓝 (y q)) (𝓝 ((q,0),z)) :=
      (tendsto_const_nhds.prodMk_nhds xs).prodMk_nhds xt
    have amark : A.ray (y q) = r4Coord (T q) 0 c e v j :=
      unique os ot hh (am _ hsrc) m1
    have cas : Tendsto (A.ray : R4Y → R4Y) (𝓝 (y q)) (𝓝 (r4Coord (T q) 0 c e v j)) := by
      rw [← amark]
      exact A.ray.continuousAt hsrc
    filter_upwards [cs.eventually de,cs.eventually im,xt.eventually hP,cq.eventually fq',
      xs.eventually (lτ V R hV _ _ _ _ _ hE),xs.eventually (ch.eventually (lσ W U hW _ _ _ _ _ hJ)),
      xs.eventually (ae _ _ _ _ _ _ _ _ _ _ hE hJ),cp.eventually scq,
      xs.eventually he,(dom hV i).mem_nhds (sv _ _ _ _ a1),
      cas.eventually ((dom hW j).mem_nhds (sw _ _ _ _ a2))] with t dt mt tp tq et eu lift hpt ee tin tout
    let x := (s (q,t)).1
    let z' := (s (q,t)).2
    let w' := F ((q,x),z')
    have ey : r4Coord (S q) x a b z' i = t := hpt.2
    have exc : h.1 x = f (q,x) := ee
    have ins : r4Sees (S q) x a b z' i := mt.1
    have int : r4Sees (T q) (h.1 x) c e w' j := by rw [exc]; exact mt.2.1
    have ain : r4Coord (S q) x a b z' i ∈ A.ray.source := dt.1
    have eq : A.ray (r4Coord (S q) x a b z' i) = r4Coord (T q) (h.1 x) c e w' j := by
      rw [exc]
      exact dt.2
    have et' := et z' tp ins (by rw [ey]; exact tin)
    have eu' := eu w' tq int (by rw [← eq,ey]; exact tout)
    have aff := lift a b z' c e w' ins int ain eq _ _ et' eu'
    have val := congrArg Prod.snd aff
    change (A.affine (r4Coord (S q) x a b z' i,τ ((q,x),z'))).2 = σ ((q,h.1 x),w') at val
    rw [ey,exc] at val
    exact val
  have base : ∃ A : P81SourceComparison, A.IsContactAffine (r4Alpha (S p) i) (r4Alpha (T p) j) ∧
      y p ∈ A.ray.source ∧ (A.ray : R4Y → R4Y) =ᶠ[𝓝 (y p)] fun t => K (p,t) := by
    obtain ⟨h,hh,he⟩ := ex.self_of_nhds
    obtain ⟨V,R,hV,sv⟩ := calib ca (hS.2.2.1 p hp)
    obtain ⟨W,U,hW,sw⟩ := calib ca (hT.2.2.1 p hp)
    obtain ⟨A,hA,hsrc,_,eg,_⟩ := real.self_of_nhds h hh he V W R U hV hW sv sw
    exact ⟨A,hA,hsrc,eg⟩
  have ha₁ := alpha sub hS hp hi (as' _ _ _ _ hi)
  have ha₂ := alpha sub hT hp ht (at' _ _ _ _ ht)
  have zb : K (p,y p) = r4Coord (T p) 0 c e w j := K0
  rw [← zb] at ha₂
  obtain ⟨d,u,hd,nd,hu,de,root⟩ := du p y (fun q => r4Alpha (S q) i) (fun q => r4Alpha (T q) j)
    K r r' ct ha₁ ha₂ ⟨_,nτ⟩ hK ar ar' base
  refine ⟨c,e,w,j,F,K,d,u,ht,ha,F0,hK,K0,hd,nd,hu,?_,root⟩
  filter_upwards [real,de] with q hq dq
  intro h hh he V W R U hV hW sv sw
  obtain ⟨A,hA,hsrc,chain,eg,af,inc⟩ := hq h hh he V W R U hV hW sv sw
  exact ⟨A,hA,hsrc,chain,eg.and (dq A hA hsrc eg af),inc⟩

end ProjectiveTwistorEinsteinGerms.Cards
