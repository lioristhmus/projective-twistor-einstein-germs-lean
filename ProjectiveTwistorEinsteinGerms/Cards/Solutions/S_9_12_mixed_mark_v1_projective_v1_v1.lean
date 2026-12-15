module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_mark_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_immersion_adapted_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_separated_germ_iff_retained_separation_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_retained_original_operator_root_input_v1_projective_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter Topology
open scoped Matrix

-- Angular recovery follows the separation and immersion argument of
-- S_9_12_physical_sky_angles_v1_projective_v1_v1, here applied directly to a hit graph.
-- Use the original H.1 homogeneous presentation in every visible chart.
private theorem rsSameChart {ι : Type} (C : CalibratedAffineTuple ι)
    (h : IsHoloAtlas 5 C.U C.O C.phi) {p q : ι × (Fin 5 → ℂ)}
    (same : AtlasSame C.O C.phi p q) (i : ι) :
    (AtlasInChart C.O p i ↔ AtlasInChart C.O q i) ∧
      (AtlasInChart C.O p i → atlasCoord C.phi p i = atlasCoord C.phi q i) := by
  have back : q.2 ∈ C.O q.1 p.1 := by
    rw [← same.2]
    exact h.2.2.2.2.1 p.1 q.1 same.1
  have backEq : C.phi q.1 p.1 q.2 = p.2 := by
    rw [← same.2]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 same.1
  have tr := h.2.2.2.2.2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hp
    exact (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
  · intro hq
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).1
  · intro hp
    have hq : q.2 ∈ C.O q.1 i := (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).2.symm.trans
      (congrArg (C.phi q.1 i) same.2)

private theorem rsSpinorAnalytic (a : Bool) (z : ℂ) :
    AnalyticAt ℂ (p1Spinor a) z := by
  refine AnalyticAt.pi fun j => ?_
  by_cases hj : j = p1Hat a
  · have he : (fun t => p1Spinor a t j) = fun _ => (1 : ℂ) := by
      funext t
      simp [p1Spinor, hj]
    rw [he]
    exact analyticAt_const
  · have he : (fun t => p1Spinor a t j) = id := by
      funext t
      simp [p1Spinor, hj]
    rw [he]
    exact analyticAt_id

private theorem rsAngularReads {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Set E) (P : Set (E × MPt)) (C : E → CalibratedAffineTuple ι)
    (Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ))
    (h : H1RelativeContactSkyCoordinatesV1 B P C Qh) :
    let C' := fun p : E × MPt => C p.1
    let site : E × MPt → MPt := Prod.snd
    let W := h1ActualAffineSkyWindowV1 P C' site
    let y := fun a b i (p : (E × MPt) × (ℂ × ℂ)) => atlasCoord (C p.1.1).phi ((C p.1.1).Q p.1.2 a b p.2) i
    (∀ a b i, IsOpen (W a b i)) ∧ (∀ a b i, AnalyticOnNhd ℂ (y a b i) (W a b i)) := by
  intro C' site W y
  have base a b (p : (E × MPt) × (ℂ × ℂ)) (hp : p.1 ∈ P) :
      ∃ j, (∀ᶠ q in 𝓝 p, q ∈ W a b j) ∧ AnalyticAt ℂ (y a b j) p := by
    let lift (q : (E × MPt) × (ℂ × ℂ)) : H1SkyHomogeneousPtV1 E :=
      (q.1, (p1Spinor a q.2.1, p1Spinor b q.2.2))
    have hLambda : (lift p).2.1 ≠ 0 := by
      intro he
      have hj := congrFun he (p1Hat a)
      simp [lift, p1Spinor] at hj
    have hPi : (lift p).2.2 ≠ 0 := by
      intro he
      have hj := congrFun he (p1Hat b)
      simp [lift, p1Spinor] at hj
    obtain ⟨j,hVis,hAn⟩ := h.homogeneous_read (lift p) hp hLambda hPi
    have hpa : AnalyticAt ℂ (fun q : (E × MPt) × (ℂ × ℂ) => q.2.1) p :=
      analyticAt_fst.comp (analyticAt_snd : AnalyticAt ℂ (fun q : (E × MPt) × (ℂ × ℂ) => q.2) p)
    have hpb : AnalyticAt ℂ (fun q : (E × MPt) × (ℂ × ℂ) => q.2.2) p :=
      analyticAt_snd.comp (analyticAt_snd : AnalyticAt ℂ (fun q : (E × MPt) × (ℂ × ℂ) => q.2) p)
    have hLift : AnalyticAt ℂ lift p :=
      analyticAt_fst.prod (((rsSpinorAnalytic a p.2.1).comp_of_eq hpa rfl).prod ((rsSpinorAnalytic b p.2.2).comp_of_eq hpb rfl))
    have hVis' := hLift.continuousAt.preimage_mem_nhds hVis
    have hBase : ∀ᶠ q : (E × MPt) × (ℂ × ℂ) in 𝓝 p, q.1 ∈ P :=
      continuous_fst.continuousAt.preimage_mem_nhds (h.open_base.mem_nhds hp)
    have hRead : ∀ᶠ q in 𝓝 p, q ∈ W a b j ∧
        y a b j q = atlasCoord (C q.1.1).phi (Qh (lift q)) j := by
      filter_upwards [hBase,hVis'] with q hq hqj
      have he := rsSameChart (C q.1.1) (h.atlas q.1 hq) (h.same_sky q.1 hq a b q.2) j
      exact ⟨⟨hq,he.1.mp hqj⟩,(he.2 hqj).symm⟩
    exact ⟨j,hRead.mono (fun _ h => h.1), (analyticAt_congr (hRead.mono fun _ h => h.2)).mpr (hAn.comp_of_eq hLift rfl)⟩
  have read a b i p (hp : p ∈ W a b i) :
      (∀ᶠ q in 𝓝 p, q ∈ W a b i) ∧ AnalyticAt ℂ (y a b i) p := by
    obtain ⟨j,hjA,hj⟩ := base a b p hp.1
    have hpj : p ∈ W a b j := hjA.self_of_nhds
    let qRel (q : (E × MPt) × (ℂ × ℂ)) : E × (Fin 5 → ℂ) := (q.1.1,y a b j q)
    have hs : AtlasSame (C p.1.1).O (C p.1.1).phi ((C p.1.1).Q p.1.2 a b p.2) (j,y a b j p) :=
      ⟨hpj.2,rfl⟩
    have hRel : qRel p ∈ h1RelativeContactOverlapV1 B C j i :=
      ⟨(h.parent hp.1).1,(rsSameChart (C p.1.1) (h.atlas p.1 hp.1) hs i).1.mp hp.2⟩
    have hRelAn : AnalyticAt ℂ qRel p := (analyticAt_fst.comp analyticAt_fst).prod hj
    have hEv := hRelAn.continuousAt.preimage_mem_nhds ((h.overlap_open j i).mem_nhds hRel)
    have hCoord : ∀ᶠ q in 𝓝 p, q ∈ W a b i ∧ y a b i q = (C q.1.1).phi j i (y a b j q) := by
      filter_upwards [hjA,hEv] with q hq hjq
      have hs : AtlasSame (C q.1.1).O (C q.1.1).phi ((C q.1.1).Q q.1.2 a b q.2) (j,y a b j q) :=
        ⟨hq.2,rfl⟩
      have he := rsSameChart (C q.1.1) (h.atlas q.1 hq.1) hs i
      have hi := he.1.mpr hjq.2
      exact ⟨⟨hq.1,hi⟩,he.2 hi⟩
    exact ⟨hCoord.mono (fun _ h => h.1),
      (analyticAt_congr (hCoord.mono fun _ h => h.2)).mpr ((h.transition_an j i _ hRel).comp_of_eq hRelAn rfl)⟩
  exact ⟨fun a b i => isOpen_iff_mem_nhds.mpr fun p hp => (read a b i p hp).1,
    fun a b i p hp => (read a b i p hp).2⟩
private lemma cal_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma cal_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h12 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h12.1, by rw [← h12.2, h1.2, h2.2]⟩


private theorem angularOpen (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) : IsOpenMap (skySpinChart a b) := by
  have ident := charts.1
  intro U hU c d
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨w,hw,he⟩
  obtain ⟨hconv,hcont,hev⟩ := conv ((ident _ _ _ _ _ _).mp he.symm)
  have hm := hcont.tendsto.eventually (hU.mem_nhds (show tr3Conv c d a b z ∈ U by rw [hconv]; exact hw))
  filter_upwards [hm,hev] with t ht ht'
  exact ⟨_,ht,((ident _ _ _ _ _ _).mpr ht').symm⟩

-- The complement of a small target chart is compact. Exclude every
-- point of that complement by a product neighborhood disjoint from the
-- angular graph. This needs separation only at the central parameter.
private theorem keepChart (charts : T_4_2_sky_open_presentation)
    (compact : T_4_2_spin_sky_compact_homeomorph)
    (conv : T_6_3_tr3_p1p1_same_conv)
    {Z : Type} [TopologicalSpace Z] {x : Z} {f : Z → SkySpinPoint}
    {c d : Bool} {w : ℂ × ℂ} (hw : skySpinChart c d w = f x)
    (exclude : ∀ a b z, skySpinChart a b z ≠ f x →
      ∀ᶠ u : Z × (ℂ × ℂ) in 𝓝 (x,z), skySpinChart a b u.2 ≠ f u.1)
    {P : Z → ℂ × ℂ → Prop} (hP : ∀ᶠ u : Z × (ℂ × ℂ) in 𝓝 (x,w), P u.1 u.2) :
    ∀ᶠ q in 𝓝 x, ∃ r, skySpinChart c d r = f q ∧ P q r := by
  obtain ⟨U,V,hu,hx,hv,hw',hsub⟩ := mem_nhds_prod_iff'.mp hP
  let K := (skySpinChart c d '' V)ᶜ
  have hk : IsCompact K := compact.1.of_isClosed_subset
    (angularOpen charts conv c d V hv).isClosed_compl (subset_univ _)
  have hh : ∀ᶠ q in 𝓝 x, ∀ t ∈ K, t ≠ f q := by
    refine hk.eventually_forall_of_forall_eventually (P := fun q t => t ≠ f q) ?_
    intro t ht
    obtain ⟨a,b,z,rfl⟩ := charts.2.2.1 t
    have he : skySpinChart a b z ≠ f x := fun h => ht ⟨w,hw',hw.trans h.symm⟩
    let g := Prod.map (id : Z → Z) (skySpinChart a b)
    have ho : IsOpenMap g := IsOpenMap.id.prodMap (angularOpen charts conv a b)
    refine Filter.Eventually.filter_mono (ho.nhds_le (x,z)) ?_
    rw [Filter.eventually_map]
    exact exclude a b z he
  filter_upwards [hu.mem_nhds hx,hh] with q hq hhq
  have hmem : f q ∈ skySpinChart c d '' V := by
    by_contra hn
    exact hhq (f q) hn rfl
  obtain ⟨r,hr,he⟩ := hmem
  exact ⟨r,he,hsub (show (q,r) ∈ U ×ˢ V from ⟨hq,hr⟩)⟩

-- Adjoin all the base coordinates. Injectivity of the angular
-- differential now suffices to recover the direction holomorphically.
private theorem inverseRead (imm : T_d_1_analytic_immersion_adapted_chart)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Module.Finite ℂ B]
    (y : B × (ℂ × ℂ) → P9Pt) (s : B) (w : ℂ × ℂ)
    (hy : AnalyticAt ℂ y (s,w))
    (hv : Function.Injective (fderiv ℂ (fun z => y (s,z)) w)) :
    ∃ L : B × P9Pt → ℂ × ℂ, AnalyticAt ℂ L (s,y (s,w)) ∧
      ∀ᶠ r : B × (ℂ × ℂ) in 𝓝 (s,w), L (r.1,y r) = r.2 := by
  let A := fun r : B × (ℂ × ℂ) => (r.1,y r)
  have ha : AnalyticAt ℂ A (s,w) := analyticAt_fst.prod hy
  have hd := hy.differentiableAt.hasFDerivAt
  have hA := (hasFDerivAt_fst (𝕜 := ℂ) (p := (s,w))).prodMk hd
  have hres := hd.comp w (hasFDerivAt_prodMk_right (𝕜 := ℂ) s w)
  have hinj : Function.Injective (fderiv ℂ A (s,w)) := by
    intro u v he
    rw [show fderiv ℂ A (s,w) = _ from hA.fderiv] at he
    have h₁ : u.1 = v.1 := congrArg (fun p : B × P9Pt => p.1) he
    have h₂ : fderiv ℂ y (s,w) u = fderiv ℂ y (s,w) v := congrArg Prod.snd he
    refine Prod.ext h₁ (hv ?_)
    rw [show fderiv ℂ (fun z => y (s,z)) w = _ from hres.fderiv]
    change fderiv ℂ y (s,w) (0,u.2) = fderiv ℂ y (s,w) (0,v.2)
    rw [show ((0 : B),u.2) = u - (u.1,0) from Prod.ext (sub_self _).symm (sub_zero _).symm,
        show ((0 : B),v.2) = v - (v.1,0) from Prod.ext (sub_self _).symm (sub_zero _).symm, map_sub, map_sub,h₂,h₁]
  obtain ⟨N,e,_,he,heq,_,ha',_⟩ := imm A (s,w) ha hinj
  have h0 (r : B × (ℂ × ℂ)) : e (r,0) = A r := by
    rw [heq]; exact add_zero _
  have ht : A (s,w) ∈ e.target := by rw [← h0]; exact e.map_source he
  refine ⟨fun t => (e.symm t).1.2,analyticAt_snd.comp (analyticAt_fst.comp (ha' _ ht)),?_⟩
  have hc : ContinuousAt (fun r : B × (ℂ × ℂ) => (r,(0 : N))) (s,w) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds he)] with r hr
  change (e.symm (A r)).1.2 = r.2
  rw [← h0, e.left_inv hr]

section Target
variable {k : ℕ} {ι V E U C α γ : Type}
  [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
  {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
  {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
  {sites : Set (H1PassivePointV1 k)}
  (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
  (sep : IsH1SeparatedAtRetainedIncidenceV1Projective F)
  {P : Set (H1PassivePointV1 k)}
  (rel : H1RelativeContactSkyCoordinatesV1 F.param P
    (fun s => opToCalibratedAffine (O s.1 s.2)) (h1CanonicalHomogeneousSkyV1 O))
  (charts : T_4_2_sky_open_presentation)

include sep rel charts in
private theorem separateAt (s : H1PassivePointV1 k) (hs : s ∈ F.base.pointCore) (hp : s ∈ P)
    (c d : Bool) (w : ℂ × ℂ) (b e : Bool) (z : ℂ × ℂ)
    (hne : skySpinChart b e z ≠ skySpinChart c d w) :
    let Q := O s.1.1 s.1.2
    let m := Q.Q s.2 c d w
    let n := Q.Q s.2 b e z
    ∀ᶠ v : H1PassiveParameterV1 k × P9Pt × P9Pt in 𝓝 (s.1,m.2,n.2),
      v.1 ∈ F.param → ¬ AtlasSame (O v.1.1 v.1.2).OY (O v.1.1 v.1.2).phiY
        (m.1,v.2.1) (n.1,v.2.2) := by
  intro Q m n
  have ha := rel.atlas s hp
  have hsky := rel.sky s hp
  have hmn : ¬ AtlasSame Q.OY Q.phiY m n :=
    fun h => hne ((charts.1 _ _ _ _ _ _).mpr (hsky.2.1.1 c d w b e z h)).symm
  have hm : (s.1,m.2) ∈ h4c2dActualGermChartV1 O F.param m.1 :=
    ⟨(rel.parent hp).1, (ha.2.1 m.1 m.1).2
      (hsky.1 c d w c d w ((charts.1 _ _ _ _ _ _).mp rfl)).1⟩
  have hn : (s.1,n.2) ∈ h4c2dActualGermChartV1 O F.param n.1 :=
    ⟨(rel.parent hp).1, (ha.2.1 n.1 n.1).2
      (hsky.1 b e z b e z ((charts.1 _ _ _ _ _ _).mp rfl)).1⟩
  obtain ⟨M,N,oM,oN,hm',hn',hdis⟩ := sep ⟨(s,c,d,w),Or.inl hs⟩
    ⟨(s,b,e,z),Or.inl hs⟩ rfl hmn hm hn
  obtain ⟨M',hoM,rfl⟩ := isOpen_induced_iff.mp oM
  obtain ⟨N',hoN,rfl⟩ := isOpen_induced_iff.mp oN
  have hM : (s.1,m.2) ∈ M' := hm'
  have hN : (s.1,n.2) ∈ N' := hn'
  let x := (s.1,m.2,n.2)
  have hx : ContinuousAt (fun t : H1PassiveParameterV1 k × P9Pt × P9Pt => (t.1,t.2.1)) x :=
    continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
  have hy : ContinuousAt (fun t : H1PassiveParameterV1 k × P9Pt × P9Pt => (t.1,t.2.2)) x :=
    continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)
  filter_upwards [hx.preimage_mem_nhds (hoM.mem_nhds hM),
    hy.preimage_mem_nhds (hoN.mem_nhds hN)] with v hv hw
  intro hpar eq
  have atv : IsHoloAtlas 5 (O v.1.1 v.1.2).UY (O v.1.1 v.1.2).OY (O v.1.1 v.1.2).phiY :=
    (F.base.fibre v.1 (F.param_subset hpar)).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  exact hdis ⟨(v.1,v.2.1),hpar,(atv.2.1 _ _).2 eq.1⟩ hv
    ⟨(v.1,v.2.2),hpar,(atv.2.1 _ _).2 (cal_atlasSame_symm atv eq).1⟩ hw rfl eq

include sep rel charts in
private theorem readTarget (compact : T_4_2_spin_sky_compact_homeomorph)
    (conv : T_6_3_tr3_p1p1_same_conv) (imm : T_d_1_analytic_immersion_adapted_chart)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (x : Z) (X : Z → H1PassivePointV1 k) (Y : Z → P9Pt) (f : Z → SkySpinPoint)
    (c d : Bool) (w : ℂ × ℂ)
    (hc : X x ∈ F.base.pointCore) (hp : X x ∈ P) (hX : AnalyticAt ℂ X x)
    (hY : AnalyticAt ℂ Y x) (hw : skySpinChart c d w = f x) :
    let Q := fun u => O (X u).1.1 (X u).1.2
    let m := (Q x).Q (X x).2 c d w
    Y x = m.2 →
    (∀ᶠ u in 𝓝 x, ∀ a b z, skySpinChart a b z = f u →
      AtlasSame (Q u).OY (Q u).phiY (m.1,Y u) ((Q u).Q (X u).2 a b z)) →
    ∃ g : Z → ℂ × ℂ, AnalyticAt ℂ g x ∧ g x = w ∧
      ∀ᶠ u in 𝓝 x, skySpinChart c d (g u) = f u := by
  intro Q m he maps
  let C₀ := fun s : H1PassiveParameterV1 k => opToCalibratedAffine (O s.1 s.2)
  let W := h1ActualAffineSkyWindowV1 P (fun s => C₀ s.1) Prod.snd
  let y := fun a b i (p : H1PassivePointV1 k × (ℂ × ℂ)) =>
    atlasCoord (C₀ p.1.1).phi ((C₀ p.1.1).Q p.1.2 a b p.2) i
  obtain ⟨hW,hA⟩ := rsAngularReads _ _ _ _ rel
  have hs := rel.sky (X x) hp
  have hP : ∀ᶠ u in 𝓝 x, X u ∈ P :=
    hX.continuousAt.preimage_mem_nhds (rel.open_base.mem_nhds hp)
  have ex : ∀ b e z, skySpinChart b e z ≠ f x →
      ∀ᶠ u : Z × (ℂ × ℂ) in 𝓝 (x,z), skySpinChart b e u.2 ≠ f u.1 := by
    intro b e z hne
    let n := (Q x).Q (X x).2 b e z
    have sep' := separateAt F sep rel charts (X x) hc hp c d w b e z
      (fun h => hne (h.trans hw))
    have hn := hs.1 b e z b e z ((charts.1 _ _ _ _ _ _).mp rfl)
    have hmem : (X x,z) ∈ W b e n.1 := ⟨hp,hn.1⟩
    let l := fun u : Z × (ℂ × ℂ) => (X u.1,u.2)
    have hl : ContinuousAt l (x,z) := (hX.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    have hc' : ContinuousAt (fun u : Z × (ℂ × ℂ) =>
        ((X u.1).1,Y u.1,y b e n.1 (l u))) (x,z) :=
      hl.fst.fst.prodMk ((hY.continuousAt.comp continuousAt_fst).prodMk
        ((hA b e n.1 _ hmem).continuousAt.comp_of_eq hl rfl))
    have h₀ : y b e n.1 (X x,z) = n.2 := hn.2
    have hlim := hc'.tendsto
    change Tendsto _ _ (𝓝 ((X x).1,Y x,y b e n.1 (X x,z))) at hlim
    rw [he,h₀] at hlim
    filter_upwards [hlim.eventually sep',hl.preimage_mem_nhds ((hW b e n.1).mem_nhds hmem),
      continuousAt_fst.preimage_mem_nhds maps] with u hsep hmem' hu
    intro eq
    have hv := hu b e u.2 eq
    exact hsep (rel.parent hmem'.1).1
      (cal_atlasSame_trans (rel.atlas _ hmem'.1) hv ⟨hmem'.2,rfl⟩)
  have hm := hs.1 c d w c d w ((charts.1 _ _ _ _ _ _).mp rfl)
  have hmem : (X x,w) ∈ W c d m.1 := ⟨hp,hm.1⟩
  obtain ⟨J,hJ,hleft⟩ := inverseRead imm (y c d m.1) (X x) w
    (hA _ _ _ _ hmem) (hs.2.1.2 _ _ _ _ hm.1)
  have h₀ : y c d m.1 (X x,w) = Y x := hm.2.trans he.symm
  rw [h₀] at hJ
  let g := fun u => J (X u,Y u)
  have hg : AnalyticAt ℂ g x := hJ.comp_of_eq (hX.prod hY) rfl
  refine ⟨g,hg,?_,?_⟩
  · have hv := hleft.self_of_nhds
    change J (X x,y c d m.1 (X x,w)) = w at hv
    rwa [h₀] at hv
  let l := fun u : Z × (ℂ × ℂ) => (X u.1,u.2)
  have hl : ContinuousAt l (x,w) := (hX.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  have hv : ∀ᶠ u in 𝓝 (x,w), l u ∈ W c d m.1 :=
    hl.preimage_mem_nhds ((hW c d m.1).mem_nhds hmem)
  have read := keepChart charts compact conv hw ex
    (P := fun u v => (X u,v) ∈ W c d m.1 ∧ J (X u,y c d m.1 (X u,v)) = v)
    (hv.and (hl.eventually hleft))
  filter_upwards [read,maps,hP] with u hu hmap hpu
  obtain ⟨v,hv,_,hJv⟩ := hu
  have ht := rel.atlas (X u) hpu
  have hrel := cal_atlasSame_symm ht (hmap c d v hv)
  have hy : y c d m.1 (X u,v) = Y u := hrel.2
  rw [hy] at hJv
  exact (congrArg (skySpinChart c d) hJv).trans hv

private theorem oldChartInfo (c : α) (s : H1PassiveParameterV1 k) (q : H3ModQ)
    (hx : (s,0) ∈ F.base.rootAtlas.X c) (hq : q ∈ F.base.rootAtlas.V c) :
    let Q := O s.1 s.2
    let j := F.base.rootAtlas.index c
    let v := (q 0,q 1)
    AtlasInChart Q.OY (Q.Q 0 (Q.modPatch j).1 (Q.modPatch j).2 v) j ∧
      (∀ h : ℂ, h ≠ 0 → (v,h) ∈ Q.modDom 0 j) ∧ Q.skyFrame 0 j v ≠ 0 := by
  intro Q j v
  obtain ⟨_,_,_,_,_,_,hst⟩ := F.base.atlas_standard c (s,0) hx
  have hdom : ∀ h : ℂ, h ≠ 0 → (v,h) ∈ Q.modDom 0 j :=
    hst.2.2.2.2.2.1 q hq
  have hstd := F.base.locally_standard (s,0) (F.base.rootParent_inside c hx)
  refine ⟨((hstd.2.1 j v 1).mp (hdom 1 one_ne_zero)).2,hdom,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hFrame,_⟩ := hstd
  exact (hFrame j _ (hdom 1 one_ne_zero)).2

-- The hit is a genuine sky point at the zero section. The graph selects
-- a unique projective angle before any particular target chart is chosen.
include rel charts in
private theorem hitGraph {Z : Type} [TopologicalSpace Z] (x : Z)
    (X : Z → H1PassivePointV1 k) (H : Z → ι × P9Pt)
    (hP : ∀ᶠ v in 𝓝 x, X v ∈ P)
    (hex : ∀ᶠ v in 𝓝 x, let Q := O (X v).1.1 (X v).1.2
      ∃ b d z, AtlasSame Q.OY Q.phiY (H v) (Q.Q (X v).2 b d z)) :
    ∃ f : Z → SkySpinPoint, ∀ᶠ v in 𝓝 x, let Q := O (X v).1.1 (X v).1.2
      ∀ b d z, skySpinChart b d z = f v ↔
        AtlasSame Q.OY Q.phiY (H v) (Q.Q (X v).2 b d z) := by
  classical
  let Q := fun v => O (X v).1.1 (X v).1.2
  let R₀ := fun v t => ∃ b d z, skySpinChart b d z = t ∧
    AtlasSame (Q v).OY (Q v).phiY (H v) ((Q v).Q (X v).2 b d z)
  let f := fun v => if h : ∃ t, R₀ v t then h.choose else skySpinChart false false (0,0)
  refine ⟨f,?_⟩
  filter_upwards [hP,hex] with v hv he
  obtain ⟨b,d,z,hz⟩ := he
  have hf : ∃ t, R₀ v t := ⟨_,b,d,z,rfl,hz⟩
  have hfv : R₀ v (f v) := by
    unfold f
    rw [dite_eq_left hf]
    exact hf.choose_spec
  obtain ⟨a,e,w,hw,hmap⟩ := hfv
  have ha := rel.atlas (X v) hv
  have hs := rel.sky (X v) hv
  intro Qv l m u
  rw [← hw]
  constructor
  · intro h
    exact cal_atlasSame_trans ha hmap (hs.1 a e w l m u ((charts.1 _ _ _ _ _ _).mp h.symm))
  · intro h
    exact (charts.1 _ _ _ _ _ _).mpr (hs.2.1.1 l m u a e w
      (cal_atlasSame_trans ha (cal_atlasSame_symm ha h) hmap))

end Target

-- All three transverse coordinates vanish identically, including for
-- angles slightly beyond the compact model bidisc.
private theorem flatHit (c : Bool × Bool) (u : H3ModQ) :
    generationFlatToPhysical ![0,0,u 0,0,u 1] = ![0,0,0,-u 0,-u 1] ∧
    hitBase c (generationFlatToPhysical ![0,0,u 0,0,u 1]) = 0 := by
  constructor
  · simp [generationFlatToPhysical]
  · ext i
    simp [hitBase,generationFlatToPhysical]

private theorem flatHitAnalytic (u : H3ModQ) :
    AnalyticAt ℂ (fun v : H3ModQ => generationFlatToPhysical ![0,0,v 0,0,v 1]) u := by
  simp only [funext (fun v => (flatHit (false,false) v).1)]
  have h (j : Fin 2) : AnalyticAt ℂ (fun v : H3ModQ => v j) u :=
    (ContinuousLinearMap.proj (R := ℂ) j).analyticAt u
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const
  · exact (h 0).neg
  · exact (h 1).neg

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4000 in
/-- First invoke the local sky identification separately in every fibre,
at zero hit base. Recover the actual angle in any prescribed old chart
using separation, compactness and immersion. Restrict the resulting joint
germ and the original frames to a single product. -/
theorem S_9_12_mixed_mark_v1_projective_v1_v1
    (charts : T_4_2_sky_open_presentation)
    (compact : T_4_2_spin_sky_compact_homeomorph)
    (conv : T_6_3_tr3_p1p1_same_conv)
    (bridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (imm : T_d_1_analytic_immersion_adapted_chart)
    (separated : T_h_4c2d_h1_separated_germ_iff_retained_separation_v1_projective_v1)
    (supply : T_9_10_retained_original_operator_root_input_v1_projective_v1) :
    T_9_12_mixed_mark_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω R T G A φ γ center δ r H τH
    hsep hH hφ B K Q J
  refine ⟨?_,?_⟩
  · intro s hs
    obtain ⟨_,_,_,old,hold,_⟩ := supply F.base s hs
    exact ⟨old,hold⟩
  intro s₀ hs₀ hball P I z₀ hz₀ u₀ Z W read
  have hZ : Z u₀ = z₀ := by
    have hz : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0 := hz₀.1
    funext j
    fin_cases j
    · exact hz.1.symm
    · exact hz.2.1.symm
    · rfl
    · exact hz.2.2.symm
    · rfl
  let x : B × H3ModQ := (s₀,u₀)
  let X := fun p : B × H3ModQ => (p.1,(0 : MPt))
  let d := P.physicalChart I
  let w := fun v => generationFlatToPhysical (Z v)
  let R₀ := fun p : B × H3ModQ => (p.1,w p.2)
  have hX : AnalyticAt ℂ X x := analyticAt_fst.prod analyticAt_const
  have hR : AnalyticAt ℂ R₀ x := analyticAt_fst.prod
    ((flatHitAnalytic u₀).comp_of_eq (analyticAt_snd : AnalyticAt ℂ Prod.snd x) rfl)
  have hx := F.base.pointCore_center s₀ hs₀
  obtain ⟨S,hS,core,_,rel,_⟩ := bridge a Tin Rrad D L O sites F
  have hP : ∀ᶠ p in 𝓝 x, X p ∈ S :=
    hX.continuousAt.preimage_mem_nhds (hS.mem_nhds (core hx))
  have hnear : ∀ᶠ p in 𝓝 x, p.1 ∈ ball center δ ∧ ‖p.2 0‖ < 5/4 ∧ ‖p.2 1‖ < 5/4 := by
    have ho (j : Fin 2) : IsOpen {p : B × H3ModQ | ‖p.2 j‖ < 5/4} :=
      isOpen_lt ((continuous_apply j).comp continuous_snd).norm continuous_const
    have hB : ∀ᶠ p in 𝓝 x, p.1 ∈ ball center δ :=
      continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds hball)
    have h0 : ∀ᶠ p in 𝓝 x, ‖p.2 0‖ < 5/4 :=
      (ho 0).mem_nhds (show ‖x.2 0‖ < 5/4 from
        hz₀.2.1.trans_lt (by norm_num : (1 : ℝ) < 5/4))
    have h1 : ∀ᶠ p in 𝓝 x, ‖p.2 1‖ < 5/4 :=
      (ho 1).mem_nhds (show ‖x.2 1‖ < 5/4 from
        hz₀.2.2.trans_lt (by norm_num : (1 : ℝ) < 5/4))
    exact hB.and (h0.and h1)
  have small (u : H3ModQ) (h : ‖u 0‖ < 5/4 ∧ ‖u 1‖ < 5/4)
      (t : ℝ) (ht : 0 < t) :
      ‖hitBase d (w u)‖ < t ∧ ‖w u 3‖ < 3/2 ∧ ‖w u 4‖ < 3/2 := by
    change ‖hitBase d (generationFlatToPhysical ![0,0,u 0,0,u 1])‖ < t ∧ _
    refine ⟨by rw [(flatHit d u).2,norm_zero]; exact ht,?_,?_⟩
    · simpa [w,Z,generationFlatToPhysical] using h.1.trans (show (5:ℝ)/4 < 3/2 by norm_num)
    · simpa [w,Z,generationFlatToPhysical] using h.2.trans (show (5:ℝ)/4 < 3/2 by norm_num)
  have hex : ∀ᶠ p in 𝓝 x, ∃ b e z,
      AtlasSame (Q p.1).OY (Q p.1).phiY (W p) ((Q p.1).Q 0 b e z) := by
    filter_upwards [hnear] with p hp
    obtain ⟨t,ht,_,hl⟩ := hH.2.2.2.2.2.2.2.2.2.1 p.1 hp.1
    obtain ⟨b,e,z,he,_⟩ := hl d (w p.2) (small p.2 hp.2 t ht)
    have heq : φ (p.1,hitBase d (w p.2)) = 0 := by
      rw [show hitBase d (w p.2) = 0 from (flatHit d p.2).2,hφ p.1 hp.1]
    refine ⟨b,e,z,?_⟩
    rw [← heq]
    exact he
  obtain ⟨f,hf⟩ := hitGraph F rel charts x X W hP hex
  have atx := rel.atlas (X x) (core hx)
  have hW : W x = H s₀ d (generationFlatToPhysical z₀) := by
    change H s₀ d (generationFlatToPhysical (Z u₀)) = _
    rw [hZ]
  refine ⟨hZ,?_,?_⟩
  · obtain ⟨b,e,z,hz⟩ := charts.2.2.1 (f x)
    obtain ⟨i,q,hq,hl⟩ := F.base.whole_sky (X x) hx b e z
    obtain ⟨c,hc,hcore⟩ := F.base.rootCore_covers i (X x,q) hl
    obtain ⟨hx',hv⟩ := (F.base.rootCore_actual c hcore).2
    refine ⟨c,q,hcore,hx',hv,?_⟩
    have eq : skySpinChart ((Q s₀).modPatch (J.index c)).1
        ((Q s₀).modPatch (J.index c)).2 (q 0,q 1) = f x := by
      change J.index c = i at hc
      rw [hc]
      exact ((charts.1 _ _ _ _ _ _).mpr hq).symm.trans hz
    have he := (hf.self_of_nhds _ _ _).mp eq
    have info := oldChartInfo F c s₀ q hx' hv
    have hcoord := rsSameChart (opToCalibratedAffine (Q s₀)) atx (cal_atlasSame_symm atx he) (J.index c)
    change AtlasInChart (Q s₀).OY (H s₀ d (generationFlatToPhysical z₀)) (J.index c) ∧
      h912LegCoordV1 (Q s₀) (J.index c) (q 0,q 1) =
        atlasCoord (Q s₀).phiY (H s₀ d (generationFlatToPhysical z₀)) (J.index c)
    rw [← hW]
    exact ⟨hcoord.1.mp info.1,hcoord.2 info.1⟩
  intro c q₀ hc hq₀ hread j σ Rf
  let m := (Q s₀).Q 0 σ.1 σ.2 (q₀ 0,q₀ 1)
  have hread' : AtlasInChart (Q s₀).OY (W x) j ∧
      atlasCoord (Q s₀).phiY m j = atlasCoord (Q s₀).phiY (W x) j := by
    rw [hW]
    exact hread
  have hm : AtlasSame (Q s₀).OY (Q s₀).phiY (W x) m := by
    have hmj : AtlasSame (Q s₀).OY (Q s₀).phiY m (j,atlasCoord (Q s₀).phiY (W x) j) :=
      ⟨(oldChartInfo F c s₀ q₀ hc hq₀).1,hread'.2⟩
    have hwj : AtlasSame (Q s₀).OY (Q s₀).phiY (W x) (j,atlasCoord (Q s₀).phiY (W x) j) :=
      ⟨hread'.1,rfl⟩
    exact cal_atlasSame_trans atx hwj (cal_atlasSame_symm atx hmj)
  have home : skySpinChart σ.1 σ.2 (q₀ 0,q₀ 1) = f x := (hf.self_of_nhds _ _ _).mpr hm
  have hbig := hH.2.2.2.2.2.1 s₀ hball d (w u₀)
    (small u₀ hnear.self_of_nhds.2 r hH.2.2.1)
  let Y := fun p : B × H3ModQ => atlasCoord (Q p.1).phiY (W p) m.1
  have hY : AnalyticAt ℂ Y x := (hbig.2 m.1 hm.1).2.1.comp_of_eq hR rfl
  have vis : ∀ᶠ p in 𝓝 x, AtlasInChart (Q p.1).OY (W p) m.1 :=
    hR.continuousAt.eventually (hbig.2 m.1 hm.1).1
  have maps : ∀ᶠ p in 𝓝 x, ∀ b e z, skySpinChart b e z = f p →
      AtlasSame (Q p.1).OY (Q p.1).phiY (m.1,Y p) ((Q p.1).Q 0 b e z) := by
    filter_upwards [hf,hP,vis] with p hp hps hv
    intro b e z he
    have ha := rel.atlas (X p) hps
    exact cal_atlasSame_trans ha (cal_atlasSame_symm ha ⟨hv,rfl⟩) ((hp b e z).mp he)
  obtain ⟨g,hg,hg₀,hg'⟩ := readTarget F ((separated F).mp hsep) rel charts compact conv imm
    x X Y f σ.1 σ.2 (q₀ 0,q₀ 1) hx (core hx) hX hY home hm.2 maps
  let q := fun p => (![(g p).1,(g p).2] : H3ModQ)
  have hq : AnalyticAt ℂ q x := by
    refine AnalyticAt.pi fun i => ?_
    fin_cases i
    · exact analyticAt_fst.comp hg
    · exact analyticAt_snd.comp hg
  have heq : q x = q₀ := by
    unfold q
    rw [hg₀]
    funext i
    fin_cases i <;> rfl
  let l := fun p => (X p,q p)
  let v := fun p => (q p 0,q p 1)
  have hl : AnalyticAt ℂ l x := hX.prod hq
  have hw : l x ∈ J.X c ×ˢ J.V c := ⟨hc,by change q x ∈ J.V c; rwa [heq]⟩
  have hwin := hl.continuousAt.preimage_mem_nhds
    (((J.open_base c).prod (J.open_angle c)).mem_nhds hw)
  have hpatch : ∀ᶠ p in 𝓝 x, (Q p.1).modPatch j = σ :=
    hX.continuousAt.eventually (F.modPatch_locally_constant c (s₀,0) hc)
  let y := fun p : B × H3ModQ => h912LegCoordV1 (Q p.1) j (v p)
  have hagree : ∀ᶠ p in 𝓝 x,
      (p.1 ∈ ball center δ ∧ ‖p.2 0‖ < 5/4 ∧ ‖p.2 1‖ < 5/4) ∧
      l p ∈ J.X c ×ˢ J.V c ∧ (Q p.1).modPatch j = σ ∧
      AtlasSame (Q p.1).OY (Q p.1).phiY (W p) ((Q p.1).Q 0 σ.1 σ.2 (v p)) ∧
      AtlasInChart (Q p.1).OY (W p) j ∧
      AtlasInChart (Q p.1).OY ((Q p.1).Q 0 σ.1 σ.2 (v p)) j ∧
      y p = atlasCoord (Q p.1).phiY (W p) j ∧
      ∀ b e z, AtlasSame (Q p.1).OY (Q p.1).phiY (W p) ((Q p.1).Q 0 b e z) ↔
        P1P1Same b e z σ.1 σ.2 (v p) := by
    filter_upwards [hnear,hwin,hpatch,hf,hg',hP] with p hp hw' ht hfp hgp hps
    have hpq : skySpinChart σ.1 σ.2 (v p) = f p := hgp
    have hsame := (hfp _ _ _).mp hpq
    have hi := (oldChartInfo F c p.1 (q p) hw'.1 hw'.2).1
    change AtlasInChart (Q p.1).OY
      ((Q p.1).Q 0 ((Q p.1).modPatch j).1 ((Q p.1).modPatch j).2 (v p)) j at hi
    rw [ht] at hi
    have ha := rel.atlas (X p) hps
    have hcoord := rsSameChart (opToCalibratedAffine (Q p.1)) ha (cal_atlasSame_symm ha hsame) j
    refine ⟨hp,hw',ht,hsame,hcoord.1.mp hi,hi,?_,?_⟩
    · unfold y h912LegCoordV1
      rw [ht]
      exact hcoord.2 hi
    · intro b e z
      rw [← charts.1 b e z σ.1 σ.2 (v p),hpq]
      exact (hfp b e z).symm
  have hy : AnalyticAt ℂ y x := by
    have hy' : AnalyticAt ℂ (fun p : B × H3ModQ => atlasCoord (Q p.1).phiY (W p) j) x :=
      (hbig.2 j hread'.1).2.1.comp_of_eq hR rfl
    exact (analyticAt_congr (hagree.mono fun _ h => h.2.2.2.2.2.2.1)).mpr hy'
  obtain ⟨Δ,V₀,oΔ,hs,oV,hu,hsub⟩ := mem_nhds_prod_iff'.mp
    (hagree.and (hq.eventually_analyticAt.and (hl.eventually_analyticAt.and hy.eventually_analyticAt)))
  refine ⟨Δ,V₀,q,oΔ,hs,?_,oV,hu,?_,heq,fun _ h => (hsub h).2.1,
    fun _ h => (hsub h).2.2.2,?_,?_,?_,?_,?_⟩
  · intro s h
    exact (hsub (show (s,u₀) ∈ Δ ×ˢ V₀ from ⟨h,hu⟩)).1.1.1
  · intro u h
    exact (hsub (show (s₀,u) ∈ Δ ×ˢ V₀ from ⟨hs,h⟩)).1.1.2
  · intro p hp
    exact (F.base.skyFrame_joint c (l p) (hsub hp).1.2.1).comp_of_eq (hsub hp).2.2.1 rfl
  · intro p hp
    exact (Rf.line_analytic (l p) (hsub hp).1.2.1).comp_of_eq (hsub hp).2.2.1 rfl
  · intro p hp
    exact (Rf.relativeSquare_analytic (l p) (hsub hp).1.2.1).comp_of_eq (hsub hp).2.2.1 rfl
  · intro p hp
    have hp' : AnalyticAt ℂ X p := analyticAt_fst.prod analyticAt_const
    exact (Rf.baseFrame_analytic (X p) (hsub hp).1.2.1.1).comp_of_eq hp' rfl
  intro p hp M y' t
  obtain ⟨_,hw',ht,hsame,hi,hj,hy',hall⟩ := (hsub hp).1
  have info := oldChartInfo F c p.1 (q p) hw'.1 hw'.2
  refine ⟨hw'.1,hw'.2,ht,hsame,hi,hj,hy',hall,info.2.1,info.2.2,?_,
    Rf.relativeSquare_ne _ hw',Rf.baseFrame_ne _ hw'.1,?_⟩
  · let a := Rf.line (l p)
    intro h
    exact one_ne_zero (a.injective (show a 1 = a 0 from h.trans (map_zero a).symm))
  intro old hold
  obtain ⟨hindex,hbase,hangle,hstandard,hline,hsquare,hframe,_⟩ := hold
  have holdV : q p ∈ old.atlas.V c := by rw [hangle c]; exact hw'.2
  refine ⟨hindex c,(hbase c 0).mpr hw'.1,holdV,hstandard c 0,
    hline c 0 (q p),hsquare c 0 (q p),hframe c 0,?_⟩
  rw [hindex c]
  exact hy'

end ProjectiveTwistorEinsteinGerms.Cards
end
