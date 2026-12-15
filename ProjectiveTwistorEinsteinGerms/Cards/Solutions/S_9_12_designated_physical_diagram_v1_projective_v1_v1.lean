module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_designated_physical_diagram_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_immersion_adapted_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_diagram_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_raw_frame_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_physical_sky_angles_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set Filter Topology
open scoped Matrix

/-- H.1, H.4 and J.6. An original comparison on moving skies has a single
angular action, continuous at every retained direction. Every chart pair
at the graph gives a jointly analytic representative on an open product.
All these representatives induce the very same map of projective skies.
Only the target requires relative separation. The original map need be
read jointly only on the charts used at the retained incidence. -/
private def T_9_12_physical_sky_angles_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ ι' V' E' U' C' α' γ' : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    [Fintype ι'] [Fintype V'] [Fintype E'] [Fintype U'] [Fintype C'] [Fintype α'] [Fintype γ']
    {a a' : GenerationInput k} {Tin R Tin' R' : ℝ}
    {D : ConditionedDiagramData k V E U C} {D' : ConditionedDiagramData k V' E' U' C'}
    {L L' : GenerationParam k → ℂ → ℂ}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {O' : GenerationParam k → ℂ → IndependentOperatorTuple ι'}
    {sites sites' : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (F' : H1BoundedIndependentFamilyRelativeV2 (α := α') (β := γ') a' Tin' R' D' L' O' sites')
    (h : H1PassiveParameterV1 k → CalibratedAffineHom ι ι')
    (K : Set (H1PassivePointV1 k)),
    let B := H1PassivePointV1 k
    let X := fun s : B => (s.1,(h s.1).base s.2)
    let Q := fun s : B => O s.1.1 s.1.2
    let Q' := fun s : B => O' s.1.1 s.1.2
    let arrow := fun (s : B) a b z c d w =>
      AtlasMapsTo (Q s).OY (Q s).phiY (Q' s).OY (Q' s).phiY (h s.1).Vsrc (h s.1).f
        ((Q s).Q s.2 a b z) ((Q' s).Q (X s).2 c d w)
    K ⊆ F.base.pointCore → MapsTo X K F'.base.pointCore →
    IsH1SeparatedAtRetainedIncidenceV1Projective F' →
    (∀ s ∈ K, AnalyticAt ℂ (fun u : B => (h u.1).base u.2) s ∧
      (∀ᶠ u in 𝓝 s, IsAtlasMapOn (Q u).OY (Q u).phiY (Q' u).OY (Q' u).phiY
        (h u.1).Vsrc (h u.1).f ∧ ∀ a b z, ∃ c d w, arrow u a b z c d w) ∧
      ∀ a b z i j,
        let y := atlasCoord (Q s).phiY ((Q s).Q s.2 a b z) i
        AtlasInChart (Q s).OY ((Q s).Q s.2 a b z) i → y ∈ (h s.1).Vsrc i →
        AtlasInChart (Q' s).OY ((h s.1).f (i,y)) j →
        (∀ᶠ t : H1PassiveParameterV1 k × P9Pt in 𝓝 (s.1,y),
          t.2 ∈ (h t.1).Vsrc i ∧ AtlasInChart (O' t.1.1 t.1.2).OY ((h t.1).f (i,t.2)) j) ∧
        AnalyticAt ℂ (fun t : H1PassiveParameterV1 k × P9Pt =>
          atlasCoord (O' t.1.1 t.1.2).phiY ((h t.1).f (i,t.2)) j) (s.1,y)) →
    ∃ χ : B × SkySpinPoint → SkySpinPoint,
      (∀ s ∈ K, ∀ θ : SkySpinPoint, ContinuousAt χ (s,θ) ∧
        ∀ᶠ q in 𝓝 (s,θ), ∃ a b z c d w,
          skySpinChart a b z = q.2 ∧ skySpinChart c d w = χ q ∧ arrow q.1 a b z c d w) ∧
      (∀ s ∈ K, ∀ᶠ u in 𝓝 s, ∀ a b z c d w,
        skySpinChart c d w = χ (u,skySpinChart a b z) ↔ arrow u a b z c d w) ∧
      ∀ s ∈ K, ∀ (a b c d : Bool) (q r : H3ModQ),
        skySpinChart c d (r 0,r 1) = χ (s,skySpinChart a b (q 0,q 1)) →
        ∃ (Ω : Set B) (W : Set H3ModQ) (f : B → H3ModQ → H3ModQ),
          IsOpen Ω ∧ s ∈ Ω ∧ IsOpen W ∧ q ∈ W ∧ f s q = r ∧
          AnalyticOnNhd ℂ (fun u : B × H3ModQ => f u.1 u.2) (Ω ×ˢ W) ∧
          ∀ u ∈ Ω, ∀ z ∈ W,
            skySpinChart c d (f u z 0,f u z 1) = χ (u,skySpinChart a b (z 0,z 1)) ∧
            arrow u a b (z 0,z 1) c d (f u z 0,f u z 1)
end

-- Proof adapted from S_9_12_physical_sky_angles_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Set Filter Topology
open scoped Matrix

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

-- Equality on the projective sky is exactly equality of images
-- under the original physical map, regardless of its evaluation label.
private theorem sameImage (charts : T_4_2_sky_open_presentation)
    {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {s t : MPt} (h : CalibratedAffineHom ι κ)
    (ha : IsHoloAtlas 5 C.U C.O C.phi) (hb : IsHoloAtlas 5 D.U D.O D.phi)
    (hs : IsSkyAt C.O C.phi C.alpha C.c C.Q s)
    (ht : IsSkyAt D.O D.phi D.alpha D.c D.Q t)
    (hm : IsAtlasMapOn C.O C.phi D.O D.phi h.Vsrc h.f)
    {a b c d a' b' c' d' : Bool} {z w z' w' : ℂ × ℂ}
    (ez : skySpinChart a b z = skySpinChart a' b' z')
    (m : AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f (C.Q s a b z) (D.Q t c d w)) :
    skySpinChart c' d' w' = skySpinChart c d w ↔
      AtlasMapsTo C.O C.phi D.O D.phi h.Vsrc h.f (C.Q s a' b' z') (D.Q t c' d' w') := by
  obtain ⟨p,hp,hv,hj⟩ := m
  have he := hs.1 _ _ _ _ _ _ ((charts.1 _ _ _ _ _ _).mp ez.symm)
  have hp' := cal_atlasSame_trans ha he hp
  constructor
  · intro e
    have hw := ht.1 _ _ _ _ _ _ ((charts.1 _ _ _ _ _ _).mp e.symm)
    exact ⟨p,hp',hv,cal_atlasSame_trans hb hj hw⟩
  · rintro ⟨p',hq,hv',hj'⟩
    have hpp := cal_atlasSame_trans ha (cal_atlasSame_symm ha hq) hp'
    have hf := hm.1 _ _ hv' hv hpp
    exact (charts.1 _ _ _ _ _ _).mpr (ht.2.1.1 _ _ _ _ _ _
      (cal_atlasSame_trans hb (cal_atlasSame_symm hb hj') (cal_atlasSame_trans hb hf hj)))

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

end Target

/-- Choose one point of the quotient wherever the original graph exists.
Prove uniqueness before passing to local coordinates. At a retained point
separation prevents escape to another branch of the target sky, so the
analytic local left inverse reads that same quotient-valued function. -/
private theorem S_9_12_physical_sky_angles_v1_projective_v1_v1
    (charts : T_4_2_sky_open_presentation)
    (compact : T_4_2_spin_sky_compact_homeomorph)
    (conv : T_6_3_tr3_p1p1_same_conv)
    (bridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (imm : T_d_1_analytic_immersion_adapted_chart) :
    T_9_12_physical_sky_angles_v1_projective_v1 := by
  classical
  intro k ι V E U C α γ ι' V' E' U' C' α' γ' _ _ _ _ _ _ _ _ _ _ _ _ _ _
    a a' Tin R Tin' R' D D' L L' O O' sites sites' F F' h K B X Q Q' arrow hK hK' sep input
  obtain ⟨P,oP,core,_,rel,_⟩ := bridge a Tin R D L O sites F
  obtain ⟨T,oT,core',_,tgt,_⟩ := bridge a' Tin' R' D' L' O' sites' F'
  let R₀ := fun (q : B × SkySpinPoint) (t : SkySpinPoint) =>
    ∃ a b z c d w, skySpinChart a b z = q.2 ∧ skySpinChart c d w = t ∧ arrow q.1 a b z c d w
  let χ := fun q => if h : ∃ t, R₀ q t then h.choose else skySpinChart false false (0,0)
  have spec (q) (h : ∃ t, R₀ q t) : R₀ q (χ q) := by
    unfold χ
    rw [dite_eq_left h]
    exact h.choose_spec
  have anX (s : B) (hs : s ∈ K) : AnalyticAt ℂ X s :=
    analyticAt_fst.prod (input s hs).1
  have good (s : B) (hs : s ∈ K) : ∀ᶠ u in 𝓝 s, u ∈ P ∧ X u ∈ T ∧
      IsAtlasMapOn (Q u).OY (Q u).phiY (Q' u).OY (Q' u).phiY (h u.1).Vsrc (h u.1).f ∧
      (∀ a b z, ∃ c d w, arrow u a b z c d w) ∧
      ∀ a b z c d w, skySpinChart c d w = χ (u,skySpinChart a b z) ↔ arrow u a b z c d w := by
    filter_upwards [oP.mem_nhds (core (hK hs)),
      (anX s hs).continuousAt.preimage_mem_nhds (oT.mem_nhds (core' (hK' hs))),
      (input s hs).2.1] with u hu ht hm
    refine ⟨hu,ht,hm.1,hm.2,?_⟩
    intro a b z c d w
    obtain ⟨e,f,v,hv⟩ := hm.2 a b z
    obtain ⟨a',b',z',e',f',v',hz',hv',hr⟩ :=
      spec (u,skySpinChart a b z) ⟨_,a,b,z,e,f,v,rfl,rfl,hv⟩
    rw [← hv']
    exact sameImage charts (C := opToCalibratedAffine (Q u)) (D := opToCalibratedAffine (Q' u))
      (h u.1) (rel.atlas u hu) (tgt.atlas (X u) ht) (rel.sky u hu) (tgt.sky (X u) ht)
      hm.1 hz' hr
  have gr (s : B) (hs : s ∈ K) : ∀ᶠ u in 𝓝 s, ∀ a b z c d w,
      skySpinChart c d w = χ (u,skySpinChart a b z) ↔ arrow u a b z c d w :=
    (good s hs).mono fun _ hu => hu.2.2.2.2
  have loc (s : B) (hs : s ∈ K) (a b : Bool) (z : ℂ × ℂ) (c d : Bool) (w : ℂ × ℂ)
      (hw : skySpinChart c d w = χ (s,skySpinChart a b z)) :
      ∃ g : B × (ℂ × ℂ) → ℂ × ℂ, AnalyticAt ℂ g (s,z) ∧ g (s,z) = w ∧
        ∀ᶠ u in 𝓝 (s,z), skySpinChart c d (g u) = χ (u.1,skySpinChart a b u.2) := by
    let m := (Q' s).Q (X s).2 c d w
    obtain ⟨⟨i,v⟩,hp,hv,hf⟩ := ((gr s hs).self_of_nhds a b z c d w).mp hw
    let y := fun u : B × (ℂ × ℂ) =>
      atlasCoord (Q u.1).phiY ((Q u.1).Q u.1.2 a b u.2) i
    have hy₀ : y (s,z) = v := hp.2
    have hfc : AtlasSame (Q' s).OY (Q' s).phiY ((h s.1).f (i,y (s,z))) m := by
      rw [hy₀]; exact hf
    have hvc : y (s,z) ∈ (h s.1).Vsrc i := by rw [hy₀]; exact hv
    obtain ⟨hnear,han⟩ := (input s hs).2.2 a b z i m.1 hp.1 hvc hfc.1
    obtain ⟨hW,hA⟩ := rsAngularReads _ _ _ _ rel
    have hs' : (s,z) ∈ h1ActualAffineSkyWindowV1 P
        (fun u => opToCalibratedAffine (Q u)) Prod.snd a b i := ⟨core (hK hs),hp.1⟩
    have hy : AnalyticAt ℂ y (s,z) := hA _ _ _ _ hs'
    let l := fun u : B × (ℂ × ℂ) => (u.1.1,y u)
    let Y := fun u : B × (ℂ × ℂ) =>
      atlasCoord (Q' u.1).phiY ((h u.1.1).f (i,y u)) m.1
    have hl : AnalyticAt ℂ l (s,z) := (analyticAt_fst.comp analyticAt_fst).prod hy
    have hY : AnalyticAt ℂ Y (s,z) := han.comp_of_eq hl rfl
    refine readTarget F' sep tgt charts compact conv imm (s,z) (fun u => X u.1)
      Y (fun u => χ (u.1,skySpinChart a b u.2)) c d w (hK' hs) (core' (hK' hs))
      ((anX s hs).comp_of_eq (analyticAt_fst : AnalyticAt ℂ Prod.fst (s,z)) rfl) hY hw hfc.2 ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds (good s hs),
      (hW a b i).mem_nhds hs',hl.continuousAt.preimage_mem_nhds hnear] with u hu hu' hl'
    intro a' b' z' eq
    have hA' := rel.atlas u.1 hu.1
    have hB' := tgt.atlas (X u.1) hu.2.1
    obtain ⟨p,hp',hv',hf'⟩ := (hu.2.2.2.2 a b u.2 a' b' z').mp eq
    have hh : AtlasSame (Q u.1).OY (Q u.1).phiY ((Q u.1).Q u.1.2 a b u.2) (i,y u) :=
      ⟨hu'.2,rfl⟩
    have same := cal_atlasSame_trans hA' (cal_atlasSame_symm hA' hh) hp'
    have ff := hu.2.2.1.1 _ _ hl'.1 hv' same
    have hy' : AtlasSame (Q' u.1).OY (Q' u.1).phiY ((h u.1.1).f (i,y u)) (m.1,Y u) :=
      ⟨hl'.2,rfl⟩
    exact cal_atlasSame_trans hB' (cal_atlasSame_symm hB' hy') (cal_atlasSame_trans hB' ff hf')
  refine ⟨χ,?_,gr,?_⟩
  · intro s hs θ
    constructor
    · obtain ⟨a,b,z,rfl⟩ := charts.2.2.1 θ
      obtain ⟨c,d,w,hw⟩ := charts.2.2.1 (χ (s,skySpinChart a b z))
      obtain ⟨g,hg,_,he⟩ := loc s hs a b z c d w hw
      let l := Prod.map (id : B → B) (skySpinChart a b)
      have ho : IsOpenMap l := IsOpenMap.id.prodMap (angularOpen charts conv a b)
      have hc : ContinuousAt (χ ∘ l) (s,z) :=
        ((charts.2.1 c d).continuousAt.comp hg.continuousAt).congr he
      exact (show Tendsto χ (map l (𝓝 (s,z))) (𝓝 (χ (s,skySpinChart a b z))) from
        (tendsto_map'_iff).mpr hc).mono_left (ho.nhds_le _)
    · filter_upwards [continuousAt_fst.preimage_mem_nhds (gr s hs)] with u hu
      obtain ⟨a,b,z,ez⟩ := charts.2.2.1 u.2
      obtain ⟨c,d,w,ew⟩ := charts.2.2.1 (χ u)
      exact ⟨a,b,z,c,d,w,ez,ew,(hu a b z c d w).mp (by rw [ez]; exact ew)⟩
  · intro s hs a b c d q r hw
    obtain ⟨g,hg,he,hnear⟩ := loc s hs a b (q 0,q 1) c d (r 0,r 1) hw
    let read := fun u : B × H3ModQ => (u.1,(u.2 0,u.2 1))
    let f := fun (u : B) (v : H3ModQ) => (![ (g (read (u,v))).1,(g (read (u,v))).2 ] : H3ModQ)
    have hr : AnalyticAt ℂ read (s,q) := by
      have hp (i : Fin 2) : AnalyticAt ℂ (fun u : B × H3ModQ => u.2 i) (s,q) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt q).comp_of_eq
          (analyticAt_snd : AnalyticAt ℂ Prod.snd (s,q)) rfl
      exact analyticAt_fst.prod ((hp 0).prod (hp 1))
    have hf : AnalyticAt ℂ (fun u : B × H3ModQ => f u.1 u.2) (s,q) := by
      have ha := hg.comp_of_eq hr rfl
      refine AnalyticAt.pi fun i => ?_
      fin_cases i
      · exact analyticAt_fst.comp ha
      · exact analyticAt_snd.comp ha
    have hf₀ : f s q = r := by
      change (![ (g (s,(q 0,q 1))).1,(g (s,(q 0,q 1))).2 ] : H3ModQ) = r
      rw [he]
      funext i
      fin_cases i <;> rfl
    have hnear' := hr.continuousAt.eventually hnear
    have hgr : ∀ᶠ u : B × H3ModQ in 𝓝 (s,q), ∀ a b z c d w,
        skySpinChart c d w = χ (u.1,skySpinChart a b z) ↔ arrow u.1 a b z c d w :=
      (continuousAt_fst : ContinuousAt Prod.fst (s,q)).eventually (gr s hs)
    obtain ⟨Ω,W,ho,hΩ,hw,hq,hsub⟩ :=
      mem_nhds_prod_iff'.mp (hf.eventually_analyticAt.and (hgr.and hnear'))
    refine ⟨Ω,W,f,ho,hΩ,hw,hq,hf₀,fun _ h => (hsub h).1,?_⟩
    intro u hu v hv
    obtain ⟨_,h1,h2⟩ := hsub (show (u,v) ∈ Ω ×ˢ W from ⟨hu,hv⟩)
    exact ⟨h2,(h1 a b _ c d _).mp h2⟩


end ProjectiveStep0
end

-- Proof adapted from S_9_12_designated_physical_diagram_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

set_option maxHeartbeats 2400000 in
/-- The two consecutive prefix values give both core memberships for
the original edge, also away from the origin. Read all angles of that
edge in one application of the incidence result. Use this choice in the
path refinement for every later restriction of the same vertex charts.
Pointwise existence of normalized frames does not prescribe a spin. -/
private theorem S_9_12_designated_physical_diagram_v1_projective_v1_v1
    (realized : T_9_12_realized_diagram_v1_projective_v1)
    (angles : T_9_12_physical_sky_angles_v1_projective_v1)
    (frame : T_9_12_raw_frame_v1) : T_9_12_designated_physical_diagram_v1_projective_v1 := by
  intro Can β shared k V ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G
    Z E U J I _ _ _ _ _ D hD ha Ω n v t K h A hK hadm hread X Y sites
  have diagram := realized Can β shared (V := V) (ι := ι) (α := α) (γ := γ)
    (V₀ := V₀) (E₀ := E₀) (U₀ := U₀) (C₀ := C₀) (R := R) (D₀ := D₀)
    (L := L) (G := G) D hD ha n v t K h A hK hadm hread
  refine ⟨diagram.1, ?_⟩
  intro F hsep
  obtain ⟨Nwin, W, covered⟩ := diagram.2 F hsep
  have core := covered.2.2.1
  obtain ⟨b, common⟩ := covered.2.2.2
  refine ⟨Nwin, W, covered.1, covered.2.1, core, b, common.1, common.2.1, ?_⟩
  intro Parent
  refine ⟨?_, ?_⟩
  · intro u s hs Z₀ hz
    have fibre := (F u).base.fibre s.1
      ((F u).base.pointParent_subset ((F u).base.pointCore_subset hs)).1
    have data := hz.2.2.2.2
    exact frame fibre Z₀ hz.1 hz.2.1 hz.2.2.2.1 data.1 data.2.1 data.2.2.1
      data.2.2.2 s.2 hz.2.2.1
  intro edge nextPt pointObj graph geo
  have src (j : I) (i : Fin (n j)) : edge j i ⊆ (F (v j i.castSucc)).base.pointCore := by
    rintro _ ⟨y, hy, rfl⟩
    exact (core j y hy i.castSucc).1
  have tgt (j : I) (i : Fin (n j)) :
      MapsTo (nextPt j i) (edge j i) (F (v j i.succ)).base.pointCore := by
    rintro _ ⟨y, hy, rfl⟩
    -- The successor of j6ePathBase is composition with this arrow.
    change Y j i.succ y ∈ (F (v j i.succ)).base.pointCore
    exact (core j y hy i.succ).1
  let action := fun j (i : Fin (n j)) => angles (F (v j i.castSucc)) (F (v j i.succ))
    (h j i) (edge j i) (src j i) (tgt j i) (hsep (v j i.succ)) (geo j i)
  let χ := fun j (i : Fin (n j)) => (action j i).choose
  refine ⟨χ, fun j i => ⟨src j i, tgt j i, (action j i).choose_spec⟩, ?_⟩
  intro op
  have joint := common.2.2 op
  refine ⟨joint.1, ?_⟩
  intro inc S A₀ B Y₀
  obtain ⟨N, idx, charts⟩ := joint.2 inc
  refine ⟨N, idx, ?_⟩
  intro Tag win e
  obtain ⟨z, Gv, Hv, Bi, Iv, Ωv, St, Ss, Rv, chartData⟩ := charts
  refine ⟨z, Gv, Hv, Bi, Iv, Ωv, St, Ss, Rv, ?_⟩
  intro C
  refine ⟨chartData.1, ?_⟩
  intro Pv Qv R₀ hP hQ hR
  obtain ⟨m, tiles, tag, pt₀, center₀, vertex⟩ := chartData.2 Pv Qv R₀ hP hQ hR
  obtain ⟨pick, path⟩ := vertex.2
  refine ⟨m, tiles, tag, pt₀, center₀, vertex.1, pick, path.1, ?_⟩
  exact path.2 χ (fun j i y hy θ => (action j i).choose_spec.1
    (Y j i.castSucc y) ⟨y,hy,rfl⟩ θ)


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_designated_physical_diagram_v1_projective_v1_v1
    (arg0 : T_4_2_sky_open_presentation)
    (arg1 : T_4_2_spin_sky_compact_homeomorph)
    (arg2 : T_6_3_tr3_p1p1_same_conv)
    (arg3 : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (arg4 : T_d_1_analytic_immersion_adapted_chart)
    (arg5 : T_9_12_realized_diagram_v1_projective_v1)
    (arg6 : T_9_12_raw_frame_v1) :
    T_9_12_designated_physical_diagram_v1_projective_v1 := by
  have aux0 : T_9_12_physical_sky_angles_v1_projective_v1 := @ProjectiveStep0.S_9_12_physical_sky_angles_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3) (@arg4)
  exact @ProjectiveStep1.S_9_12_designated_physical_diagram_v1_projective_v1_v1 (@arg5) (@aux0) (@arg6)

end ProjectiveTwistorEinsteinGerms.Cards
end
