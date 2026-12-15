module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_polarization_application_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_five_point_polarization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set Filter
open scoped Topology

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

private theorem rsPhysicalDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : (E × MPt) × (ℂ × ℂ) → (Fin 5 → ℂ)) (p : (E × MPt) × (ℂ × ℂ))
    (h : DifferentiableAt ℂ f p) (v : MPt) :
    fderiv ℂ (fun x : MPt => f ((p.1.1,x),p.2)) p.1.2 v = fderiv ℂ f p ((0,v),0) := by
  let L₁ : MPt →L[ℂ] E × MPt := (0 : MPt →L[ℂ] E).prod (ContinuousLinearMap.id ℂ MPt)
  let L : MPt →L[ℂ] (E × MPt) × (ℂ × ℂ) := L₁.prod 0
  have h₁ : HasFDerivAt (fun x : MPt => (p.1.1,x)) L₁ p.1.2 :=
    (hasFDerivAt_const p.1.1 p.1.2).prodMk (hasFDerivAt_id p.1.2)
  have hSlice : HasFDerivAt (fun x : MPt => ((p.1.1,x),p.2)) L p.1.2 :=
    h₁.prodMk (hasFDerivAt_const p.2 p.1.2)
  have hc := h.hasFDerivAt.comp p.1.2 hSlice
  exact congrArg (fun D : MPt →L[ℂ] (Fin 5 → ℂ) => D v) hc.fderiv

theorem S_h_1_relative_sky_polarization_application_v1_v1
    (hFive : T_h_1_actual_five_point_polarization_v1) (hOsgood : T_holo_osgood) :
    T_h_1_relative_sky_polarization_application_v1 := by
  intro E ι _ _ _ B P C Qh h p₀ hp₀ C' site
  let W := h1ActualAffineSkyWindowV1 P C' site
  let y := fun a b i (p : (E × MPt) × (ℂ × ℂ)) => atlasCoord (C p.1.1).phi ((C p.1.1).Q p.1.2 a b p.2) i
  have ⟨hW,hY⟩ := rsAngularReads B P C Qh h
  have yChart a b i p (hp : p ∈ W a b i) :
      (p.1.1,y a b i p) ∈ h1RelativeContactChartV1 B C i := by
    have hAtl := h.atlas p.1 hp.1
    let q := (C p.1.1).Q p.1.2 a b p.2
    have hb : y a b i p ∈ (C p.1.1).O i q.1 := hAtl.2.2.2.2.1 q.1 i hp.2
    exact ⟨(h.parent hp.1).1,(hAtl.2.1 i q.1).2 hb⟩
  have yOv a b i j p (hi : p ∈ W a b i) (hj : p ∈ W a b j) :
      (p.1.1,y a b i p) ∈ h1RelativeContactOverlapV1 B C i j := by
    have hs : AtlasSame (C p.1.1).O (C p.1.1).phi ((C p.1.1).Q p.1.2 a b p.2) (i,y a b i p) :=
      ⟨hi.2,rfl⟩
    exact ⟨(h.parent hi.1).1,(rsSameChart (C p.1.1) (h.atlas p.1 hi.1) hs j).1.mp hj.2⟩
  have hYa a b i p (hp : p ∈ W a b i) :
      AnalyticAt ℂ (fun q : (E × MPt) × (ℂ × ℂ) => (q.1.1,y a b i q)) p :=
    (analyticAt_fst.comp analyticAt_fst).prod (hY a b i p hp)
  have hK a b i k : AnalyticOnNhd ℂ (fun p => h1SkyKodRowV1 C' site a b i p k) (W a b i) := by
    apply hOsgood _ _ _ (hW a b i)
    let v : MPt := Pi.single k 1
    let read (p : (E × MPt) × (ℂ × ℂ)) :=
      (C p.1.1).alpha i (y a b i p) (fderiv ℂ (y a b i) p ((0,v),0))
    have eq p (hp : p ∈ W a b i) : h1SkyKodRowV1 C' site a b i p k = read p := by
      change (C p.1.1).alpha i (y a b i p) (fderiv ℂ (fun x : MPt => y a b i ((p.1.1,x),p.2)) p.1.2 v) = read p
      rw [rsPhysicalDerivative (y a b i) p (hY a b i p hp).differentiableAt v]
    intro p hp
    have hα := (h.alpha_an i _ (yChart a b i p hp)).comp_of_eq (hYa a b i p hp) rfl
    have hDiff := (hY a b i).fderiv p hp
    have hD := ((ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) (((0,v),0) : (E × MPt) × (ℂ × ℂ))).analyticAt _).comp hDiff
    have hRead : DifferentiableAt ℂ read p := hα.differentiableAt.clm_apply hD.differentiableAt
    exact (hRead.congr_of_eventuallyEq (Filter.Eventually.mono ((hW a b i).mem_nhds hp) eq)).differentiableWithinAt
  have hA a b i j :
      DifferentiableOn ℂ (fun p : (E × MPt) × (ℂ × ℂ) => (C p.1.1).a i j (y a b i p)) (W a b i ∩ W a b j) :=
    fun p hp => ((h.shift_an i j _ (yOv a b i j p hp.1 hp.2)).comp_of_eq (hYa a b i p hp.1) rfl).differentiableAt.differentiableWithinAt
  let corner (j : Index) := ((C p₀.1).Q p₀.2 (decide (j.1 = 1)) (decide (j.2 = 1)) (0,0)).1
  let ref := ((C p₀.1).Q p₀.2 false false (1,1)).1
  let Mc (j : Index) : Set (E × MPt) :=
    (fun p => (p,((0,0) : ℂ × ℂ))) ⁻¹' W (decide (j.1 = 1)) (decide (j.2 = 1)) (corner j)
  let Mr : Set (E × MPt) := (fun p => (p,((1,1) : ℂ × ℂ))) ⁻¹' W false false ref
  let P' : Set (E × MPt) := (⋂ j, Mc j) ∩ Mr
  have hPo : IsOpen P' :=
    (isOpen_iInter_of_finite fun j => (hW _ _ _).preimage (continuous_id.prodMk continuous_const)).inter
      ((hW _ _ _).preimage (continuous_id.prodMk continuous_const))
  have own a b z : AtlasInChart (C p₀.1).O ((C p₀.1).Q p₀.2 a b z) (((C p₀.1).Q p₀.2 a b z).1) :=
    ((h.sky p₀ hp₀).1 a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
  have hPc : p₀ ∈ P' := ⟨mem_iInter.mpr (fun _ => ⟨hp₀,own _ _ _⟩),hp₀,own _ _ _⟩
  have hPP : P' ⊆ P := fun _ hp => hp.2.1
  let W' := h1ActualAffineSkyWindowV1 P' C' site
  have hWsub a b i : W' a b i ⊆ W a b i := fun _ hp => ⟨hPP hp.1,hp.2⟩
  have hWo a b i : IsOpen (W' a b i) := by
    rw [show W' a b i = (Prod.fst ⁻¹' P') ∩ W a b i from
      Set.ext fun p => ⟨fun hp => ⟨hp.1,hWsub a b i hp⟩,fun hp => ⟨hp.1,hp.2.2⟩⟩]
    exact (hPo.preimage continuous_fst).inter (hW a b i)
  have hCorners s (hs : s ∈ P') j : (s,(0,0)) ∈ W' (decide (j.1 = 1)) (decide (j.2 = 1)) (corner j) :=
    ⟨hs,((mem_iInter.mp hs.1 j) : s ∈ Mc j).2⟩
  have hRef s (hs : s ∈ P') : (s,(1,1)) ∈ W' false false ref := ⟨hs,hs.2.2⟩
  have hK' a b i k := (hK a b i k).mono (hWsub a b i)
  obtain ⟨_,hμ,_,hLift⟩ := hFive P' C' site corner ref hPo (fun s hs => h.atlas s (hPP hs))
    (fun s hs => h.sky s (hPP hs)) hWo hCorners hRef hK'
  obtain ⟨hInput,T,hT,hAt,hEq,_⟩ := hLift (fun s hs => h.torsor s (hPP hs))
    (fun a b i j => (hA a b i j).mono (inter_subset_inter (hWsub a b i) (hWsub a b j)))
  exact ⟨P',corner,ref,hPo,hPc,hPP,hCorners,hRef,hK',hμ,hInput,T,hT,hAt,hEq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
