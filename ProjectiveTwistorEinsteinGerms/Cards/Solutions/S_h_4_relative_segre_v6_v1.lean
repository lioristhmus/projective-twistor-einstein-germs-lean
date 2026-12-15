module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_segre_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_polarization_application_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_analytic_linear_observation_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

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

variable {ι E : Type}
private abbrev H4RelZ := ℂ × ℂ
private abbrev h4relPhi (s : CalibratedAffineTuple ι) := s.phi
private abbrev h4relO (s : CalibratedAffineTuple ι) := s.O
private abbrev h4relQ (s : CalibratedAffineTuple ι) := s.Q
private abbrev h4relAlpha (s : CalibratedAffineTuple ι) := s.alpha
private abbrev h4relC (s : CalibratedAffineTuple ι) := s.c
private abbrev h4relCoord (s : CalibratedAffineTuple ι) (x : MPt) (a b : Bool) (z : H4RelZ) (i : ι) :=
  atlasCoord s.phi (s.Q x a b z) i
private abbrev h4relSees (s : CalibratedAffineTuple ι) (x : MPt) (a b : Bool) (z : H4RelZ) (i : ι) :=
  AtlasInChart s.O (s.Q x a b z) i

private abbrev J := FixedTangent.Index
private abbrev Kod (s : CalibratedAffineTuple ι) (x : MPt) (a b : Bool) (z : H4RelZ) (i : ι) (v : MPt) :=
  skyKod (h4relPhi s) (h4relAlpha s) (h4relQ s) x v a b z i

private def K (s : CalibratedAffineTuple ι) (x : MPt) (a b : Bool) (z : H4RelZ) (i : ι) : MPt →L[ℂ] ℂ :=
  (h4relAlpha s i (h4relCoord s x a b z i)).comp
    (fderiv ℂ (fun y : MPt => h4relCoord s y a b z i) x)

private theorem linearSum (B : MPt →L[ℂ] ℂ) (v : MPt) :
    (∑ j, B (Pi.single j 1) * v j) = B v := by
  have e : ∑ j, v j • Pi.single j (1 : ℂ) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = B (∑ j, v j • Pi.single j (1 : ℂ)) := by
        simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := congrArg B e

private def flag (n : SpinIndex) := decide (n = 1)
private theorem corner (d : J) (v : MPt) :
    (∑ p, nullDir (flag d.1,flag d.2) 0 p * v p) = v d := by
  have ef (s : SpinIndex) : p1Hat (flag s) = s := by fin_cases s <;> rfl
  have nd (p : J) : nullDir (flag d.1,flag d.2) 0 p = if p = d then 1 else 0 := by
    simp only [nullDir,p1Spinor,ef,Prod.fst_zero,Prod.snd_zero,Prod.ext_iff]
    split_ifs <;> simp_all
  simp [nd]

private theorem diagonal (v : MPt) :
    (∑ p, nullDir (false,false) (1,1) p * v p) = ∑ p, v p := by
  simp [nullDir,p1Spinor]

private abbrev AtSky (s : CalibratedAffineTuple ι) (x : MPt) :=
  IsSkyAt (h4relO s) (h4relPhi s) (h4relAlpha s) (h4relC s) (h4relQ s) x

private def row (s : CalibratedAffineTuple ι) (x : MPt) (i : J → ι) (i₀ : ι)
    (m d : J) : MPt →L[ℂ] ℂ :=
  if d = m then K s x false false (1,1) i₀
  else K s x (flag d.1) (flag d.2) 0 (i d)

private theorem recoverRows (seg : T_4_3_sky_segre_frame)
    (s : CalibratedAffineTuple ι) (x : MPt) (i : J → ι) (i₀ : ι)
    (sk : AtSky s x)
    (hi : ∀ d : J, h4relSees s x (flag d.1) (flag d.2) 0 (i d))
    (hi₀ : h4relSees s x false false (1,1) i₀) :
    (∀ m v, (∀ d, row s x i i₀ m d v = 0) → v = 0) ∧
    ∃ R : J → MPt, (∀ m d, row s x i i₀ m d (R m) = if d = m then 1 else 0) ∧
      ∀ a b z j, h4relSees s x a b z j → ∃ c : ℂ, c ≠ 0 ∧
        ∀ m, Kod s x a b z j (R m) = c * nullDir (a,b) z m := by
  obtain ⟨L,t,_,nt,eq⟩ := seg ι _ _ _ _ _ x sk
  let r := t false false (1,1) i₀
  have nr : r ≠ 0 := nt _ _ _ _ hi₀
  have e (m d : J) (v : MPt) :
      row s x i i₀ m d (L v) =
        if d = m then r * ∑ p, v p else t (flag d.1) (flag d.2) 0 (i d) * v d := by
    unfold row
    split
    · exact (eq v _ _ _ _ hi₀).trans (congrArg (r * ·) (diagonal v))
    · exact (eq v _ _ _ _ (hi d)).trans (congrArg (_ * ·) (corner d v))
  constructor
  · intro m w h
    obtain ⟨v,rfl⟩ := L.surjective w
    have off (d) (hd : d ≠ m) : v d = 0 := by
      have h' := h d
      rw [e,ite_eq_right hd] at h'
      exact (mul_eq_zero.mp h').resolve_left (nt _ _ _ _ (hi d))
    have hm := h m
    rw [e,ite_eq_left rfl,Finset.sum_eq_single m (fun d _ hd => off d hd)
      (by simp)] at hm
    have hv : v = 0 := by
      funext d
      by_cases hd : d = m
      · subst d
        exact (mul_eq_zero.mp hm).resolve_left nr
      exact off d hd
    rw [hv,map_zero]
  · refine ⟨fun m => L (Pi.single m r⁻¹),?_,?_⟩
    · intro m d
      rw [e]
      split
      · simp [Pi.single_apply,nr]
      · rename_i hd
        simp [hd]
    · intro a b z j hj
      refine ⟨t a b z j * r⁻¹,mul_ne_zero (nt _ _ _ _ hj) (inv_ne_zero nr),?_⟩
      intro m
      refine (eq (Pi.single m r⁻¹) a b z j hj).trans ?_
      simp [Pi.single_apply,mul_comm,mul_assoc]

theorem S_h_4_relative_segre_v6_v1
    (polar : T_h_1_relative_sky_polarization_application_v1)
    (seg : T_4_3_sky_segre_frame) (lin : T_4_3_analytic_linear_observation_v4) :
    T_h_4_relative_segre_v6 := by
  intro E ι _ _ _ B P S Qh h o ho C W
  obtain ⟨P',i,i₀,_,hin,_,hi,hi₀,han,_⟩ := polar B P S Qh h o ho
  obtain ⟨op,an⟩ := rsAngularReads B P S Qh h
  have ko (a b z i) (hi : h4relSees (S o.1) o.2 a b z i) (v : MPt) :
      AnalyticAt ℂ (fun w : (E × MPt) × H4RelZ => K (S w.1.1) w.1.2 a b w.2 i v) (o,z) := by
    have eq : (fun w : (E × MPt) × H4RelZ => K (S w.1.1) w.1.2 a b w.2 i v) =
        fun w => ∑ j, K (S w.1.1) w.1.2 a b w.2 i (Pi.single j 1) * v j :=
      funext fun _ => (linearSum _ _).symm
    rw [eq]
    exact Finset.analyticAt_fun_sum _ fun j _ =>
      (han a b i j (o,z) ⟨hin,hi⟩).mul analyticAt_const
  refine ⟨fun a b z i h' => ⟨(op a b i).mem_nhds h', an a b i _ h',ko a b z i h'.2⟩,?_⟩
  have sk := h.sky o ho
  have hi := fun d => (hi o hin d).2
  have hi₀ := (hi₀ o hin).2
  let A (m d : J) (t : (E × MPt)) := row (S t.1) t.2 i i₀ m d
  let b (m d : J) (_ : (E × MPt)) : ℂ := if d = m then 1 else 0
  have chooseR (m : J) : ∃ R : (E × MPt) → MPt, AnalyticAt ℂ R o ∧
      ∀ᶠ t in 𝓝 o, ∀ v, (∀ d, A m d t v = b m d t) → R t = v := by
    apply lin (ι := J) (J := J) o (fun d t j => A m d t (Pi.single j 1)) (b m)
      (fun t v => ∀ d, A m d t v = b m d t)
    · intro d j
      by_cases hd : d = m
      · simp only [A,row,ite_eq_left hd]
        exact (ko _ _ _ _ hi₀ (Pi.single j 1)).comp_of_eq
          (show AnalyticAt ℂ (fun t : (E × MPt) => (t,((1,1) : H4RelZ))) o from
            analyticAt_id.prod analyticAt_const) rfl
      · simp only [A,row,ite_eq_right hd]
        exact (ko _ _ _ _ (hi d) (Pi.single j 1)).comp_of_eq
          (show AnalyticAt ℂ (fun t : (E × MPt) => (t,(0 : H4RelZ))) o from
            analyticAt_id.prod analyticAt_const) rfl
    · exact fun _ => analyticAt_const
    · intro d
      filter_upwards with t v hv
      exact (linearSum _ _).trans (hv d)
    · intro v hv
      exact (recoverRows seg _ _ i i₀ sk hi hi₀).1 m v fun d =>
        (linearSum (A m d o) v).symm.trans (hv d)
  choose R hR using chooseR
  refine ⟨fun t m => R m t,analyticAt_pi_iff.mpr (fun j => (hR j).1),?_⟩
  have vis (a b z i) (hi : h4relSees (S o.1) o.2 a b z i) :
      ∀ᶠ t in 𝓝 o, h4relSees (S t.1) t.2 a b z i := by
    have ct : Tendsto (fun t : (E × MPt) => (t,z)) (𝓝 o) (𝓝 (o,z)) :=
      continuousAt_id.prodMk continuousAt_const
    exact (ct.eventually ((op a b i).mem_nhds (show (o,z) ∈ W a b i from ⟨ho,hi⟩))).mono fun _ h => h.2
  have hr := (eventually_all.mpr (fun j => (hR j).2)).and
    ((eventually_all.mpr (fun d => vis _ _ _ _ (hi d))).and (vis _ _ _ _ hi₀))
  filter_upwards [hr,h.open_base.mem_nhds ho] with ⟨q,x⟩ hqr hx
  obtain ⟨huv,hiv,hi₀v⟩ := hqr
  obtain ⟨B,hB,hK⟩ := (recoverRows seg _ _ i i₀ (h.sky _ hx) hiv hi₀v).2
  intro a b z j hj
  obtain ⟨c,hc,he⟩ := hK _ _ _ _ hj
  refine ⟨c,hc,?_⟩
  intro m
  change Kod (S q) x a b z j (R m (q,x)) = _
  rw [huv m (B m) (hB m)]
  exact he m


end ProjectiveTwistorEinsteinGerms.Cards

end
