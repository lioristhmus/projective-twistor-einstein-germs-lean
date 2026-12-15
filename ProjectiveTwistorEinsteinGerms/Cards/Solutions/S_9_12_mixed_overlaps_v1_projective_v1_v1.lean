module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_overlaps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_module_pair_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_tagged_root_pair_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pulled_original_edge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_common_windows_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_associators_v1
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private lemma sameAngle {σ τ : P1P1Chart} {q r : H3ModQ}
    (h : P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1)) :
    h912OldAngleV1 σ τ q = r ∧ (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0) := by
  refine ⟨?_,fun hne => ?_,fun hne => ?_⟩
  · funext l
    fin_cases l
    · rcases h.1 with ⟨he, hz⟩ | ⟨hne, _, hz⟩ <;>
        simp [h912OldAngleV1, p1p1Coord, p1FactorCoord, *]
      exact hz.symm
    · rcases h.2 with ⟨he, hz⟩ | ⟨hne, _, hz⟩ <;>
        simp [h912OldAngleV1, p1p1Coord, p1FactorCoord, *]
      exact hz.symm
  · rcases h.1 with ⟨he, _⟩ | ⟨_, hnz, _⟩
    · exact (hne he).elim
    · exact hnz
  · rcases h.2 with ⟨he, _⟩ | ⟨_, hnz, _⟩
    · exact (hne he).elim
    · exact hnz

-- Scale calculation of the original standard module chart. In particular
-- the specified momentum need not be one on any of the three charts.
private lemma allScales {A : Set F1PhasePt} (hc : f1IsConic A)
    {y : P9Pt} {t : ℂ} (ht : t ≠ 0) (ha : f1ContactToPhase y t ∈ A)
    (u : ℂ) (hu : u ≠ 0) : f1ContactToPhase y u ∈ A := by
  have he : ((f1ContactToPhase y t).1, (u / t) • (f1ContactToPhase y t).2) =
      f1ContactToPhase y u := by
    refine Prod.ext rfl (funext ?_)
    intro l
    fin_cases l
    · change (u / t) * t = u
      exact div_mul_cancel₀ u ht
    · change (u / t) * (t * y 2) = u * y 2
      rw [← mul_assoc, div_mul_cancel₀ u ht]
    · change (u / t) * (t * y 3) = u * y 3
      rw [← mul_assoc, div_mul_cancel₀ u ht]
  rw [← he]
  exact hc _ ha _ (div_ne_zero hu ht)

private lemma coneOpen {V : Set H3ModQ} (ho : IsOpen V) :
    IsOpen (h1SymbolCone V) :=
  (ho.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneScale {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ h => ⟨h.2,fun _ hc => ⟨h.1,mul_ne_zero hc h.2⟩⟩

private lemma narrowPair {ι : Type} {R : IndependentOperatorTuple ι}
    {x : MPt} {i j : ι} {σ τ : P1P1Chart} {U V U₀ V₀ : Set H3ModQ}
    (h : OpModOvPair R x i j (h1SymbolCone V₀) (h1SymbolCone U₀))
    (hi : R.modPatch i = σ) (hj : R.modPatch j = τ)
    (ou : IsOpen U) (ov : IsOpen V) (su : U ⊆ U₀) (sv : V ⊆ V₀)
    (maps : MapsTo (h912OldAngleV1 σ τ) U V) :
    OpModOvPair R x i j (h1SymbolCone V) (h1SymbolCone U) := by
  refine ⟨coneOpen ov,coneScale,fun _ hp => h.2.2.1 ⟨sv hp.1,hp.2⟩,
    coneOpen ou,coneScale,fun _ hp => h.2.2.2.2.2.1 ⟨su hp.1,hp.2⟩,?_⟩
  intro p hp
  rw [hi,hj]
  exact ⟨maps hp.1,hp.2⟩

private lemma tripleDomain {ι : Type} {R : IndependentOperatorTuple ι}
    {x : MPt} {i j l : ι} {Zi Zj Zl : Set ((ℂ × ℂ) × ℂ)} {D : Set F1PhasePt}
    (ij : OpModOvPair R x i j Zj Zi) (jl : OpModOvPair R x j l Zl Zj)
    (il : OpModOvPair R x i l Zl Zi) (lift : OpModDomLiftsInto R x i D Zi)
    (sub : D ⊆ R.O3Op i j l) : Zi ⊆ opModDom3 R x i j l := by
  intro pt hp
  have hij := ij.2.2.2.2.2.1 hp
  have hil := il.2.2.2.2.2.1 hp
  have hjl := jl.2.2.2.2.2.1 (ij.2.2.2.2.2.2 pt hp)
  exact ⟨⟨hij,hil⟩,hil.2.1,hil.2.2.1,hjl.2.1,hjl.2.2.1,hil.2.2.2.2.1,
    sub (lift.2.2.2.2.2.2 pt hp).2,hjl⟩

-- Restrict to open subcharts in reverse order so each intervening section
-- is analytic where the next transition reads it.
private lemma angularTriple {q r u : H3ModQ} {f g h : H3ModQ → H3ModQ}
    (ef : f q = r) (eg : g r = u) (eh : h q = u)
    (cf : ContinuousAt f q) (cg : ContinuousAt g r) (ch : ContinuousAt h q)
    {I J K : Set H3ModQ} (hi : I ∈ 𝓝 q) (hj : J ∈ 𝓝 r) (hk : K ∈ 𝓝 u) :
    ∃ A B C, IsOpen A ∧ q ∈ A ∧ A ⊆ I ∧ IsOpen B ∧ r ∈ B ∧ B ⊆ J ∧
      IsOpen C ∧ u ∈ C ∧ C ⊆ K ∧ MapsTo f A B ∧ MapsTo g B C ∧ MapsTo h A C := by
  obtain ⟨C,sc,oc,uc⟩ := mem_nhds_iff.mp hk
  obtain ⟨B,sb,ob,rb⟩ := mem_nhds_iff.mp (inter_mem hj
    (cg.preimage_mem_nhds (oc.mem_nhds (eg.symm ▸ uc))))
  obtain ⟨A,sa,oa,qa⟩ := mem_nhds_iff.mp (inter_mem hi (inter_mem
    (cf.preimage_mem_nhds (ob.mem_nhds (ef.symm ▸ rb)))
    (ch.preimage_mem_nhds (oc.mem_nhds (eh.symm ▸ uc)))))
  exact ⟨A,B,C,oa,qa,fun _ h => (sa h).1,ob,rb,fun _ h => (sb h).1,oc,uc,sc,
    fun _ h => (sa h).2.1,fun _ h => (sb h).2,fun _ h => (sa h).2.2⟩

variable {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}

private theorem tagCone {q : H3ModQ} {W : Set H3ModQ} (hq : q ∈ W) {t : ℂ}
    (ht : t ≠ 0) : ((q 0,q 1),t) ∈ h1SymbolCone W := by
  have he : (![q 0,q 1] : H3ModQ) = q := by
    funext l
    fin_cases l <;> rfl
  exact ⟨by change (![q 0,q 1] : H3ModQ) ∈ W; rwa [he],ht⟩


-- A mixed edge need not be contained in an old operator chart. Intersect
-- its smaller phase cone with a fixed old buffer. A diagonal module pair
-- supplies the buffer and the joint analytic incidence map on an open set.
private lemma phaseProduct (actual : T_9_12_actual_module_pair_v1_projective_v1)
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    (hr : (s,q) ∈ F.base.rootCore c)
    {A : Set F1PhasePt} (ho : IsOpen A) (hc : f1IsConic A)
    {t : ℂ} (ht : t ≠ 0)
    (ha : h1SymbolSkyLift (O s.1.1 s.1.2) s.2 (F.base.rootAtlas.index c) ((q 0,q 1),t) ∈ A) :
    ∃ (I : Set F1PhasePt) (B : Set (H1PassivePointV1 k)) (V : Set H3ModQ),
      I ⊆ A ∧ h1SymbolSkyLift (O s.1.1 s.1.2) s.2 (F.base.rootAtlas.index c) ((q 0,q 1),t) ∈ I ∧
      B ∈ 𝓝 s ∧ V ∈ 𝓝 q ∧
      ∀ z ∈ B, ∀ U, IsOpen U → U ⊆ V →
        OpModDomLiftsInto (O z.1.1 z.1.2) z.2 (F.base.rootAtlas.index c) I (h1SymbolCone U) := by
  let i := F.base.rootAtlas.index c
  let σ := (O s.1.1 s.1.2).modPatch i
  have eq : h912OldAngleV1 σ σ q = q := by
    funext l
    fin_cases l <;> simp [h912OldAngleV1,p1p1Coord,p1FactorCoord]
  obtain ⟨b,Ω,W,_,H,hs,_,hq,_,_,_,_,_,_,_,_,_,an,_⟩ :=
    actual F c c s q hr (eq.symm ▸ hr) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      univ univ_mem univ univ_mem univ univ_mem
  let I := A ∩ (F.base.opParent b).U_i
  have hI : IsOpen I := ho.inter (H.lift_i s hs).1
  have ci : f1IsConic I := fun x hx u hu =>
    ⟨hc x hx.1 u hu,(H.lift_i s hs).2.1 x hx.2 u hu⟩
  have hit : h1SymbolSkyLift (O s.1.1 s.1.2) s.2 i ((q 0,q 1),t) ∈ I :=
    ⟨ha,((H.lift_i s hs).2.2.2.2.2.2 _ (tagCone hq ht)).2⟩
  let Y := fun p : H1PassivePointV1 k × H3ModQ =>
    let o := O p.1.1.1 p.1.1.2
    atlasCoord o.phiY (o.Q p.1.2 (o.modPatch i).1 (o.modPatch i).2 (p.2 0,p.2 1)) i
  have hlift : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      fin_cases j <;> exact continuous_apply _
    · apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_const
      · exact continuous_const.mul (continuous_apply _)
      · exact continuous_const.mul (continuous_apply _)
  have ct : ContinuousAt (fun p => f1ContactToPhase (Y p) 1) (s,q) :=
    hlift.continuousAt.comp (an _ ⟨hs,hq⟩).continuousAt
  have unit : f1ContactToPhase (Y (s,q)) 1 ∈ I := allScales ci ht hit 1 one_ne_zero
  obtain ⟨B,hB,V,hV,hBV⟩ := mem_nhds_prod_iff.mp (ct.preimage_mem_nhds (hI.mem_nhds unit))
  refine ⟨I,B ∩ Ω,V ∩ W,inter_subset_left,hit,inter_mem hB (H.open_base.mem_nhds hs),
    inter_mem hV (H.open_target.mem_nhds hq),?_⟩
  intro z hz U ou su
  have lift := H.lift_i z hz.2
  have sub : h1SymbolCone U ⊆ h1SymbolCone W := fun _ h => ⟨(su h.1).2,h.2⟩
  refine ⟨hI,ci,inter_subset_right.trans lift.2.2.1,coneOpen ou,coneScale,
    fun _ hp => lift.2.2.2.2.2.1 (sub hp),?_⟩
  intro pt hpt
  let v : H3ModQ := ![pt.1.1,pt.1.2]
  have hv : f1ContactToPhase (Y (z,v)) 1 ∈ I :=
    hBV (show (z,v) ∈ B ×ˢ V from ⟨hz.1,(su hpt.1).1⟩)
  exact ⟨(lift.2.2.2.2.2.2 pt (sub hpt)).1, allScales ci one_ne_zero hv pt.2 hpt.2⟩

-- Keep both old module domains and the actual multiplier of the
-- transition. The label and the phase buffer are supplied by H.1.
private lemma taggedPair (pairs : T_9_12_tagged_root_pair_v1_projective_v1)
    {p : H1PassiveParameterV1 k} {c d : α} {q r : H3ModQ}
    (hc : ((p,0),q) ∈ F.base.rootCore c) (hd : ((p,0),r) ∈ F.base.rootCore d) :
    let A := O p.1 p.2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let σ := A.modPatch i
    let τ := A.modPatch j
    let ρ := h912OldAngleV1 σ τ
    let y := h912LegCoordV1 A i (q 0,q 1)
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1) →
    ρ q = r ∧ (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0) ∧
    ∃ (b : γ) (Ω : Set (H1PassivePointV1 k)) (U V : Set H3ModQ),
      H912OldModuleOverlapV1Projective F c d b σ τ Ω U V ∧
      (p,0) ∈ Ω ∧ q ∈ U ∧ r ∈ V ∧
      AnalyticOnNhd ℂ ρ U ∧ MapsTo ρ U V ∧ LeftInvOn (h912OldAngleV1 τ σ) ρ U ∧
      ∀ t : ℂ, t ≠ 0 →
        let t' := (A.cY i j y)⁻¹ * t
        let x := f1ContactToPhase y t
        let x' := f1ContactToPhase (h912LegCoordV1 A j (r 0,r 1)) t'
        t' ≠ 0 ∧ f1ContactSymplect (A.phiY i j) (A.cY i j) x = x' ∧
        x ∈ (F.base.opParent b).U_i ∧ x' ∈ (F.base.opParent b).U_j := by
  intro A i j σ τ ρ y same
  obtain ⟨eq,h0,h1⟩ := sameAngle (σ := σ) (τ := τ) (q := q) (r := r) same
  subst r
  obtain ⟨b,Ω,U,V,H,hs,_,hq,_,hr,_,han,hm,hl,h⟩ :=
    pairs F c d (p,0) q hc hd h0 h1 univ univ_mem univ univ_mem univ univ_mem
  refine ⟨rfl,h0,h1,b,Ω,U,V,H,hs,hq,hr,han,hm,hl,?_⟩
  intro t ht
  obtain ⟨_,_,_,_,_,_,ht',he,hx,hx',_⟩ := h _ hs q hq t ht
  exact ⟨ht',he,hx,hx'⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
/-- Use the chart equality of the retained tags to obtain actual old
pairs, including the transformed nonzero heights. Use the old parent
only to open higher overlaps. Apply the transport laws to the same
edges and intersect the original module lifts with those windows. -/
theorem S_9_12_mixed_overlaps_v1_projective_v1_v1
    (charts : T_4_2_sky_open_presentation)
    (actual : T_9_12_actual_module_pair_v1_projective_v1)
    (transport : T_9_12_recharted_module_v1)
    (pairs : T_9_12_tagged_root_pair_v1_projective_v1)
    (pull : T_9_12_pulled_original_edge_v1_projective_v1)
    (common : T_9_12_original_common_windows_v1_projective_v1)
    (rechart : T_9_12_recharted_edge_v1)
    (laws : T_9_12_recharted_associators_v1) :
    T_9_12_mixed_overlaps_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F p₀ c q
    P s Q A idx i σ old ray y Φ φ root base edge face hc
  have ident (d e : α) (r u : H3ModQ) :
      let τ := A.modPatch (idx d)
      let κ := A.modPatch (idx e)
      old d r = old e u ↔ P1P1Same τ.1 τ.2 (r 0,r 1) κ.1 κ.2 (u 0,u 1) := by
    intro τ κ
    refine ⟨fun h => (charts.1 _ _ _ _ _ _).mp (congrArg Prod.snd h),fun h => ?_⟩
    exact Prod.ext rfl ((charts.1 _ _ _ _ _ _).mpr h)
  refine ⟨fun d r => ident c d q r,?_⟩
  intro Bi Si Ui Vi Wi Gi Ψi Ai ki hi pi xi d r hd j τ ρ
  obtain ⟨er,h0,h1,bij,Bij,I₁,J₁,Hij,sij,qi₁,rj₁,fAnal,mf,lf,scaleJ⟩ :=
    taggedPair pairs (F := F) (p := p₀) (c := c) (d := d) (q := q) (r := r)
      hc hd.1 ((ident c d q r).mp hd.2)
  refine ⟨er,h0,h1,⟨bij,Bij,I₁,J₁,Hij,sij,qi₁,rj₁,fAnal,mf,lf,scaleJ⟩,?_⟩
  intro Bj Sj Uj Vj Wj Gj Ψj Aj kj hj pj xj₁ t ht x xj
  obtain ⟨tj,exj,hbuff,_⟩ := scaleJ t ht
  have hx : x ∈ Wi := allScales hi.innerConic one_ne_zero xi t ht
  have hxj : xj ∈ Wj :=
    (congrArg (fun u => u ∈ Wj) exj).mpr (allScales hj.innerConic one_ne_zero xj₁ _ tj)
  have tag : ∃ b : γ, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = j ∧
      p₀ ∈ (F.base.opParent b).param ∧ x ∈ (F.base.opParent b).U_i :=
    ⟨bij,Hij.label_i,Hij.label_j,Hij.old_param s sij,hbuff⟩
  have an : AnalyticOnNhd ℂ (id : P → P) univ := fun _ _ => analyticAt_id
  refine ⟨hx,hxj,?_,?_⟩
  · have hparam := (F.skyParent_subset (Hij.sky sij)).2.1
    obtain ⟨B,S,T,V,I,ψ,oB,pB,subB,hz,ha,hE,hc'⟩ := (pull F).2 i j p₀ x hparam tag
    have hbase : base B := ⟨oB,pB,subB,fun μ h => F.base.fibre μ (F.param_subset (subB h))⟩
    have hedge : edge B i j x := ⟨tag,S,T,V,I,ψ,hz,hE.innerMaps p₀ pB hz,ha,
      fun Γ oΓ sΓ => (hc' id Γ oΓ (an.mono (subset_univ _)) sΓ).2.2⟩
    obtain ⟨Ω,D',J,M,Z,N,oΩ,pΩ,sB,si,sj,oD,cD,xD,dM,_,mi,jj,zi,nj,hm,hnew⟩ :=
      rechart hE.fwd hi hj p₀ pB pi pj x (hE.innerSub hz) hx hxj
    exact ⟨B,hbase,hedge,Ω,D',J,M,Z,N,S ∩ Uj,oΩ,pΩ,sB,si,sj,oD,cD,xD,dM,
      mi,jj,zi,nj,hm,hnew⟩
  intro parent e r' he l Bl Sl Ul Vl Wl Gl Ψl Al kl hl pl xl₁ xl a' b g ξ χ η three
  obtain ⟨er',_,_,_,Bil,I₂,L₁,Hil,sil,qi₂,rl₁,hAnal,_,_,scaleL⟩ :=
    taggedPair pairs (F := F) (p := p₀) (c := c) (d := e) (q := q) (r := r')
      hc he.1 ((ident c e q r').mp he.2)
  obtain ⟨tl',exl,_⟩ := scaleL t ht
  have hxl : xl ∈ Wl :=
    (congrArg (fun u => u ∈ Wl) exl).mpr (allScales hl.innerConic one_ne_zero xl₁ _ tl')
  have oldRoot (d : α) (r : H3ModQ) (h : root d r) :
      let τ := A.modPatch (idx d)
      (s,h912OldAngleV1 σ τ q) ∈ F.base.rootCore d ∧
      (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0) := by
    intro τ'
    obtain ⟨h',hden⟩ := sameAngle (σ := σ) (τ := τ') (q := q) (r := r)
      ((ident c d q r).mp h.2)
    exact ⟨h'.symm ▸ h.1,hden⟩
  let Inc := H1PassiveParameterV1 k × MPt × ℂ × ℂ
  let r₀ : Inc := (s.1,s.2,q 0,q 1)
  have proj : Tendsto (fun r : Inc => (r.1,r.2.1)) (𝓝 r₀) (𝓝 s) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have good := proj.eventually parent
  have hcwin := common F c s q hc d e (oldRoot d r hd) (oldRoot e r' he) t ht id
  have forward (B : Set P) (oB : IsOpen B) (m n : ι) (z : F1PhasePt)
      (h : edge B m n z) :
      ∃ S T, h912ForwardEdgeV1 B S T (Φ m n) (φ m n) ∧ z ∈ T := by
    obtain ⟨_,S,T,_,_,_,hz,_,_,hE⟩ := h
    have hh := hE B oB (Subset.refl _)
    exact ⟨S,T,hh.fwd,hh.innerSub hz⟩
  refine ⟨hxl,?_,?_⟩
  · obtain ⟨B,H,⟨oB,pB,_,subB,ind⟩,oH,cH,xH,ij,jl,il,comp,assoc⟩ :=
      (hcwin univ p₀ isOpen_univ an (mem_univ _) rfl).1 (good.mono (by
        rintro z ⟨Y,hz,hY⟩
        exact (hY.2.1 _ hz σ.1 σ.2 z.2.2 1 one_ne_zero).2.2.1 i j l))
    have ht' : three B H := ⟨⟨oB,pB,subB,ind⟩,oH,cH,xH,ij,jl,il,comp,assoc⟩
    obtain ⟨_,_,eij,uij⟩ := forward B oB i j x ij
    obtain ⟨_,_,ejl,ujl⟩ := forward B oB j l xj jl
    obtain ⟨_,_,eil,uil⟩ := forward B oB i l x il
    have hA := assoc B H oB (Subset.refl _) oH cH (Subset.refl _)
    have law := laws (Λ := fun μ => L μ.1 μ.2) Q i j l ind eij hi hj hA
      p₀ pB pi pj x xH uij hx hxj
    refine ⟨B,H,ht',?_⟩
    obtain ⟨Ω,D',M,J,X,K,Z,N',T,oΩ,pΩ,sB,si,sj,sl,oD,cD,xD,dM,mH,mi,jj,kl,zi,nj,tl,
      hm,ab,bc,ac,bl,hb,hg,anη,anξ,oldComp,newComp,htri⟩ :=
      law.1 ejl eil hl pl ujl uil hxl
    have original := assoc Ω M oΩ sB ac.tgtOpen ac.tgtConic mH
    refine ⟨Ω,D',M,J,X,K,Z,N',T,oΩ,pΩ,sB,si,sj,sl,oD,cD,xD,dM,mH,mi,jj,kl,zi,nj,tl,
      hm,ab,bc,ac,bl,hb,hg,anη,anξ,oldComp,newComp,htri,original,?_⟩
    -- Open products through the actual old i,j,l phases, retaining the
    -- two distinct nonzero scales supplied by the original contact maps.
    obtain ⟨err,_,_,_,Bjl,J₂,L₂,Hjl,sjl,rj₂,rl₂,gAnal,_⟩ :=
      taggedPair pairs (F := F) (p := p₀) (c := d) (d := e) (q := r) (r := r')
        hd.1 he.1 ((ident d e r r').mp (hd.2.symm.trans he.2))
    have mh := hm p₀ pΩ _ xD
    obtain ⟨Iᵢ,Bᵢ,I₀,di,xi',sBi,qi₀,liftI⟩ :=
      phaseProduct actual (F := F) (c := c) (s := s) (q := q) hc oD cD ht xD
    obtain ⟨Iⱼ,Bⱼ,J₀,dj,xj',sBj,rj₀,liftJ⟩ :=
      phaseProduct actual (F := F) (c := d) (s := s) (q := r) hd.1 ab.old.srcOpen ab.old.srcConic
        tj ((congrArg (fun u => u ∈ J) exj).mp mh.2.1)
    obtain ⟨Iₗ,Bₗ,L₀,dl,xl',sBl,rl₀,liftL⟩ :=
      phaseProduct actual (F := F) (c := e) (s := s) (q := r') he.1 ac.srcOpen ac.srcConic
        tl' ((congrArg (fun u => u ∈ K) exl).mp mh.2.2.2.1)
    have hbase : ∀ᶠ z in 𝓝 s, z.1 ∈ Ω ∧ z ∈ Bij ∧ z ∈ Bjl ∧ z ∈ Bil ∧
        z ∈ Bᵢ ∧ z ∈ Bⱼ ∧ z ∈ Bₗ := by
      have hpack : Prod.fst ⁻¹' Ω ∈ 𝓝 s := (oΩ.preimage continuous_fst).mem_nhds pΩ
      filter_upwards [hpack,Hij.open_base.mem_nhds sij,Hjl.open_base.mem_nhds sjl,
        Hil.open_base.mem_nhds sil,sBi,sBj,sBl] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
    obtain ⟨Δ,dsub,oΔ,sΔ⟩ := mem_nhds_iff.mp hbase
    intro Vi hVi Vj hVj Vl hVl
    obtain ⟨Uᵢ,Uⱼ,Uₗ,oi,qu,ui,oj,ru,uj,ol,ru',ul,fm,gm,hm'⟩ :=
      angularTriple er err er' (fAnal _ qi₁).continuousAt (gAnal _ rj₂).continuousAt
        (hAnal _ qi₂).continuousAt
        (inter_mem hVi (inter_mem qi₀ (inter_mem (Hij.open_target.mem_nhds qi₁)
          (Hil.open_target.mem_nhds qi₂))))
        (inter_mem hVj (inter_mem rj₀ (inter_mem (Hij.open_source.mem_nhds rj₁)
          (Hjl.open_target.mem_nhds rj₂))))
        (inter_mem hVl (inter_mem rl₀ (inter_mem (Hil.open_source.mem_nhds rl₁)
          (Hjl.open_source.mem_nhds rl₂))))
    have sky : Δ ⊆ F.skyParent := fun _ h => Hij.sky (dsub h).2.1
    refine ⟨Δ,Uᵢ,Uⱼ,Uₗ,Iᵢ,Iⱼ,Iₗ,oΔ,sΔ,sky,fun _ h => (dsub h).1,oi,qu,fun _ h => (ui h).1,
      oj,ru,fun _ h => (uj h).1,ol,ru',fun _ h => (ul h).1,di,dj,dl,xi',
      (congrArg (fun u => u ∈ Iⱼ) exj).mpr xj', (congrArg (fun u => u ∈ Iₗ) exl).mpr xl',?_⟩
    intro z hz p R' Zi Zj Zl Cs Ct
    obtain ⟨hΩ,hij,hjl,hil,hi',hj',hl'⟩ := dsub hz
    have modLaw : OpIsLocallyStandardModuleAtV2 R' z.2 :=
      F.base.locally_standard z (F.skyParent_subset (sky hz)).1
    have li := liftI z hi' Uᵢ oi (fun _ h => (ui h).2.1)
    have lj := liftJ z hj' Uⱼ oj (fun _ h => (uj h).2.1)
    have ll := liftL z hl' Uₗ ol (fun _ h => (ul h).2.1)
    have pij : OpModOvPair R' z.2 i j Zj Zi := by
      exact narrowPair (Hij.forward z hij) (Hij.patch_i z hij) (Hij.patch_j z hij) oi oj
        (fun _ h => (ui h).2.2.1) (fun _ h => (uj h).2.2.1) fm
    have pjl : OpModOvPair R' z.2 j l Zl Zj := by
      exact narrowPair (Hjl.forward z hjl) (Hjl.patch_i z hjl) (Hjl.patch_j z hjl) oj ol
        (fun _ h => (uj h).2.2.2) (fun _ h => (ul h).2.2.2) gm
    have pil : OpModOvPair R' z.2 i l Zl Zi := by
      exact narrowPair (Hil.forward z hil) (Hil.patch_i z hil) (Hil.patch_j z hil) oi ol
        (fun _ h => (ui h).2.2.2) (fun _ h => (ul h).2.2.1) hm'
    have sub := original.triple p hΩ
    have toM := di.trans dM
    have triple := tripleDomain pij pjl pil li (toM.trans sub)
    have maps : MapsTo (Gi p) Iᵢ Z := fun _ h => (hm p hΩ _ (di h)).1
    obtain ⟨localI,compareI,_⟩ := (transport Q p z.2 i modLaw).2 hi (si hΩ)
    have localJ := ((transport Q p z.2 j modLaw).2 hj (sj hΩ)).1
    have localL := ((transport Q p z.2 l modLaw).2 hl (sl hΩ)).1
    have mdI := (localI Iᵢ Z Zi li (toM.trans (mi.trans hi.innerSub)) hg.tgtOpen
      hg.tgtConic (zi.trans hi.revSub) maps).1
    have mdJ := (localJ Iⱼ N' Zj lj (dj.trans (jj.trans hj.innerSub)) hb.tgtOpen
      hb.tgtConic (nj.trans hj.revSub) (fun _ h => ab.backJ.maps p hΩ (dj h))).1
    have mdL := (localL Iₗ T Zl ll (dl.trans (kl.trans hl.innerSub)) bl.srcOpen
      bl.srcConic (tl.trans hl.revSub) (fun _ h => bl.maps p hΩ (dl h))).1
    have cancel := compareI M Z Iᵢ Zi ac.tgtOpen ac.tgtConic (mi.trans hi.innerSub)
      hg.tgtOpen hg.tgtConic zi li (toM.trans mi) toM (ab.outI.maps p hΩ) maps
    obtain ⟨hC,hU,comp⟩ := cancel.2 (ind p (sB hΩ)) j l Zl sub pil pjl.2.2.1 triple
    refine ⟨pij,pjl,pil,triple,mdI,mdJ,mdL,hC,hU,?_⟩
    intro n v hv m n' act
    have action := modLaw.2.2.2.2
    have desc := action.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨(desc i l Zl Zi pil).2.2.2 n v hv,
      (desc i j Zj Zi pij).2.2.2 n _ ((desc j l Zl Zj pjl).2.2.2 n v hv),comp n v hv⟩
  intro f r'' hf n Bn Sn Un Vn Wn Gn Ψn An kn hn pn xn₁ xn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,scaleN⟩ :=
    taggedPair pairs (F := F) (p := p₀) (c := c) (d := f) (q := q) (r := r'')
      hc hf.1 ((ident c f q r'').mp hf.2)
  obtain ⟨tn,exn,_⟩ := scaleN t ht
  have hxn : xn ∈ Wn :=
    (congrArg (fun u => u ∈ Wn) exn).mpr (allScales hn.innerConic one_ne_zero xn₁ _ tn)
  refine ⟨hxn,hn.innerMaps p₀ pn hxn,hn.left p₀ pn xn (hn.innerSub hxn),?_⟩
  have op := hl.fwd.paramOpen.inter hn.fwd.paramOpen
  obtain ⟨B,H,R',⟨⟨oB,pB,subD,subB,ind⟩,oH,cH,xH,ij,jl,il,comp,assoc⟩,oR,cR,xR,
    hin,hjn,hln,hn₁,hn₂,hn₃,hfour,hiln,hijn,hjln⟩ :=
    (hcwin (Bl ∩ Bn) p₀ op (an.mono (subset_univ _)) ⟨pl,pn⟩ rfl).2 f (oldRoot f r'' hf)
      (good.mono (by
        rintro z ⟨Y,hz,hY⟩
        exact (hY.2.1 _ hz σ.1 σ.2 z.2.2 1 one_ne_zero).2.2.2 i j l n))
  have ht' : three B H := ⟨⟨oB,pB,subB,ind⟩,oH,cH,xH,ij,jl,il,comp,assoc⟩
  obtain ⟨_,_,eij,uij⟩ := forward B oB i j x ij
  have hA := assoc B H oB (Subset.refl _) oH cH (Subset.refl _)
  have law := laws (Λ := fun μ => L μ.1 μ.2) Q i j l ind eij hi hj hA
    p₀ pB pi pj x xH uij hx hxj
  refine ⟨B,H,R',ht',oR,cR,xR,hin,hjn,hln,hn₁,hn₂,hn₃,hfour,hiln,hijn,hjln,subD,?_⟩
  exact law.2 n hfour (hiln B H oB (Subset.refl _) oH cH (Subset.refl _))
    (hijn B H oB (Subset.refl _) oH cH (Subset.refl _))
    (hjln B R' oB (Subset.refl _) oR cR (Subset.refl _)) xR

end ProjectiveTwistorEinsteinGerms.Cards
end
