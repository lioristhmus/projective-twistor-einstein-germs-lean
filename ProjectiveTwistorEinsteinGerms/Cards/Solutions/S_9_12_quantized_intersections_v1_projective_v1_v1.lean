module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_intersections_v1_projective_v1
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

variable {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}

private lemma originalRay {c : α} {w : Thm912QuantizedWindowV1 k ι}
    (valid : Thm912ValidQuantizedWindowV1Projective Can β F c w)
    {s : H1PassivePointV1 k} {q : H3ModQ} (hs : (s,q) ∈ thm912WindowDomainV1 w) :
    let i := F.base.rootAtlas.index c
    let A := O s.1.1 s.1.2
    let σ := A.modPatch i
    w.patch = σ ∧ ∀ (u : H1PassivePointV1 k) (z : H3ModQ),
      let B := O u.1.1 u.1.2
      thm912WindowRayV1 w u z = atlasCoord B.phiY (B.Q u.2 σ.1 σ.2 (z 0,z 1)) i := by
  intro i A σ
  have eq : w.patch = σ := by
    rw [← (valid.atPoint s q hs).patch,valid.label]
  refine ⟨eq,?_⟩
  intro u z B
  rw [thm912WindowRayV1,valid.rayEq,eq,valid.label]

-- A renewed choice of the old tag is unnecessary: both lifts and all
-- nonzero momenta are available on the very same open module pair.
private lemma pairedRay (pairs : T_9_12_tagged_root_pair_v1_projective_v1)
    {c d : α} {w wj : Thm912QuantizedWindowV1 k ι}
    (hi : Thm912ValidQuantizedWindowV1Projective Can β F c w)
    (hj : Thm912ValidQuantizedWindowV1Projective Can β F d wj)
    {s : H1PassivePointV1 k} {q r : H3ModQ}
    (hc : (s,q) ∈ F.base.rootCore c) (hu : (s,q) ∈ thm912WindowDomainV1 w)
    (hd : (s,r) ∈ F.base.rootCore d) (hv : (s,r) ∈ thm912WindowDomainV1 wj) :
    let Q := fun μ : H1PassiveParameterV1 (k+4) =>
      O (thm912UnpackPointV1 k μ).1.1 (thm912UnpackPointV1 k μ).1.2
    let A := O s.1.1 s.1.2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let σ := A.modPatch i
    let τ := A.modPatch j
    let χ := h912OldAngleV1 σ τ
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (r 0,r 1) →
    ∃ (b : γ) (Ω : Set (H1PassivePointV1 k)) (U V : Set H3ModQ),
      H912OldModuleOverlapV1Projective F c d b σ τ Ω U V ∧
      s ∈ Ω ∧ q ∈ U ∧ r ∈ V ∧ Ω ×ˢ U ⊆ thm912WindowDomainV1 w ∧
      Ω ×ˢ V ⊆ thm912WindowDomainV1 wj ∧
      AnalyticOnNhd ℂ χ U ∧ MapsTo χ U V ∧ LeftInvOn (h912OldAngleV1 τ σ) χ U ∧
      ∀ a ∈ Ω, ∀ z ∈ U, ∀ t : ℂ, t ≠ 0 →
        let p := thm912PackPointV1 a
        let y' := thm912WindowRayV1 w a z
        let x := f1ContactToPhase y' t
        let t' := ((Q p).cY i j y')⁻¹ * t
        let x' := f1ContactToPhase (thm912WindowRayV1 wj a (χ z)) t'
        t' ≠ 0 ∧ h912OldPhaseV1 Q i j p x = x' ∧ x ∈ w.inv ∧ x' ∈ wj.inv ∧
        x ∈ (F.base.opParent b).U_i ∧ x' ∈ (F.base.opParent b).U_j ∧
        ((z 0,z 1),t) ∈ (Q p).modDom a.2 i ∧
        ((χ z 0,χ z 1),t') ∈ (Q p).modDom a.2 j := by
  intro Q A i j σ τ χ hs
  obtain ⟨he,h0,h1⟩ := sameAngle (σ := σ) (τ := τ) (q := q) (r := r) hs
  subst r
  obtain ⟨X,hX,U,hU,hXU⟩ := mem_nhds_prod_iff.mp (hi.isOpen.mem_nhds hu)
  obtain ⟨Y,hY,V,hV,hYV⟩ := mem_nhds_prod_iff.mp (hj.isOpen.mem_nhds hv)
  obtain ⟨b,Ω,T,Z,H,hΩ,hΩ',hq,hT,hr,hZ,han,hm,hl,h⟩ :=
    pairs F c d s q hc hd h0 h1 (X ∩ Y) (inter_mem hX hY) U hU V hV
  have si : Ω ×ˢ T ⊆ thm912WindowDomainV1 w := fun _ hz =>
    hXU ⟨(hΩ' hz.1).1,hT hz.2⟩
  have sj : Ω ×ˢ Z ⊆ thm912WindowDomainV1 wj := fun _ hz =>
    hYV ⟨(hΩ' hz.1).2,hZ hz.2⟩
  refine ⟨b,Ω,T,Z,H,hΩ,hq,hr,si,sj,han,hm,hl,?_⟩
  intro a ha z hz t ht p y x t' x'
  obtain ⟨_,_,_,_,_,_,ht',he',hx,hx',_⟩ := h a ha z hz t ht
  have hp : Q p = O a.1.1 a.1.2 := by
    dsimp only [Q,p,thm912PackPointV1]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hy := (originalRay hi hu).2 a z
  have hy' := (originalRay hj hv).2 a (χ z)
  have hn : t' ≠ 0 := by
    dsimp only [t',y]
    rw [hp,hy]
    exact ht'
  have mi := (hi.atPoint a z (si ⟨ha,hz⟩)).scales t ht
  have mj := (hj.atPoint a (χ z) (sj ⟨ha,hm hz⟩)).scales t' hn
  refine ⟨hn,?_,mi.2.1,mj.2.1,?_,?_,?_,?_⟩
  · dsimp only [h912OldPhaseV1,x,x',t',y]
    rw [hp,hy,hy']
    exact he'
  · dsimp only [x,y]
    rw [hy]
    exact hx
  · dsimp only [x',t',y]
    rw [hp,hy,hy']
    exact hx'
  · rw [hp,← (show w.i = i from hi.label)]
    exact mi.2.2.2.1
  · rw [hp,← (show wj.i = j from hj.label)]
    exact mj.2.2.2.1

set_option maxHeartbeats 1600000 in
/-- Identify the phases from the two module lifts, then pull back the
actual old operator. For higher intersections read the old parent at
scale one, apply the common windows lemma and specialize both transported
laws at the original marked phase and its actual images. -/
theorem S_9_12_quantized_intersections_v1_projective_v1_v1
    (pairs : T_9_12_tagged_root_pair_v1_projective_v1)
    (pull : T_9_12_pulled_original_edge_v1_projective_v1)
    (common : T_9_12_original_common_windows_v1_projective_v1)
    (rechart : T_9_12_recharted_edge_v1)
    (laws : T_9_12_recharted_associators_v1) :
    T_9_12_quantized_intersections_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F N W cover
    s c u q P π Q p₀ A idx i w σ y Φ φ G Ψ root base edge face hc hu
  have hp : π p₀ = s.1 := congrArg Prod.fst ((thm912UnpackPointV1 k).apply_symm_apply s)
  have hQ : Q p₀ = A := by dsimp only [Q]; rw [hp]
  have an : AnalyticOnNhd ℂ π univ := fun p _ =>
    analyticAt_fst.comp (((thm912UnpackPointV1 k) : P →L[ℂ] H1PassivePointV1 k).analyticAt p)
  have hi := cover.valid c u
  have ai := hi.atPoint s q hu
  obtain ⟨hσ,hy⟩ := originalRay hi hu
  have eqy : thm912WindowRayV1 w s q = y := hy s q
  have hs := F.base.rootCore_actual c hc
  have hcore := (F.base.labelledCore_actual i _ hs.1).1
  have hxi (t : ℂ) (ht : t ≠ 0) : f1ContactToPhase y t ∈ w.inv := by
    rw [← eqy]
    exact (ai.scales t ht).2.1
  refine ⟨hp,hQ,hi.label,hσ,eqy,ai,hcore,hs.2.1,hs.2.2,?_,?_⟩
  · let Ω := F.skyParent ∩ thm912PackPointV1 ⁻¹' w.inner
    have ho : IsOpen Ω := F.skyParent_open.inter
      (hi.edge.fwd.paramOpen.preimage (thm912UnpackPointV1 k).symm.continuous)
    refine ⟨Ω,ho,⟨F.skyParent_core hcore,ai.inner⟩,inter_subset_left,hi.edge.fwd.tgtOpen,
      hi.edge.fwd.tgtConic,?_,fun t ht => ⟨hxi t ht,hi.edge.innerSub (hxi t ht)⟩⟩
    intro r hr z hz
    have h : z ∈ (O (thm912UnpackPointV1 k (thm912PackPointV1 r)).1.1
        (thm912UnpackPointV1 k (thm912PackPointV1 r)).1.2).UOp (W c u).i :=
      (hi.projection _ hr.2 z hz).2.2.1
    rw [thm912PackPointV1, ContinuousLinearEquiv.apply_symm_apply,hi.label] at h
    exact h
  intro d v r hd j wj τ χ
  have hj := cover.valid d v
  have aj := hj.atPoint s r hd.2.1
  obtain ⟨hr,h0,h1⟩ := sameAngle (σ := σ) (τ := τ) (q := q) (r := r) hd.2.2
  have hpair := pairedRay pairs hi hj hc hu hd.1 hd.2.1 hd.2.2
  refine ⟨hr,h0,h1,hpair,?_⟩
  intro t ht x xj
  have hx : x ∈ w.inv := hxi t ht
  have image (d : α) (v : Fin (N d)) (r : H3ModQ) (h : root d v r) :
      Φ i (idx d) p₀ x ∈ (W d v).inv ∧
      ∃ b : γ, (F.base.opParent b).i = i ∧ (F.base.opParent b).j = idx d ∧
        s.1 ∈ (F.base.opParent b).param ∧ x ∈ (F.base.opParent b).U_i := by
    obtain ⟨b,Ω,U,V,H,hs,hq,_,_,_,_,_,_,hz⟩ :=
      pairedRay pairs hi (cover.valid d v) hc hu h.1 h.2.1 h.2.2
    obtain ⟨_,he,_,hm,hb,_⟩ := hz s hs q hq t ht
    have he' : x = f1ContactToPhase (thm912WindowRayV1 w s q) t :=
      congrArg (fun z => f1ContactToPhase z t) eqy.symm
    rw [he']
    exact ⟨(congrArg (fun z => z ∈ (W d v).inv) he).mpr hm,b,H.label_i,H.label_j,H.old_param s hs,hb⟩
  obtain ⟨hxj,tag⟩ := image d v r hd
  refine ⟨hx,hxj,?_,?_⟩
  · have hparam := (F.skyParent_subset (F.skyParent_core hcore)).2.1
    obtain ⟨Ω,S,T,V,I,ψ,ho,hΩ,_,hz,_,_,hc'⟩ := (pull F).2 i j s.1 x hparam tag
    let B := π ⁻¹' Ω
    have oB : IsOpen B := ho.preimage (continuous_fst.comp (thm912UnpackPointV1 k).continuous)
    have pB : p₀ ∈ B := by change π p₀ ∈ Ω; rwa [hp]
    obtain ⟨hb,ha,he⟩ := hc' π B oB (an.mono (subset_univ _)) (Subset.refl _)
    have hbase : base B := ⟨oB,pB,hb,fun μ h => F.base.fibre (π μ) (F.param_subset (hb h))⟩
    have hedge : edge B i j x := ⟨tag,S,T,V,I,ψ,hz,he.innerMaps p₀ pB hz,ha,
      fun Γ oΓ sΓ => (hc' π Γ oΓ (an.mono (subset_univ _)) sΓ).2.2⟩
    obtain ⟨Ω',D',J,M,Z,N',oΩ,pΩ,sB,si,sj,oD,cD,xD,dM,_,mi,jj,zi,nj,hm,he'⟩ :=
      rechart he.fwd hi.edge hj.edge p₀ pB ai.inner aj.inner x (he.innerSub hz) hx hxj
    exact ⟨B,hbase,hedge,Ω',D',J,M,Z,N',S ∩ wj.tgt,oΩ,pΩ,sB,si,sj,oD,cD,xD,dM,
      mi,jj,zi,nj,hm,he'⟩
  intro parent e v' r' he l wl xl a' b g ξ three
  have hl := cover.valid e v'
  have al := hl.atPoint s r' he.2.1
  have hxl := (image e v' r' he).1
  have oldRoot (d : α) (v : Fin (N d)) (r : H3ModQ) (h : root d v r) :
      let τ := A.modPatch (idx d)
      (s,h912OldAngleV1 σ τ q) ∈ F.base.rootCore d ∧
      (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0) := by
    intro τ'
    obtain ⟨h',hden⟩ := sameAngle (σ := σ) (τ := τ') (q := q) (r := r) h.2.2
    exact ⟨h'.symm ▸ h.1,hden⟩
  let Inc := H1PassiveParameterV1 k × MPt × ℂ × ℂ
  let r₀ : Inc := (s.1,s.2,q 0,q 1)
  have proj : Tendsto (fun r : Inc => (r.1,r.2.1)) (𝓝 r₀) (𝓝 s) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have good := proj.eventually parent
  have hΦ (m n : ι) :
      f1ContactSymplect ((O s.1.1 s.1.2).phiY m n) ((O s.1.1 s.1.2).cY m n) = Φ m n p₀ := by
    change _ = f1ContactSymplect ((Q p₀).phiY m n) ((Q p₀).cY m n)
    rw [hQ]
  have hcwin := common F c s q hc d e (oldRoot d v r hd) (oldRoot e v' r' he)
    t ht π univ p₀ isOpen_univ an (mem_univ _) hp
  simp only [hΦ] at hcwin
  have forward (B : Set P) (oB : IsOpen B) (m n : ι) (z : F1PhasePt)
      (h : edge B m n z) :
      ∃ S T, h912ForwardEdgeV1 B S T (Φ m n) (φ m n) ∧ z ∈ T := by
    obtain ⟨_,S,T,_,_,_,hz,_,_,hE⟩ := h
    have hh := hE B oB (Subset.refl _)
    exact ⟨S,T,hh.fwd,hh.innerSub hz⟩
  refine ⟨hxl,?_,?_⟩
  · obtain ⟨B,H,⟨oB,pB,_,subB,ind⟩,oH,cH,xH,ij,jl,il,comp,assoc⟩ :=
      hcwin.1 (good.mono (by
        rintro z ⟨Y,hz,hY⟩
        exact (hY.2.1 _ hz σ.1 σ.2 z.2.2 1 one_ne_zero).2.2.1 i j l))
    have ht' : three B H := ⟨⟨oB,pB,subB,ind⟩,oH,cH,xH,ij,jl,il,comp,assoc⟩
    obtain ⟨_,_,eij,uij⟩ := forward B oB i j x ij
    obtain ⟨_,_,ejl,ujl⟩ := forward B oB j l xj jl
    obtain ⟨_,_,eil,uil⟩ := forward B oB i l x il
    have hA := assoc B H oB (Subset.refl _) oH cH (Subset.refl _)
    have law := laws (Λ := fun μ => L (π μ).1 (π μ).2) Q i j l ind eij hi.edge hj.edge hA
      p₀ pB ai.inner aj.inner x xH uij hx hxj
    obtain ⟨Ω,D',M,J,_,K,Z,N',T,oΩ,pΩ,sB,si,sj,sl,oD,cD,xD,dM,mH,mi,jj,kl,zi,nj,tl,hm,
      _,_,_,_,_,_,_,_,hcomp,_,htri⟩ :=
      law.1 ejl eil hl.edge al.inner ujl uil hxl
    refine ⟨B,H,ht',Ω,D',M,J,K,Z,N',T,oΩ,pΩ,sB,si,sj,sl,oD,cD,xD,dM,mH,mi,jj,kl,zi,nj,tl,
      ?_,hcomp,htri⟩
    intro p hp' z hz
    obtain ⟨hz',hJ,hN,hK,hT,_⟩ := hm p hp' z hz
    exact ⟨hz',hJ,hN,hK,hT⟩
  intro f v'' r'' hf n xn
  have hxn := (image f v'' r'' hf).1
  obtain ⟨B,H,R',⟨⟨oB,pB,_,subB,ind⟩,oH,cH,xH,ij,jl,il,comp,assoc⟩,oR,cR,xR,
    hin,hjn,hln,hn₁,hn₂,hn₃,hfour,hiln,hijn,hjln⟩ :=
    hcwin.2 f (oldRoot f v'' r'' hf) (good.mono (by
      rintro z ⟨Y,hz,hY⟩
      exact (hY.2.1 _ hz σ.1 σ.2 z.2.2 1 one_ne_zero).2.2.2 i j l n))
  have ht' : three B H := ⟨⟨oB,pB,subB,ind⟩,oH,cH,xH,ij,jl,il,comp,assoc⟩
  obtain ⟨_,_,eij,uij⟩ := forward B oB i j x ij
  have hA := assoc B H oB (Subset.refl _) oH cH (Subset.refl _)
  have law := laws (Λ := fun μ => L (π μ).1 (π μ).2) Q i j l ind eij hi.edge hj.edge hA
    p₀ pB ai.inner aj.inner x xH uij hx hxj
  obtain ⟨Ω,D',M,J,_,Z,N',oΩ,pΩ,sB,si,sj,oD,cD,xD,dM,mH,_,mi,jj,zi,nj,hm,_,h₁,h₂,h₃,h₄,_,eq⟩ :=
    law.2 n hfour (hiln B H oB (Subset.refl _) oH cH (Subset.refl _))
      (hijn B H oB (Subset.refl _) oH cH (Subset.refl _))
      (hjln B R' oB (Subset.refl _) oR cR (Subset.refl _)) xR
  refine ⟨hxn,B,H,R',ht',oR,cR,xR,hin,hjn,hln,hn₁,hn₂,hn₃,hfour,hiln,hijn,hjln,
    Ω,D',M,J,Z,N',oΩ,pΩ,sB,si,sj,oD,cD,xD,dM,mH,mi,jj,zi,nj,?_,h₁,h₂,h₃,h₄,eq⟩
  intro p hp' z hz
  obtain ⟨hz',hJ,hN,_⟩ := hm p hp' z hz
  exact ⟨hz',hJ,hN⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
