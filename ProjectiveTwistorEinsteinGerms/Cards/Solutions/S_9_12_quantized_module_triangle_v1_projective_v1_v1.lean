module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_triangle_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_intersections_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Use the ruling change also for the two angles given relative to i.
private lemma commonRuling {a b c : Bool} {t u v : ℂ}
    (h : P1Same a t b u) (k : P1Same a t c v) : P1Same b u c v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ab,nz,rfl⟩
  · exact k
  rcases k with ⟨rfl,rfl⟩ | ⟨ac,_,rfl⟩
  · exact Or.inr ⟨ab.symm,inv_ne_zero nz,(inv_inv _).symm⟩
  · exact Or.inl ⟨by cases a <;> cases b <;> cases c <;> simp_all,rfl⟩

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
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}

-- Work at the actual incidence, not the centre of its quantized window.
private lemma phaseProduct {c : α} {w : Thm912QuantizedWindowV1 k ι}
    (valid : Thm912ValidQuantizedWindowV1Projective Can β F c w)
    {s : H1PassivePointV1 k} {q : H3ModQ} (hs : (s,q) ∈ thm912WindowDomainV1 w)
    {A : Set F1PhasePt} (ho : IsOpen A) (hc : f1IsConic A) (sub : A ⊆ w.inv)
    {t : ℂ} (ht : t ≠ 0) (ha : f1ContactToPhase (thm912WindowRayV1 w s q) t ∈ A) :
    ∃ (B : Set (H1PassivePointV1 k)) (V : Set H3ModQ), B ∈ 𝓝 s ∧ V ∈ 𝓝 q ∧
      B ×ˢ V ⊆ thm912WindowDomainV1 w ∧
      ∀ z ∈ B, z ∈ F.skyParent → ∀ U, IsOpen U → U ⊆ V →
        OpModDomLiftsInto (O z.1.1 z.1.2) z.2 (F.base.rootAtlas.index c) A (h1SymbolCone U) := by
  let Inc := H1PassivePointV1 k × H3ModQ
  let read := fun p : Inc => (p.1.1,p.1.2,p.2 0,p.2 1)
  have hread : Continuous read := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (((continuous_apply 0).comp continuous_snd).prodMk
      ((continuous_apply 1).comp continuous_snd)))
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
  have hinc : Tendsto read (𝓝 (s,q)) (𝓝 (s.1,s.2,q 0,q 1)) := hread.tendsto _
  have hphase : Tendsto (fun p : Inc => f1ContactToPhase (thm912WindowRayV1 w p.1 p.2) 1)
      (𝓝 (s,q)) (𝓝 (f1ContactToPhase (thm912WindowRayV1 w s q) 1)) :=
    (hlift.tendsto _).comp ((valid.atPoint s q hs).analytic.continuousAt.tendsto.comp hinc)
  have hit : ∀ᶠ p : Inc in 𝓝 (s,q), f1ContactToPhase (thm912WindowRayV1 w p.1 p.2) 1 ∈ A :=
    hphase.eventually (ho.mem_nhds (allScales hc ht ha 1 one_ne_zero))
  obtain ⟨B,hB,V,hV,hBV⟩ := mem_nhds_prod_iff.mp
    (inter_mem (valid.isOpen.mem_nhds hs) hit)
  have dom : B ×ˢ V ⊆ thm912WindowDomainV1 w := fun _ h => (hBV h).1
  refine ⟨B,V,hB,hV,dom,?_⟩
  intro z hz hzSky U ou su
  have hp := (valid.atPoint z q (dom ⟨hz,mem_of_mem_nhds hV⟩)).inner
  rw [← valid.label]
  have hsub : A ⊆ (O z.1.1 z.1.2).UOp w.i := by
    intro x hx
    have e : x ∈ (O (thm912UnpackPointV1 k (thm912PackPointV1 z)).1.1
        (thm912UnpackPointV1 k (thm912PackPointV1 z)).1.2).UOp w.i :=
      (valid.projection _ hp x (valid.edge.innerSub (sub hx))).2.2.1
    rwa [thm912PackPointV1,ContinuousLinearEquiv.apply_symm_apply] at e
  refine ⟨ho,hc,hsub,coneOpen ou,coneScale,?_,?_⟩
  · intro pt hpt
    exact ((valid.atPoint z ![pt.1.1,pt.1.2] (dom ⟨hz,su hpt.1⟩)).scales pt.2 hpt.2).2.2.2.1
  intro pt hpt
  let u : H3ModQ := ![pt.1.1,pt.1.2]
  have hu : (z,u) ∈ B ×ˢ V := ⟨hz,su hpt.1⟩
  have hA : f1ContactToPhase (thm912WindowRayV1 w z u) pt.2 ∈ A :=
    allScales hc one_ne_zero (hBV hu).2 pt.2 hpt.2
  have hEq := (valid.atPoint z u (dom hu)).patch
  have law := F.base.locally_standard z (F.skyParent_subset hzSky).1
  have hAt := (law.2.1 w.i pt.1 pt.2).mp
    ((valid.atPoint z u (dom hu)).scales pt.2 hpt.2).2.2.2.1
  refine ⟨hAt.2,?_⟩
  rw [hEq]
  rw [thm912WindowRayV1,valid.rayEq] at hA
  exact hA

set_option maxHeartbeats 2400000 in
/-- Recover the full three edges on the retained old parent, including
the intermediate phase windows. Shrink the moving angles into those
windows and use the given module descent and quantizer cancellation. -/
theorem S_9_12_quantized_module_triangle_v1_projective_v1_v1
    (intersections : T_9_12_quantized_intersections_v1_projective_v1)
    (laws : T_9_12_recharted_associators_v1)
    (transport : T_9_12_recharted_module_v1) :
    T_9_12_quantized_module_triangle_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F N W cover
    s c u q P π Q p₀ A idx i w σ y Φ φ G Ψ root base edge face hc hu
    d v r hd j wj t ht x xj parent e v' r' he l wl xl a' b g ξ χ η three
  have hi := cover.valid c u
  have hj := cover.valid d v
  have hl := cover.valid e v'
  obtain ⟨hp,hQ,_,_,eqy,ai,_,_,_,_,pair⟩ := intersections cover s c u q hc hu
  obtain ⟨er,_,_,⟨_,Bij,I₁,J₁,Hij,sij,qi₁,rj₁,_,_,fAnal,_,_,scaleJ⟩,hits⟩ := pair d v r hd
  obtain ⟨er',_,_,⟨_,Bil,I₂,L₁,Hil,sil,qi₂,rl₁,_,_,hAnal,_,_,scaleL⟩,_⟩ := pair e v' r' he
  obtain ⟨hx,hxj,_,tri⟩ := hits t ht
  obtain ⟨hxl,⟨B,H,hthree,_⟩,_⟩ := tri parent e v' r' he
  have same : P1P1Same (A.modPatch j).1 (A.modPatch j).2 (r 0,r 1)
      (A.modPatch l).1 (A.modPatch l).2 (r' 0,r' 1) :=
    ⟨commonRuling hd.2.2.1 he.2.2.1,commonRuling hd.2.2.2 he.2.2.2⟩
  obtain ⟨_,_,_,_,_,aj,_,_,_,_,pairJ⟩ := intersections cover s d v r hd.1 hd.2.1
  obtain ⟨err,_,_,⟨_,Bjl,J₂,L₂,Hjl,sjl,rj₂,rl₂,_,_,gAnal,_⟩,_⟩ :=
    pairJ e v' r' ⟨he.1,he.2.1,same⟩
  have al := hl.atPoint s r' he.2.1
  refine ⟨hp,hQ,eqy,hx,hxj,hxl,B,H,hthree,?_⟩
  obtain ⟨⟨oB,pB,_,ind⟩,oH,cH,xH,ij,jl,il,_,assoc⟩ := hthree
  have forward (m n : ι) (z : F1PhasePt) (h : edge B m n z) :
      ∃ S T, h912ForwardEdgeV1 B S T (Φ m n) (φ m n) ∧ z ∈ T := by
    obtain ⟨_,S,T,_,_,_,hz,_,_,hE⟩ := h
    have hh := hE B oB (Subset.refl _)
    exact ⟨S,T,hh.fwd,hh.innerSub hz⟩
  obtain ⟨_,_,eij,uij⟩ := forward i j x ij
  obtain ⟨_,_,ejl,ujl⟩ := forward j l xj jl
  obtain ⟨_,_,eil,uil⟩ := forward i l x il
  have hA := assoc B H oB (Subset.refl _) oH cH (Subset.refl _)
  have law := laws (Λ := fun μ => L (π μ).1 (π μ).2) Q i j l ind eij hi.edge hj.edge hA
    p₀ pB ai.inner aj.inner x xH uij hx hxj
  obtain ⟨Ω,D',M,J,X,K,Z,N',T,oΩ,pΩ,sB,si,sj,sl,oD,cD,xD,dM,mH,mi,jj,kl,zi,nj,tl,
    hm,ab,bc,ac,bl,hb,hg,anη,anξ,oldComp,newComp,htri⟩ :=
    law.1 ejl eil hl.edge al.inner ujl uil hxl
  have original := assoc Ω M oΩ sB ac.tgtOpen ac.tgtConic mH
  refine ⟨Ω,D',M,J,X,K,Z,N',T,oΩ,pΩ,sB,si,sj,sl,oD,cD,xD,dM,mH,mi,jj,kl,zi,nj,tl,
    hm,ab,bc,ac,bl,hb,hg,anη,anξ,oldComp,newComp,htri,original,?_⟩
  -- Open products through the actual old i,j,l phases, retaining the
  -- two distinct nonzero scales supplied by the original contact maps.
  have hx' : f1ContactToPhase (thm912WindowRayV1 w s q) t ∈ D' := by
    rw [eqy]
    exact xD
  obtain ⟨tj,exj,_⟩ := scaleJ s sij q qi₁ t ht
  obtain ⟨tl',exl,_⟩ := scaleL s sil q qi₂ t ht
  rw [er] at exj
  rw [er'] at exl
  have mh := hm p₀ pΩ _ hx'
  obtain ⟨Bi,I₀,sBi,qi₀,domI,liftI⟩ := phaseProduct hi hu oD cD (dM.trans mi) ht hx'
  obtain ⟨Bj,J₀,sBj,rj₀,domJ,liftJ⟩ := phaseProduct hj hd.2.1 ab.old.srcOpen ab.old.srcConic
    jj tj (exj ▸ mh.2.1)
  obtain ⟨Bl,L₀,sBl,rl₀,domL,liftL⟩ := phaseProduct hl he.2.1 ac.srcOpen ac.srcConic
    kl tl' (exl ▸ mh.2.2.2.1)
  have hbase : ∀ᶠ z in 𝓝 s, thm912PackPointV1 z ∈ Ω ∧ z ∈ Bij ∧ z ∈ Bjl ∧ z ∈ Bil ∧
      z ∈ Bi ∧ z ∈ Bj ∧ z ∈ Bl := by
    have hpack : thm912PackPointV1 ⁻¹' Ω ∈ 𝓝 s :=
      (oΩ.preimage (thm912UnpackPointV1 k).symm.continuous).mem_nhds pΩ
    filter_upwards [hpack,Hij.open_base.mem_nhds sij,Hjl.open_base.mem_nhds sjl,
      Hil.open_base.mem_nhds sil,sBi,sBj,sBl] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  obtain ⟨Δ,dsub,oΔ,sΔ⟩ := mem_nhds_iff.mp hbase
  intro Vi hVi Vj hVj Vl hVl
  obtain ⟨Ui,Uj,Ul,oi,qu,ui,oj,ru,uj,ol,ru',ul,fm,gm,hm'⟩ :=
    angularTriple er err er' (fAnal _ qi₁).continuousAt (gAnal _ rj₂).continuousAt
      (hAnal _ qi₂).continuousAt
      (inter_mem hVi (inter_mem qi₀ (inter_mem (Hij.open_target.mem_nhds qi₁)
        (Hil.open_target.mem_nhds qi₂))))
      (inter_mem hVj (inter_mem rj₀ (inter_mem (Hij.open_source.mem_nhds rj₁)
        (Hjl.open_target.mem_nhds rj₂))))
      (inter_mem hVl (inter_mem rl₀ (inter_mem (Hil.open_source.mem_nhds rl₁)
        (Hjl.open_source.mem_nhds rl₂))))
  have sky : Δ ⊆ F.skyParent := fun _ h => Hij.sky (dsub h).2.1
  refine ⟨Δ,Ui,Uj,Ul,oΔ,sΔ,sky,fun _ h => (dsub h).1,oi,qu,fun _ h => (ui h).1,
    fun _ h => domI ⟨(dsub h.1).2.2.2.2.1,(ui h.2).2.1⟩,
    oj,ru,fun _ h => (uj h).1,
    fun _ h => domJ ⟨(dsub h.1).2.2.2.2.2.1,(uj h.2).2.1⟩,
    ol,ru',fun _ h => (ul h).1,
    fun _ h => domL ⟨(dsub h.1).2.2.2.2.2.2,(ul h.2).2.1⟩,?_⟩
  intro z hz p R' Zi Zj Zl Cs Ct
  obtain ⟨hΩ,hij,hjl,hil,hi',hj',hl'⟩ := dsub hz
  have eq : R' = O z.1.1 z.1.2 := by
    dsimp only [R',Q,π,p,thm912PackPointV1]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have modLaw : OpIsLocallyStandardModuleAtV2 R' z.2 := by
    rw [eq]
    exact F.base.locally_standard z (F.skyParent_subset (sky hz)).1
  have li : OpModDomLiftsInto R' z.2 i D' Zi := by
    rw [eq]
    exact liftI z hi' (sky hz) Ui oi (fun _ h => (ui h).2.1)
  have lj : OpModDomLiftsInto R' z.2 j J Zj := by
    rw [eq]
    exact liftJ z hj' (sky hz) Uj oj (fun _ h => (uj h).2.1)
  have ll : OpModDomLiftsInto R' z.2 l K Zl := by
    rw [eq]
    exact liftL z hl' (sky hz) Ul ol (fun _ h => (ul h).2.1)
  have pij : OpModOvPair R' z.2 i j Zj Zi := by
    rw [eq]
    exact narrowPair (Hij.forward z hij) (Hij.patch_i z hij) (Hij.patch_j z hij) oi oj
      (fun _ h => (ui h).2.2.1) (fun _ h => (uj h).2.2.1) fm
  have pjl : OpModOvPair R' z.2 j l Zl Zj := by
    rw [eq]
    exact narrowPair (Hjl.forward z hjl) (Hjl.patch_i z hjl) (Hjl.patch_j z hjl) oj ol
      (fun _ h => (uj h).2.2.2) (fun _ h => (ul h).2.2.2) gm
  have pil : OpModOvPair R' z.2 i l Zl Zi := by
    rw [eq]
    exact narrowPair (Hil.forward z hil) (Hil.patch_i z hil) (Hil.patch_j z hil) oi ol
      (fun _ h => (ui h).2.2.2) (fun _ h => (ul h).2.2.1) hm'
  have sub := original.triple p hΩ
  have triple := tripleDomain pij pjl pil li (dM.trans sub)
  have maps : MapsTo (G w p) D' Z := fun _ h => (hm p hΩ _ h).1
  obtain ⟨localI,compareI,_⟩ := (transport Q p z.2 i modLaw).2 hi.edge (si hΩ)
  have localJ := ((transport Q p z.2 j modLaw).2 hj.edge (sj hΩ)).1
  have localL := ((transport Q p z.2 l modLaw).2 hl.edge (sl hΩ)).1
  have mdI := (localI D' Z Zi li (dM.trans (mi.trans hi.edge.innerSub)) hg.tgtOpen
    hg.tgtConic (zi.trans hi.edge.revSub) maps).1
  have mdJ := (localJ J N' Zj lj (jj.trans hj.edge.innerSub) hb.tgtOpen
    hb.tgtConic (nj.trans hj.edge.revSub) (ab.backJ.maps p hΩ)).1
  have mdL := (localL K T Zl ll (kl.trans hl.edge.innerSub) bl.srcOpen
    bl.srcConic (tl.trans hl.edge.revSub) (bl.maps p hΩ)).1
  have cancel := compareI M Z D' Zi ac.tgtOpen ac.tgtConic (mi.trans hi.edge.innerSub)
    hg.tgtOpen hg.tgtConic zi li (dM.trans mi) dM (ab.outI.maps p hΩ) maps
  obtain ⟨hC,hU,comp⟩ := cancel.2 (ind p (sB hΩ)) j l Zl sub pil pjl.2.2.1 triple
  refine ⟨eq,pij,pjl,pil,triple,mdI,mdJ,mdL,hC,hU,?_⟩
  intro n v hv m n' act
  have action := modLaw.2.2.2.2
  have desc := action.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨(desc i l Zl Zi pil).2.2.2 n v hv,
    (desc i j Zj Zi pij).2.2.2 n _ ((desc j l Zl Zj pjl).2.2.2 n v hv),comp n v hv⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
