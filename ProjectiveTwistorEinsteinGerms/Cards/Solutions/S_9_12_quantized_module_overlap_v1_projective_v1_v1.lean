module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_overlap_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_intersections_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_old_module_angles_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- The base of the module cone does not depend on the nonzero
-- representative of the designated momentum.
private lemma allScales {D : Set F1PhasePt} (cD : f1IsConic D)
    {y : P9Pt} {b : ℂ} (hb : b ≠ 0) (h : f1ContactToPhase y b ∈ D)
    (t : ℂ) (ht : t ≠ 0) : f1ContactToPhase y t ∈ D := by
  have eq : ((f1ContactToPhase y b).1, (t / b) • (f1ContactToPhase y b).2) =
      f1ContactToPhase y t :=
    Prod.ext rfl (funext fun l => by
      fin_cases l
      · change (t / b) * b = t
        exact div_mul_cancel₀ t hb
      · change (t / b) * (b * y 2) = t * y 2
        rw [← mul_assoc, div_mul_cancel₀ t hb]
      · change (t / b) * (b * y 3) = t * y 3
        rw [← mul_assoc, div_mul_cancel₀ t hb])
  exact eq ▸ cD _ h _ (div_ne_zero ht hb)

private lemma phaseProduct {k : ℕ} {ι : Type} {w : Thm912QuantizedWindowV1 k ι}
    {s : H1PassivePointV1 k} {q : H3ModQ}
    (hy : AnalyticAt ℂ (fun t : H1PassiveParameterV1 k × (MPt × (ℂ × ℂ)) => w.Y t.1 t.2)
      (s.1,s.2,q 0,q 1))
    {D : Set F1PhasePt} (oD : IsOpen D) (cD : f1IsConic D)
    {b : ℂ} (hb : b ≠ 0) (h : f1ContactToPhase (thm912WindowRayV1 w s q) b ∈ D) :
    ∃ B ∈ 𝓝 s, ∃ U ∈ 𝓝 q, ∀ a ∈ B, ∀ z ∈ U, ∀ t : ℂ, t ≠ 0 →
      f1ContactToPhase (thm912WindowRayV1 w a z) t ∈ D := by
  let Inc := H1PassivePointV1 k × H3ModQ
  let read := fun a : Inc => (a.1.1,a.1.2,a.2 0,a.2 1)
  have hr : Continuous read := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (((continuous_apply 0).comp continuous_snd).prodMk
      ((continuous_apply 1).comp continuous_snd)))
  have hc : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
    Continuous.prodMk (continuous_pi fun j => by fin_cases j <;> fun_prop)
      (continuous_pi fun j => by fin_cases j <;> fun_prop)
  have hphase : Tendsto (fun a : Inc => f1ContactToPhase (thm912WindowRayV1 w a.1 a.2) 1)
      (𝓝 (s,q)) (𝓝 (f1ContactToPhase (thm912WindowRayV1 w s q) 1)) :=
    (hc.tendsto _).comp (hy.continuousAt.tendsto.comp (hr.tendsto (s,q)))
  obtain ⟨B,hB,U,hU,hsub⟩ := mem_nhds_prod_iff.mp
    (hphase (oD.mem_nhds (allScales cD hb h 1 one_ne_zero)))
  exact ⟨B,hB,U,hU,fun a ha z hz =>
    allScales cD one_ne_zero (hsub (show (a,z) ∈ B ×ˢ U from ⟨ha,hz⟩))⟩

-- The two conic sets have different purposes. The given one witnesses
-- that the angles belong to the original module. D is the smaller
-- phase window on which the actual operator equation is available.
private lemma reliftCone {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U D : Set F1PhasePt} {Y : Set H3ModQ}
    (lift : OpModDomLiftsInto O x i U (h1SymbolCone Y))
    (oD : IsOpen D) (cD : f1IsConic D) (sub : D ⊆ O.UOp i)
    (inside : ∀ q ∈ Y, ∀ t : ℂ, t ≠ 0 → h1SymbolSkyLift O x i ((q 0,q 1),t) ∈ D) :
    OpModDomLiftsInto O x i D (h1SymbolCone Y) := by
  refine ⟨oD,cD,sub,lift.2.2.2.1,lift.2.2.2.2.1,lift.2.2.2.2.2.1,?_⟩
  intro z hz
  exact ⟨(lift.2.2.2.2.2.2 z hz).1,inside ![z.1.1,z.1.2] hz.1 z.2 hz.2⟩

private lemma vectorPair (z : H3ModQ) : (![z 0,z 1] : H3ModQ) = z := by
  funext l
  fin_cases l <;> rfl

section
variable {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}

private lemma originalRay {c : α} {w : Thm912QuantizedWindowV1 k ι}
    (valid : Thm912ValidQuantizedWindowV1Projective Can β F c w)
    {h : H1PassivePointV1 k} {z : H3ModQ} (hz : (h,z) ∈ thm912WindowDomainV1 w) :
    let i := F.base.rootAtlas.index c
    let B := O h.1.1 h.1.2
    let σ := B.modPatch i
    thm912WindowRayV1 w h z = atlasCoord B.phiY (B.Q h.2 σ.1 σ.2 (z 0,z 1)) i := by
  intro i B σ
  rw [thm912WindowRayV1,valid.rayEq,← (valid.atPoint h z hz).patch,valid.label]

end

-- The inverse is that of this very transition. In particular one
-- cannot substitute an arbitrary quantization of the opposite phase.
private lemma inverseAction {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {Ai Aj K : F1ZSym → F1ZSym} {I J Z N : Set F1PhasePt}
    {Zi Zj : Set ((ℂ × ℂ) × ℂ)} {Rv : OpModSec → OpModSec}
    (mi : h912RechartedModuleV1 O x i Ai I Z Zi)
    (mj : h912RechartedModuleV1 O x j Aj J N Zj)
    (congr : ∀ l u v, opModIsAnalytic l Zi u → opModIsAnalytic l Zi v →
      opModEqOn Zi u v → opModEqOn Zj (Rv u) (Rv v))
    (left : ∀ l v, opModIsAnalytic l Zj v → opModEqOn Zj (Rv (O.tauMod x i j v)) v)
    (right : ∀ l v, opModIsAnalytic l Zi v → opModEqOn Zi (O.tauMod x i j (Rv v)) v)
    (back : ∀ l v, opModIsAnalytic l Zi v → opModIsAnalytic l Zj (Rv v))
    (fwd : ∀ l v, opModIsAnalytic l Zj v → opModIsAnalytic l Zi (O.tauMod x i j v))
    (semi : ∀ l v, opModIsAnalytic l Zj v → ∀ m P, f1ZIsAnalytic m N P →
      f1ZIsAnalytic m Z (K P) ∧
      opModEqOn Zi (O.tauMod x i j (h912RechartActV1 O x j Aj P v))
        (h912RechartActV1 O x i Ai (K P) (O.tauMod x i j v))) :
    ∀ l v, opModIsAnalytic l Zi v →
      opModIsAnalytic l Zj (Rv v) ∧ opModEqOn Zi (O.tauMod x i j (Rv v)) v ∧
      opModEqOn Zj (Rv v) (h912RechartActV1 O x j Aj f1ZOne (Rv v)) ∧
      (∀ u, opModIsAnalytic l Zj u → opModEqOn Zi (O.tauMod x i j u) v → opModEqOn Zj u (Rv v)) ∧
      ∀ m P, f1ZIsAnalytic m N P →
        opModEqOn Zj (Rv (h912RechartActV1 O x i Ai (K P) v))
          (h912RechartActV1 O x j Aj P (Rv v)) := by
  have unique (l v) (hv : opModIsAnalytic l Zi v) (u) (hu : opModIsAnalytic l Zj u)
      (he : opModEqOn Zi (O.tauMod x i j u) v) : opModEqOn Zj u (Rv v) :=
    fun a z hz => (left l u hu a z hz).symm.trans (congr l _ _ (fwd l u hu) hv he a z hz)
  intro l v hv
  have hu := back l v hv
  have eq := right l v hv
  refine ⟨hu,eq,fun a z hz => (mj.one l _ hu a z hz).symm,unique l v hv,?_⟩
  intro m P hP
  obtain ⟨hk,hk'⟩ := semi l _ hu m P hP
  have e := mi.congr m l _ _ _ _ hk hk (fwd l _ hu) hv (fun _ _ _ => rfl) eq
  have e' := unique (m+l) _ (mi.filtered m l _ _ hk hv) _ (mj.filtered m l _ _ hP hu)
    (fun a z hz => (hk' a z hz).trans (e a z hz))
  exact fun a z hz => (e' a z hz).symm

set_option maxHeartbeats 2600000 in
/-- Retain the old overlap inclusion when recharting the edge. Shrink
the angular product in its original root chart, and use the transformed
nonzero scale to cover the entire source cone. Then apply the module
comparison on each matched restriction with one common inverse. -/
theorem S_9_12_quantized_module_overlap_v1_projective_v1_v1
    (intersections : T_9_12_quantized_intersections_v1_projective_v1)
    (rechart : T_9_12_recharted_edge_v1)
    (angles : T_9_12_old_module_angles_v1_projective_v1)
    (remod : T_9_12_recharted_module_v1) :
    T_9_12_quantized_module_overlap_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F n W cover
    s c u q d v r P π Q p₀ A R' i j w wj σ τ χ mark Φ φ G Ψ K hc hu hd hv same t ht x
  have vi := cover.valid c u
  have vj := cover.valid d v
  obtain ⟨_,_,hi,hσ,hy,ai,_,_,_,_,pairs⟩ := intersections cover s c u q hc hu
  obtain ⟨_,_,hj,hτ,_,aj,_⟩ := intersections cover s d v r hd hv
  obtain ⟨hr,_,_,⟨b,Δ₀,U₀,V₀,H,hs,hq,_,wi,wj',_,_,_,scales⟩,edgeAt⟩ :=
    pairs d v r ⟨hd,hv,same⟩
  obtain ⟨hx,hxj,⟨B₀,⟨oB,pB,_⟩,⟨_,S,T,_,I₀,_,hx₀,_,sides,edge⟩,_⟩,_⟩ := edgeAt t ht
  have he := edge B₀ oB (Subset.refl _)
  have ex := congrArg (fun y => f1ContactToPhase y t) hy
  obtain ⟨Ω,I,J,M,Z,N,oΩ,pΩ,sB,si,sj,oI,cI,xI,iM,mT,mi,jj,zi,nj,maps,e⟩ :=
    rechart he.fwd vi.edge vj.edge p₀ pB ai.inner aj.inner x
      (he.innerSub ((congrArg (fun z => z ∈ I₀) ex).mpr hx₀))
      ((congrArg (fun z => z ∈ w.inv) ex).mpr hx)
      ((congrArg (fun z => Φ p₀ z ∈ wj.inv) ex).mpr hxj)
  have mOld (p) (hp : p ∈ Ω) : M ⊆ (Q p).OOp i j := mT.trans (sides p (sB hp)).2.1
  have xOld (p) (hp : p ∈ Ω) : S ∩ wj.tgt ⊆ (Q p).UOp j :=
    inter_subset_left.trans (sides p (sB hp)).1
  obtain ⟨B,hB,U',hU',inside⟩ :=
    phaseProduct (w := w) (s := s) (q := q) ai.analytic oI cI ht xI
  have hΩ : thm912PackPointV1 ⁻¹' Ω ∈ 𝓝 s :=
    (oΩ.preimage (thm912UnpackPointV1 k).symm.continuous).mem_nhds pΩ
  obtain ⟨Δ,subΔ,oΔ,sΔ⟩ := mem_nhds_iff.mp
    (inter_mem (H.open_base.mem_nhds hs) (inter_mem hB hΩ))
  have sΔ₀ : Δ ⊆ Δ₀ := fun _ h => (subΔ h).1
  have sΩ : Δ ⊆ thm912PackPointV1 ⁻¹' Ω := fun _ h => (subΔ h).2.2
  obtain ⟨Ui,subUi,oi,qi⟩ := mem_nhds_iff.mp (inter_mem (H.open_target.mem_nhds hq) hU')
  have ui : Ui ⊆ U₀ := fun _ h => (subUi h).1
  let Uj := χ '' Ui
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ma,_,_,_,_,_,_,marks,restrict,_⟩ :=
    angles F c d b σ τ Δ₀ U₀ V₀ H s hs q hq
  have uj : Uj ⊆ V₀ := (restrict Ui ui).1
  have subpair (Y : Set H3ModQ) (hY : Y ⊆ Ui) (oY : IsOpen Y) :
      H912OldModuleOverlapV1Projective F c d b σ τ Δ Y (χ '' Y) :=
    (restrict Y (hY.trans ui)).2.2.2.2.2.2 Δ sΔ₀ oΔ oY
  have pair := subpair Ui (Subset.refl _) oi
  have di : Δ ×ˢ Ui ⊆ thm912WindowDomainV1 w := (Set.prod_mono sΔ₀ ui).trans wi
  have dj : Δ ×ˢ Uj ⊆ thm912WindowDomainV1 wj := (Set.prod_mono sΔ₀ uj).trans wj'
  refine ⟨hr,hi,hj,hσ,hτ,b,Ω,Δ,Ui,Uj,I,J,M,Z,N,S ∩ wj.tgt,pair,sΔ,qi,
    ⟨q,qi,hr⟩,rfl,di,dj,ma.mono (Set.prod_mono sΔ₀ ui),
    oΩ,pΩ,si,sj,sΩ,oI,cI,xI,(maps _ pΩ _ xI).2.1,iM,mi,jj,zi,nj,
    fun p hp => ⟨mOld p hp,xOld p hp,maps p hp⟩,e,?_⟩
  intro h hh p B' tr act actJ F₀
  have hp : p ∈ Ω := sΩ hh
  have hQ : Q p = B' := by
    dsimp only [Q,π,p,thm912PackPointV1]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have law := F.base.locally_standard h (F.base.rootParent_inside c (pair.root_i hh))
  have applyMod := remod Q p h.2 i
  rw [hQ] at applyMod
  obtain ⟨frames,useEdge⟩ := applyMod law
  obtain ⟨_,compareAct,pairAct⟩ := useEdge vi.edge (si hp)
  have phase (z) (hz : z ∈ Ui) (l : ℂ) (hl : l ≠ 0) :
      let y := thm912WindowRayV1 w h z
      let ξ := f1ContactToPhase y l
      let l' := (B'.cY i j y)⁻¹ * l
      let η := f1ContactToPhase (thm912WindowRayV1 wj h (χ z)) l'
      ξ ∈ I ∧ l' ≠ 0 ∧ Φ p ξ = η ∧ η ∈ J := by
    intro y ξ l' η
    have hξ : ξ ∈ I := inside h (subΔ hh).2.1 z (subUi hz).2 l hl
    have a := scales h (sΔ₀ hh) z (ui hz) l hl
    dsimp only at a
    rw [show thm912UnpackPointV1 k (thm912PackPointV1 h) = h from
      (thm912UnpackPointV1 k).apply_symm_apply h] at a
    have eq : Φ p ξ = η := a.2.1
    exact ⟨hξ,a.1,eq,(congrArg (fun z => z ∈ J) eq).mp (maps p hp ξ hξ).2.1⟩
  refine ⟨hQ,law,frames.2.2.2.1,frames.2.2.2.2.1,frames.2.2.1,?_,?_⟩
  · intro z hz l hl y ξ l' η
    obtain ⟨hξ,nz,eq,hη⟩ := phase z hz l hl
    have ov := pair.forward h hh
    have hz' : ((z 0,z 1),l) ∈ h1SymbolCone Ui := ⟨(vectorPair z).symm ▸ hz,hl⟩
    obtain ⟨root,frame⟩ := frames.2.2.2.2.2.2 j _ (ov.2.2.2.2.2.1 hz')
    have pi' : B'.modPatch i = σ := pair.patch_i h hh
    have pj' : B'.modPatch j = τ := pair.patch_j h hh
    refine ⟨hξ,nz,eq,hη,((marks z (ui hz)).2.2.2 h (sΔ₀ hh)).2.1,root,?_⟩
    have heq : (χ z 0,χ z 1) = p1p1Coord (B'.modPatch i) (B'.modPatch j) (z 0,z 1) := by
      rw [pi',pj']
      rfl
    dsimp only [y]
    rw [originalRay vi (di ⟨hh,hz⟩),heq]
    exact frame
  have desc := law.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨Rv,inverse⟩ := desc.2.1 i j
  refine ⟨Rv,?_⟩
  intro Y sY oY Zi Zj
  have H' := subpair Y sY oY
  have fwd := H'.forward h hh
  have rev := H'.backward h hh
  have hM : M ⊆ B'.OOp i j := hQ ▸ mOld _ hp
  have hJ : J ⊆ B'.UOp j := e.sub.trans (show S ∩ wj.tgt ⊆ B'.UOp j from hQ ▸ xOld _ hp)
  have obj : IsIndependentOperatorObjectV2 (L (π p).1 (π p).2) B' :=
    hQ ▸ F.base.fibre (π p) (F.param_subset (vi.parentMaps (vi.innerSub (si hp))))
  have hI := (iM.trans hM).trans (obj.1.2.1 i j).2.2
  have Li : OpModDomLiftsInto B' h.2 i I Zi := by
    refine reliftCone (H'.lift_i h hh) oI cI hI ?_
    intro z hz l hl
    have eq := originalRay vi (h := h) (z := z) (di ⟨hh,sY hz⟩)
    have hx := (phase z (sY hz) l hl).1
    exact (congrArg (fun y => f1ContactToPhase y l ∈ I) eq).mp hx
  have Lj : OpModDomLiftsInto B' h.2 j J Zj := by
    refine reliftCone (H'.lift_j h hh) e.old.srcOpen e.old.srcConic hJ ?_
    rintro _ ⟨z,hz,rfl⟩ l hl
    have eq := originalRay vj (h := h) (z := χ z) (dj ⟨hh,⟨z,sY hz,rfl⟩⟩)
    obtain ⟨_,hn,_,hη⟩ := phase z (sY hz) 1 one_ne_zero
    exact (congrArg (fun y => f1ContactToPhase y l ∈ J) eq).mp
      (allScales e.old.srcConic hn hη l hl)
  have subM := mi.trans vi.edge.innerSub
  have gI : MapsTo (G w p) I Z := fun _ hz => (maps p hp _ hz).1
  have cancel := (compareAct M Z I Zi e.old.tgtOpen e.old.tgtConic subM
    e.outI.tgtOpen e.outI.tgtConic zi Li (iM.trans mi) iM (e.outI.maps p hp) gI).1
  obtain ⟨modi,modj,forward⟩ := pairAct j e hp M J Z N I Zi Zj
    e.old.tgtOpen e.old.tgtConic (Subset.refl _) subM
    e.outI.tgtOpen e.outI.tgtConic (Subset.refl _) zi
    e.backJ.srcOpen e.backJ.srcConic (Subset.refl _) fwd Li
    (iM.trans mi) iM (iM.trans hM) Lj (Subset.refl _) gI
    (e.outI.maps p hp) (e.old.maps p hp) (e.backJ.maps p hp)
  obtain ⟨eq,_,_,back,left,right⟩ := inverse Zj Zi fwd rev
  refine ⟨fwd,rev,modi,modj,cancel,?_,?_,?_⟩
  · intro l v hv
    obtain ⟨an,unit,sem⟩ := forward l v hv
    exact ⟨an,left l v hv,unit,sem⟩
  · refine inverseAction (K := K p) modi modj eq left right back
      (fun l v hv => (forward l v hv).1) ?_
    intro l v hv m P hP
    obtain ⟨hk,_,hs⟩ := (forward l v hv).2.2 m P hP
    exact ⟨hk,hs⟩
  · intro L₁ L₂ h₁ h₂ z z' eq' hz hz' ri rj v' hv'
    have pi' : B'.modPatch i = σ := H'.patch_i h hh
    have pj' : B'.modPatch j = τ := H'.patch_j h hh
    have eq'' : p1p1Coord (B'.modPatch i) (B'.modPatch j) z.1 = z'.1 := by
      rwa [pi',pj']
    have g := R'.angular c d h h₁ h₂ I J Zi Zj fwd L₁ L₂
      (fun _ h => ⟨H'.angles_i h.1,h.2⟩) (fun _ h => ⟨H'.angles_j h.1,h.2⟩)
      z z' eq'' hz hz' ri rj v' hv'
    rw [← pi']
    exact g

end ProjectiveTwistorEinsteinGerms.Cards
end
