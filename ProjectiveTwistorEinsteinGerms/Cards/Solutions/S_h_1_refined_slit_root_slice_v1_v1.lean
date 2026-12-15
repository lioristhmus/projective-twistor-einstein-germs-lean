module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_root_germ_v1

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Matrix Topology

private theorem complex_prod_analytic {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have h : (fun y => (f y, g y)) =
      (fun y => (ContinuousLinearMap.inl ℂ F G (f y)) + (ContinuousLinearMap.inr ℂ F G (g y))) := by
    funext y; ext <;> simp
  rw [h]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private lemma h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem refined_overlap_coarse_chart {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ}
    {ref : κ → ι} {x : MPt} (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hNear : h4IsOpRefinementNear O R ref x)
    (a : κ) (s t : Bool) (q : ℂ × ℂ) (hIn : AtlasInChart R.OY (R.Q x s t q) a) :
    AtlasInChart O.OY (O.Q x s t q) (ref a) ∧
    atlasCoord O.phiY (O.Q x s t q) (ref a) = atlasCoord R.phiY (R.Q x s t q) a := by
  let P := O.Q x s t q
  let y := atlasCoord R.phiY (R.Q x s t q) a
  have hSame : AtlasSame O.OY O.phiY (ref a, y) P := (((hNear.self_of_nhds.1) s t q).2 a hIn).1
  have hInP := hAt.2.2.2.2.1 (ref a) P.1 hSame.1
  have hCoord := hAt.2.2.2.2.2.1 (ref a) P.1 y hSame.1
  rw [hSame.2] at hInP hCoord
  exact ⟨hInP, hCoord⟩

private theorem refined_overlap_coarse_domain {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι} {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY) (hRef : IsOpFiniteRefinementV2 O R ref)
    (hNear : h4IsOpRefinementNear O R ref x) (a b : κ) :
    opModDomOv R x a b ⊆ opModDomOv O x (ref a) (ref b) := by
  intro p hp
  obtain ⟨hDomIn, ha, hb, hi, hj, hpOp, hDomOut⟩ := hp
  have hDom := hNear.self_of_nhds.2.2.1
  have hPatchA := (hRef.1 a).1
  have hPatchB := (hRef.1 b).1
  have hChartA := refined_overlap_coarse_chart hAt hNear a (R.modPatch a).1 (R.modPatch a).2 p.1 hi
  have hChartB := refined_overlap_coarse_chart hAt hNear b (R.modPatch a).1 (R.modPatch a).2 p.1 hj
  change p ∈ O.modDom x (ref a) ∧ _
  have hLift := (hRef.2.1 a b).2 hpOp
  rw [← hChartA.2] at hLift
  refine ⟨hDom a hDomIn, ?_⟩
  rw [← hPatchA, ← hPatchB]
  exact ⟨ha, hb, hChartA.1, hChartB.1, hLift, hDom b hDomOut⟩

private theorem refined_overlap_coarse_pair {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι} {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY) (hRef : IsOpFiniteRefinementV2 O R ref)
    (hNear : h4IsOpRefinementNear O R ref x) {a b : κ} {W₁ W₂ : Set ((ℂ × ℂ) × ℂ)}
    (hFine : OpModOvPair R x a b W₁ W₂) : OpModOvPair O x (ref a) (ref b) W₁ W₂ := by
  rcases hFine with ⟨ho₁, hc₁, hs₁, ho₂, hc₂, hs₂, hm⟩
  refine ⟨ho₁, hc₁, hs₁.trans (refined_overlap_coarse_domain hAt hRef hNear b a),
    ho₂, hc₂, hs₂.trans (refined_overlap_coarse_domain hAt hRef hNear a b), ?_⟩
  intro p hp
  rw [← (hRef.1 a).1, ← (hRef.1 b).1]
  exact hm p hp



private def slice_frame {B E : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Set B} {V W : Set H3ModQ} (C : H1RelativeProjectiveFrameV1 X V)
    (s : B) (hs : s ∈ X) (hW : W ⊆ V) :
    H1RelativeProjectiveFrameV1 (univ : Set E) W where
  line := fun p => C.line (s,p.2)
  line_analytic := by
    intro p hp
    exact (C.line_analytic (s,p.2) ⟨hs,hW hp.2⟩).comp
      (f := fun z : E × H3ModQ => (s,z.2)) (complex_prod_analytic analyticAt_const analyticAt_snd)
  relativeSquare := fun p => C.relativeSquare (s,p.2)
  relativeSquare_analytic := by
    intro p hp
    exact (C.relativeSquare_analytic (s,p.2) ⟨hs,hW hp.2⟩).comp
      (f := fun z : E × H3ModQ => (s,z.2)) (complex_prod_analytic analyticAt_const analyticAt_snd)
  relativeSquare_ne := fun p hp => C.relativeSquare_ne (s,p.2) ⟨hs,hW hp.2⟩
  baseFrame := fun _ => C.baseFrame s
  baseFrame_analytic := fun _ _ => analyticAt_const
  baseFrame_ne := fun _ _ => C.baseFrame_ne s hs

private theorem slice_cone_in_fine {κ : Type} {R : IndependentOperatorTuple κ} {x : MPt} {a : κ}
    (hStd : OpIsLocallyStandardModuleAtV2 R x)
    {V : Set H3ModQ} {p : (ℂ × ℂ) × ℂ}
    (hp : p ∈ h1SymbolCone (V ∩ (fun q : H3ModQ => ((q 0,q 1),(1 : ℂ))) ⁻¹' R.modDom x a)) :
    p ∈ R.modDom x a := by
  have hOne := hp.1.2
  change (((![p.1.1,p.1.2] : H3ModQ) 0,(![p.1.1,p.1.2] : H3ModQ) 1),(1 : ℂ)) ∈ R.modDom x a at hOne
  have hOne' : (p.1,(1 : ℂ)) ∈ R.modDom x a := by
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using hOne
  have hScale := ((hStd.1 a).2 _ hOne').2 p.2 hp.2
  simpa only [mul_one,Prod.eta] using hScale

private theorem lift_angle_into_fine_U
    {κ : Type} {R : IndependentOperatorTuple κ} {x : MPt} {a : κ}
    (hStd : OpIsLocallyStandardModuleAtV2 R x) (hU : IsOpen (R.UOp a)) (hUc : f1IsConic (R.UOp a))
    {V : Set H3ModQ} (hV : IsOpen V) (hDom : h1SymbolCone V ⊆ R.modDom x a) :
    OpModDomLiftsInto R x a (R.UOp a) (h1SymbolCone V) := by
  refine ⟨hU,hUc,Subset.rfl,h4c2_isOpen_opCone hV,
    fun _ hp => ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩,hDom,?_⟩
  intro p hp
  exact ⟨((hStd.2.1 a p.1 p.2).mp (hDom hp)).2,hStd.2.2.1 a p (hDom hp)⟩

private theorem root_germ_eq_of_eqOn
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (L : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    (v w : H1SymbolSection W) (h : opModEqOn W v.val w.val) :
    (Quot.mk _ ⟨U,W,L,hp,v⟩ : H1RootGermV1 O x i p) = Quot.mk _ ⟨U,W,L,hp,w⟩ :=
  Quot.sound ⟨U,W,L,hp,Subset.rfl,Subset.rfl,Subset.rfl,Subset.rfl,w,w,h,fun _ _ _ => rfl,rfl⟩

theorem S_h_1_refined_slit_root_slice_v1_v1 (hGerm : T_h_1_refined_root_germ_v1) :
    T_h_1_refined_slit_root_slice_v1 := by
  classical
  intro B E ι κ α _ _ _ _ _ _ O x keep C s₀ R ref retainFine coarse x₀ conePoint
    hAt hRef hNear hStdO hStdR hRU hKeep
  let γ := {g : κ × α // C.index g.2 = ref g.1 ∧ s₀ ∈ C.X g.2}
  let finite : Fintype γ := Fintype.ofFinite γ
  let idx (g : γ) := g.1.1
  let old (g : γ) := g.1.2
  let V (g : γ) := C.V (old g) ∩ conePoint ⁻¹' R.modDom x₀ (idx g)
  have hi (g : γ) : C.index (old g) = ref (idx g) := g.2.1
  have hx (g : γ) : s₀ ∈ C.X (old g) := g.2.2
  have h₀ (g : γ) : V g ⊆ C.V (old g) := Set.inter_subset_left
  have hV (g : γ) : IsOpen (V g) := by
    have hc : Continuous conePoint :=
      ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const
    exact (C.open_angle (old g)).inter ((hStdR.1 (idx g)).1.preimage hc)
  have hFine (g : γ) : h1SymbolCone (V g) ⊆ R.modDom x₀ (idx g) :=
    fun _ hp => slice_cone_in_fine hStdR hp
  have hLift (g : γ) : OpModDomLiftsInto R x₀ (idx g) (R.UOp (idx g)) (h1SymbolCone (V g)) :=
    lift_angle_into_fine_U hStdR (hRU (idx g)).1 (hRU (idx g)).2 (hV g) (hFine g)
  have hLiftO (g : γ) {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone (V g)) :
      p ∈ h1SymbolCone (C.V (old g)) := ⟨h₀ g hp.1,hp.2⟩
  have hequiv (g : γ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (V g)) :
      ∃ e : H1RootGermV1 R x₀ (idx g) p ≃ H1RootGermV1 coarse x₀ (C.index (old g)) p,
        (∀ v : H1RootGermRepV1 R x₀ (idx g) p,
          ∃ L : OpModDomLiftsInto coarse x₀ (C.index (old g)) v.U v.W,
            e (Quot.mk _ v) = Quot.mk _ ⟨v.U,v.W,L,v.at_point,v.rep⟩) ∧
        ∀ v : H1RootGermRepV1 coarse x₀ (C.index (old g)) p,
          let U := v.U ∩ R.UOp (idx g)
          let W := v.W ∩ R.modDom x₀ (idx g)
          ∃ (L : OpModDomLiftsInto R x₀ (idx g) U W) (hW : p ∈ W)
            (hv : opModIsAnalytic 0 W v.rep.val),
            e.symm (Quot.mk _ v) = Quot.mk _ ⟨U,W,L,hW,⟨v.rep.val,hv⟩⟩ := by
    rw [hi g]
    exact hGerm coarse R ref x₀ (idx g) p hAt hRef hNear hStdR
      (hRU (idx g)).1 (hRU (idx g)).2 (hFine g hp)
  let e (g : γ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (V g)) :=
    Classical.choose (hequiv g p hp)
  have hSameRep (g : γ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (V g)) :=
    (Classical.choose_spec (hequiv g p hp)).1
  let std (g : γ) (_ : E) := C.standard (old g) s₀
  let line (g : γ) : H1SlitProjectiveGermLineV1 (fun _ : E => R) (fun _ => x₀) (idx g)
      univ (V g) (std g) := {
    frame := slice_frame (C.line (old g)).frame s₀ (hx g) (h₀ g)
    model := fun _ _ p hp => (e g p hp).trans ((C.line (old g)).model s₀ (hx g) p (hLiftO g hp))
    model_reads := by
      intro s hs p hp v hv
      obtain ⟨L,hEq⟩ := hSameRep g p hp v
      change (C.line (old g)).model s₀ (hx g) p (hLiftO g hp) (e g p hp (Quot.mk _ v)) =
        opModPrincipal 0 (C.standard (old g) s₀ v.rep.val) p.1 p.2
      rw [hEq]
      exact (C.line (old g)).model_reads s₀ (hx g) p (hLiftO g hp)
        ⟨v.U,v.W,L,v.at_point,v.rep⟩ (fun q hq => hLiftO g (hv hq)) }
  have hRead (g : γ) (s : E) p (hp : p ∈ h1SymbolCone (V g)) v :
      h1GermAngularReadV1 (line g) s (Set.mem_univ _) p hp v =
      h1GermAngularReadV1 (C.line (old g)) s₀ (hx g) p (hLiftO g hp) (e g p hp v) := rfl
  obtain ⟨hPatch,_,_,_,_,_,_,_,_,_,_,_,hRoot,hSq,hB,hTotal,_,_,hSys,hVec⟩ := (show IsOpFiniteRefinementV2 coarse R ref from hRef)
  have hFineSquare (g k : γ) : h1HasActualRootSquareTransitionV1 (line g) (line k) := by
    intro s hs p hp Pa Pb qa qb qb' hqa hqb rr r₂ b
    have hOldDom := refined_overlap_coarse_domain hAt hRef hNear (idx g) (idx k) hp
    have hOldDom' : p ∈ opModDomOv coarse x₀ (C.index (old g)) (C.index (old k)) := by
      simpa only [hi g,hi k] using hOldDom
    have hq₁ : (![qb.1,qb.2] : H3ModQ) ∈ C.V (old k) := h₀ k hqb
    have hq₁' :
        let w := p1p1Coord (coarse.modPatch (C.index (old g))) (coarse.modPatch (C.index (old k))) p.1
        (![w.1,w.2] : H3ModQ) ∈ C.V (old k) := by
      simpa only [qb,Pa,Pb,hi g,hi k,← (hPatch (idx g)).1,← (hPatch (idx k)).1] using hq₁
    have h := C.square (old g) (old k) s₀ ⟨hx g,hx k⟩ p hOldDom' (h₀ g hqa) hq₁'
    simpa only [rr,r₂,b,Pa,Pb,qa,qb,qb',line,slice_frame,hRoot,hSq,hB,hTotal,
      (hPatch (idx g)).1,(hPatch (idx k)).1,hi g,hi k] using h
  let N : @H1SlitProjectiveCalibrationAtlasV1 E κ γ
      ‹NormedAddCommGroup E› ‹NormedSpace ℂ E› finite (fun _ : E => R) (fun _ => x₀)
      (fun _ a q => retainFine a q) := {
    index := idx
    X := fun _ => univ
    V := V
    open_base := fun _ => isOpen_univ
    open_angle := hV
    standard := std
    line := line
    lift := fun g _ _ => ⟨R.UOp (idx g),hLift g⟩
    cover := by
      intro s a q hq
      obtain ⟨hFineQ,hKeepQ⟩ := hKeep a q hq
      obtain ⟨c,hc,hxc,hvc⟩ := C.cover s₀ (ref a) q hKeepQ
      refine ⟨⟨(a,c),hc,hxc⟩,rfl,mem_univ _,hvc,hFineQ⟩
    flat := fun _ => C.flat s₀
    flat_iso := by
      rintro s ⟨g,hg⟩
      simpa only [hSys] using C.flat_iso s₀ ⟨old g,hx g⟩
    square := hFineSquare
    angular := by
      intro g k s hsg hsk Ua Ub Wa Wb hpair La Lb hWa hWb pa pb hAng ha hb rₐ rᵦ v hv
      have hpairC : OpModOvPair coarse x₀ (C.index (old g)) (C.index (old k)) Wb Wa := by
        rw [hi g,hi k]
        exact refined_overlap_coarse_pair hAt hRef hNear hpair
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hτO,_⟩ := hStdO
      let vO := coarse.tauMod x₀ (C.index (old g)) (C.index (old k)) v.val
      have hvO : opModIsAnalytic 0 Wa vO := (hτO _ _ Wb Wa hpairC).2.2.2 0 v.val v.property
      have hTau : opModEqOn Wa (R.tauMod x₀ (idx g) (idx k) v.val) vO := by
        dsimp only [vO]
        rw [hi g,hi k]
        exact hNear.self_of_nhds.2.2.2.2.1 _ _ Wb Wa 0 v.val hpair v.property
      let va : H1RootGermRepV1 R x₀ (idx g) pa := ⟨Ua,Wa,La,ha,⟨R.tauMod x₀ (idx g) (idx k) v.val,hv⟩⟩
      let vb : H1RootGermRepV1 R x₀ (idx k) pb := ⟨Ub,Wb,Lb,hb,v⟩
      obtain ⟨Lac,hEa⟩ := hSameRep g pa rₐ va
      obtain ⟨Lbc,hEb⟩ := hSameRep k pb rᵦ vb
      have hEa' : e g pa rₐ (Quot.mk _ va) = Quot.mk _ ⟨Ua,Wa,Lac,ha,⟨vO,hvO⟩⟩ :=
        hEa.trans (root_germ_eq_of_eqOn Lac ha _ _ hTau)
      have hAngO :
          p1p1Coord (coarse.modPatch (C.index (old g))) (coarse.modPatch (C.index (old k))) pa.1 = pb.1 := by
        simpa only [(hPatch (idx g)).1,(hPatch (idx k)).1,hi g,hi k] using hAng
      have hReadO := C.angular (old g) (old k) s₀ (hx g) (hx k) Ua Ub Wa Wb hpairC Lac Lbc
        (fun q hq => hLiftO g (hWa hq)) (fun q hq => hLiftO k (hWb hq)) pa pb hAngO ha hb
        (hLiftO g rₐ) (hLiftO k rᵦ) v hvO
      change h1GermAngularReadV1 (line g) s hsg pa rₐ (Quot.mk _ va) =
        R.rootTrans (idx g) (idx k) x₀ (R.modPatch (idx g)).1 (R.modPatch (idx g)).2 pa.1 *
        h1GermAngularReadV1 (line k) s hsk pb rᵦ (Quot.mk _ vb)
      rw [hRead g s pa rₐ,hRead k s pb rᵦ,hEa',hEb,hRoot,(hPatch (idx g)).1,← hi g,← hi k]
      exact hReadO }
  refine ⟨γ,finite,N,old,hi,hx,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,
    fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,
    hNear.self_of_nhds.2.2.2.2.2,congrFun hVec x₀,?_⟩
  intro g s hs p hp hp₀
  exact ⟨e g p hp,hRead g s p hp,(Classical.choose_spec (hequiv g p hp)).1,
    (Classical.choose_spec (hequiv g p hp)).2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
