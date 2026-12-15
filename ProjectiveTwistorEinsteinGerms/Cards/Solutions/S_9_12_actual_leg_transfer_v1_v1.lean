module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_leg_transfer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_transfer_domains_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Restriction and composition as in H.4c2c, op_composition_and_mixed_conjugation.
private lemma h4c2c_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4c2c_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hUV : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hUV hq)

private lemma h4c2c_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq),
    hVo, hVc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩,
    fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hVU)⟩

private lemma h4c2c_f1FirstUnitClass_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hVU : V ⊆ U) (hP : f1FirstUnitClass U P) : f1FirstUnitClass V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq), fun q hq => hP.2 q (hVU hq)⟩

private lemma h4c2c_g5IsNormalizedUnitary_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary V P :=
  ⟨h4c2c_f1ZIsAnalytic_mono hVo hVc hVU hP.1,
    h4c2c_f1FirstUnitClass_mono hVU hP.2.1,
    h4c2c_f1ZEqOn_mono hVU hP.2.2.1,
    h4c2c_f1ZEqOn_mono hVU hP.2.2.2⟩

private lemma h4c2c_sheaf_comp
    {U_s U_m U_t : Set F1PhasePt} {Φ_a Φ_b : F1PhasePt → F1PhasePt} {ka kb : F1ZSym → F1ZSym}
    (hUm_o : IsOpen U_m) (hUm_c : f1IsConic U_m)
    (hMap_b : Set.MapsTo Φ_b U_t U_m)
    (hCont_a : ContinuousOn Φ_a U_m)
    (hHom_a : ∀ q ∈ U_m, ∀ c : ℂ, c ≠ 0 → Φ_a (q.1, c • q.2) = ((Φ_a q).1, c • (Φ_a q).2))
    (hka : f1IsSheafLocalOpMap U_s U_m ka Φ_a)
    (hkb : f1IsSheafLocalOpMap U_m U_t kb Φ_b) :
    f1IsSheafLocalOpMap U_s U_t (kb ∘ ka) (Φ_a ∘ Φ_b) := by
  intro V_s V_t hVso hVsc hVsU hVto hVtc hVtU hMap
  let V_m : Set F1PhasePt := U_m ∩ Φ_a ⁻¹' V_s
  have hVmo : IsOpen V_m := hCont_a.isOpen_inter_preimage hUm_o hVso
  have hVmc : f1IsConic V_m := fun q ⟨hqm, hqs⟩ c hc =>
    ⟨hUm_c q hqm c hc, by show Φ_a (q.1, c • q.2) ∈ V_s; rw [hHom_a q hqm c hc]; exact hVsc _ hqs c hc⟩
  have hLa := hka V_s V_m hVso hVsc hVsU hVmo hVmc inter_subset_left (fun _ h => h.2)
  have hLb := hkb V_m V_t hVmo hVmc inter_subset_left hVto hVtc hVtU
    (fun q hq => ⟨hMap_b (hVtU hq), hMap hq⟩)
  refine ⟨fun P Q hPQ => hLb.1 _ _ (hLa.1 P Q hPQ),
    h4c2c_f1ZEqOn_trans (hLb.1 _ _ hLa.2.1) hLb.2.1,
    fun P Q => h4c2c_f1ZEqOn_trans (hLb.1 _ _ (hLa.2.2.1 P Q)) (hLb.2.2.1 _ _),
    fun c P => h4c2c_f1ZEqOn_trans (hLb.1 _ _ (hLa.2.2.2.1 c P)) (hLb.2.2.2.1 c _),
    fun m P hP => by
      have h1 := hLa.2.2.2.2.1 m P hP
      have h2 := hLb.2.2.2.2.1 m (ka P) h1.1
      refine ⟨h2.1, fun q hq => (h2.2 q hq).trans (h1.2 (Φ_b q) ⟨hMap_b (hVtU hq), hMap hq⟩)⟩,
    fun m n P Q hP hQ =>
      h4c2c_f1ZEqOn_trans (hLb.1 _ _ (hLa.2.2.2.2.2.1 m n P Q hP hQ))
        (hLb.2.2.2.2.2.1 m n (ka P) (ka Q) (hLa.2.2.2.2.1 m P hP).1 (hLa.2.2.2.2.1 n Q hQ).1),
    fun m P hP =>
      h4c2c_f1ZEqOn_trans (hLb.1 _ _ (hLa.2.2.2.2.2.2 m P hP))
        (hLb.2.2.2.2.2.2 m (ka P) (hLa.2.2.2.2.1 m P hP).1)⟩

-- The degree zero section from H.1, actual_slit_root_rechart_coefficients.
private lemma generator_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by exact hWo.preimage (show Continuous (fun p : H3ModPt => ((p.1 0,p.1 1),p.2)) from
      (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd),
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ?_, fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun r qt _ => ?_⟩⟩
  · refine ⟨?_, fun qt _ c hc => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hEq]; exact fun _ _ => analyticAt_const
      · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
        rw [hEq]; exact fun _ _ => analyticAt_const
    · by_cases hr : r = 0
      · subst hr; simp [h3ModPiece, opModToH3Form, opModGen0]
      · simp [h3ModPiece, opModToH3Form, opModGen0, hr]
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero, one_mul, one_pow]
      positivity

private lemma h2b_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2b_locMod hO; hMod 0 (mem_of_mem_nhds hWn)

private theorem diagAngle {ι : Type} {Λ : ℂ}
    {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Λ O)
    (i : ι) (v : ℂ × ℂ) (hv : (v,1) ∈ O.modDom 0 i) :
    ∃ L ∈ 𝓝 (![v.1,v.2] : H3ModQ), h1SymbolCone L ⊆ O.modDom 0 i := by
  have law := h2b_mod0 hO
  let j := fun q : H3ModQ => ((q 0,q 1),(1 : ℂ))
  have cj : Continuous j := ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const
  refine ⟨j ⁻¹' O.modDom 0 i, ((law.1 i).1.preimage cj).mem_nhds hv,?_⟩
  exact fun p h => (law.2.1 i p.1 p.2).mpr ⟨h.2,((law.2.1 i p.1 1).mp h.1).2⟩

private theorem restrictedUnit {U D : Set F1PhasePt} {f : F1ZSym → F1ZSym} {P : F1ZSym}
    (h : h4IsRoundtripUnitOnV1 U f P)
    (o : IsOpen D) (c : f1IsConic D) (s : D ⊆ U) :
    g5IsNormalizedUnitary D P ∧
    ∀ m z, f1ZIsAnalytic m D z → f1ZEqOn D (f z) (g5Ad P m z) :=
  ⟨h4c2c_g5IsNormalizedUnitary_mono o c s
    ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩,h.2.2.2.2.2.2.1 D o c s⟩

private theorem shrunkOp {Y N U V : Set F1PhasePt} {f : F1ZSym → F1ZSym}
    {G : F1PhasePt → F1PhasePt} (h : f1IsSheafLocalOpMap U V f G)
    (s : Y ⊆ U) (t : N ⊆ V) : f1IsSheafLocalOpMap Y N f G :=
  fun _ _ o₁ c₁ s₁ o₂ c₂ s₂ m => h _ _ o₁ c₁ (s₁.trans s) o₂ c₂ (s₂.trans t) m

private theorem mtChain {Z : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (h : opModEqOn Z a b) (g : opModEqOn Z b c) : opModEqOn Z a c :=
  fun i x hx => (h i x hx).trans (g i x hx)

private theorem mtSymm {Z : Set ((ℂ × ℂ) × ℂ)} {a b : OpModSec}
    (h : opModEqOn Z a b) : opModEqOn Z b a :=
  fun i x hx => (h i x hx).symm

set_option maxHeartbeats 2500000 in
/-- Open the selected comparisons with buffers for both diagonals, then
compose on the intermediate overlap. The same two inverse witnesses
work on all compatible restrictions. -/
theorem S_9_12_actual_leg_transfer_v1_v1
    (windows : T_9_12_actual_transfer_domains_v1)
    (rechart : T_9_12_recharted_module_v1) : T_9_12_actual_leg_transfer_v1 := by
  intro E ι κ δ α β _ _ _ _ _ Λ O J I r c d rs rt Cs Ct W Z i u v w B S U V D p G H A k
    n R₁ R₂ outer mid UR US TR TS a₀ b₀ P Q a b cR cS l θ Φ Ψ Source Target
    hO hJ hI ref h0 label phase ar edge hp hu rooted dOp pLaw qLaw hR₁ hR₂ labR labS
    eR eS X₀ hx L₀ hl K₀ hk φ τ f g F KOp act
  obtain ⟨M₀,mo,mc,_,m₀,um,rop,rmod⟩ := eR
  obtain ⟨T₀,to',tc,_,t₀,ut,sop,smod⟩ := eS
  obtain ⟨_,_,_,_,_,_,er,_⟩ := labR
  obtain ⟨_,_,_,_,_,_,es,_⟩ := labS
  have mv : f1ContactToPhase (h912LegCoordV1 J a v) 1 ∈ M₀ := by
    rw [show h912LegCoordV1 J a v = h912LegCoordV1 R₁ a₀ v from er]
    exact (m₀ 1 one_ne_zero).2
  have tw : f1ContactToPhase (h912LegCoordV1 I b w) 1 ∈ T₀ := by
    rw [show h912LegCoordV1 I b w = h912LegCoordV1 R₂ b₀ w from es]
    exact (t₀ 1 one_ne_zero).2
  obtain ⟨D₁,hD₁,ds₁⟩ := diagAngle hR₁ a₀ v (m₀ 1 one_ne_zero).1
  obtain ⟨D₂,hD₂,ds₂⟩ := diagAngle hR₂ b₀ w (t₀ 1 one_ne_zero).1
  obtain ⟨Y,N,M,T,X,L,K,R,scales,yd,yo,no,nc,nv,yn,ny,mm,ov,tt,md,td,mp,tq,
    my,tm,mt,lf,rt',cont,hom,ux,vl,wk,ox,ol,ok,xx,ll,kk,li,lj,la,lb,ij,ji,
    pair,ia,ib,cen,ang,ls,ks,kl,lk,marks⟩ :=
    windows hO hJ hI ref h0 label phase ar edge hp hu M₀ T₀ mo mc mv to' tc tw
      X₀ hx (L₀ ∩ D₁) (inter_mem hl hD₁) (K₀ ∩ D₂) (inter_mem hk hD₂)
  let Xi := h1SymbolCone X
  let Xl := h1SymbolCone L
  let Xt := h1SymbolCone K
  have rl : Xl ⊆ R₁.modDom 0 a₀ := fun _ h => ds₁ ⟨(ll h.1).2,h.2⟩
  have sk : Xt ⊆ R₂.modDom 0 b₀ := fun _ h => ds₂ ⟨(kk h.1).2,h.2⟩
  obtain ⟨_,_,_,_,cOp,_,_,cMod,_,loc,_⟩ := rooted
  obtain ⟨_,_,_,_,_,_,_,frame,cf,sys,_⟩ := label
  obtain ⟨vec,hvec⟩ := loc
  obtain ⟨_,_,iso,read⟩ := hvec.self_of_nhds
  rw [h0] at iso read
  have sy : Y ⊆ U := yd.trans edge.innerSub
  have sn : N ⊆ S := nv.trans edge.revSub
  have art := shrunkOp (edge.fwd.sheaf p hp) sn sy
  have art' := art N Y no nc Subset.rfl li.1 li.2.1 Subset.rfl yn
  have old := shrunkOp (hO.2.1 l i) li.2.2.1 ov
  have old' := old Y M li.1 li.2.1 Subset.rfl la.1 la.2.1 Subset.rfl my
  have ic := shrunkOp (cOp a b) la.2.2.1 td
  have ic' := ic M T la.1 la.2.1 Subset.rfl lb.1 lb.2.1 Subset.rfl tm
  have simple := h4c2c_sheaf_comp la.1 la.2.1 tm cont hom old ic
  have cg : ContinuousOn (G p) Y :=
    edge.fwd.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hp,sy h⟩)
  have full := h4c2c_sheaf_comp li.1 li.2.1 (my.comp tm) cg
    (fun q h => edge.fwd.homog p hp q (sy h)) art simple
  obtain ⟨pm,pg⟩ := restrictedUnit pLaw la.1 la.2.1 mp
  obtain ⟨qt,qg⟩ := restrictedUnit qLaw lb.1 lb.2.1 tq
  have image {m : ℤ} {B' : F1ZSym} (h : f1ZIsAnalytic m N B') :
      f1ZIsAnalytic m M (φ (A p B')) ∧ f1ZIsAnalytic m T (KOp B') :=
    let z := (old'.2.2.2.2.1 m _ (art'.2.2.2.2.1 m _ h).1).1
    ⟨z,(ic'.2.2.2.2.1 m _ z).1⟩
  have law := h2b_mod0 hO
  have lawJ := h2b_mod0 hJ
  have lawI := h2b_mod0 hI
  have rc := rechart (fun _ : E => O) p 0 i law
  obtain ⟨localAct,compareAct,_⟩ := rc.2 edge hp
  have re := (localAct Y N Xi li sy no nc sn yn).1
  have eqAct := (compareAct Y N Y Xi li.1 li.2.1 sy no nc nv li yd Subset.rfl ny yn).1
  refine ⟨Y,N,M,T,X,L,K,R,scales,yd,yo,no,nc,nv,yn,ny,ov,md,td,mp,tq,my,tm,mt,lf,rt',
    ux,vl,wk,ox,ol,ok,xx,fun _ h => (ll h).1,fun _ h => (kk h).1,li,lj,la,lb,ij,ji,
    pair,ia,ib,cen,ang,ls,ks,kl,lk,marks,simple,full,shrunkOp dOp lb.2.2.1 md,
    ?_,pm,qt,h4c2c_g5IsNormalizedUnitary_mono la.1 la.2.1 mm um,
    h4c2c_g5IsNormalizedUnitary_mono lb.1 lb.2.1 tt ut,?_,re,cf,sys,?_,?_,?_⟩
  · intro m B' hB
    have rev := edge.rev.sheaf p hp Y N li.1 li.2.1 sy no nc nv ny
    have hr := (rev.2.2.2.2.1 m B' hB).1
    have eq := edge.cancelTgt p hp Y N Y li.1 li.2.1 sy no nc nv li.1 li.2.1 yd
      Subset.rfl ny yn m B' hB
    exact ⟨hr,(old'.2.2.2.2.1 _ _ hB).1,(image hr).2,ic'.1 _ _ (old'.1 _ _ eq)⟩
  · intro m B' hB C
    obtain ⟨hC,hK⟩ := image hB
    exact ⟨hC,hK,pg m C hC,qg m _ hK,rop M la.1 la.2.1 mm m C hC,
      sop T lb.1 lb.2.1 tt m _ hK⟩
  · rw [← sys,← cf]
    exact ⟨vec 0,iso,read⟩
  · intro z hz σ
    obtain ⟨e,h⟩ := (rechart (fun _ : E => O) p 0 l law).1.2.2.2.2.2.2 i z
      (ij.2.2.2.2.2.1 hz)
    rw [frame]
    exact ⟨e,h⟩
  · have desc := law.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨Tv,tv⟩ := desc.2.1 l i
    obtain ⟨cfwd,⟨Fv,fv⟩,csemi⟩ := cMod a b
    let Rv := Tv ∘ Fv
    have localIso (X' L' K' : Set ((ℂ × ℂ) × ℂ))
        (h : OpModOvPair O 0 l i X' L') (h' : OpModOvPair O 0 i l L' X')
        (big : OpCompModBiPair J I c.affHom a b L' K') :
        (∀ j z z', opModIsAnalytic j X' z → opModIsAnalytic j X' z' → opModEqOn X' z z' →
          opModEqOn K' (F z) (F z')) ∧
        (∀ j z z', opModIsAnalytic j K' z → opModIsAnalytic j K' z' → opModEqOn K' z z' →
          opModEqOn X' (Rv z) (Rv z')) ∧
        (∀ j z, opModIsAnalytic j X' z →
          opModIsAnalytic j K' (F z) ∧ opModEqOn X' (Rv (F z)) z) ∧
        (∀ j z, opModIsAnalytic j K' z →
          opModIsAnalytic j X' (Rv z) ∧ opModEqOn K' (F (Rv z)) z) := by
      obtain ⟨te,_,_,ta⟩ := desc.1 l i X' L' h
      obtain ⟨re',_,_,ra,ru,ur⟩ := tv X' L' h h'
      obtain ⟨fe,_,_,fa⟩ := cfwd L' K' big.1
      obtain ⟨ve,_,_,va,vu,uv⟩ := fv L' K' big
      refine ⟨?_,?_,?_,?_⟩
      · intro j z z' hz hz' e
        exact fe j _ _ (ta j _ hz) (ta j _ hz') (te j z z' hz hz' e)
      · intro j z z' hz hz' e
        exact re' j _ _ (va j _ hz) (va j _ hz') (ve j z z' hz hz' e)
      · intro j z hz
        have an := ta j _ hz
        have bn := fa j _ an
        exact ⟨bn,mtChain (re' j _ _ (va j _ bn) an (vu j _ an)) (ru j _ hz)⟩
      · intro j z hz
        have an := va j _ hz
        have bn := ra j _ an
        exact ⟨bn,mtChain (fe j _ _ (ta j _ bn) an (ur j _ an)) (uv j _ hz)⟩
    have iso' := localIso Xi Xl Xt ij ji pair
    have active := ref.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
    have oldSemi (j : ℤ) (z : OpModSec) (hz : opModIsAnalytic j Xi z)
        (m : ℤ) (B' : F1ZSym) (hB : f1ZIsAnalytic m Y B') :
        opModEqOn Xl (τ (O.modAct 0 i B' z)) (J.modAct 0 a (φ B') (τ z)) ∧
        opModEqOn Xt (F (O.modAct 0 i B' z)) (I.modAct 0 b (f (φ B')) (F z)) := by
      have an := (old'.2.2.2.2.1 m _ hB).1
      have az := (desc.1 l i Xi Xl ij).2.2.2 j _ hz
      have tr := desc.2.2.1 l i Y M Xi Xl ij li lj ov my m j B' z hB hz
      have tr' := active.2.1 a M Xl m j _ _ la an az
      have step := mtChain tr (mtSymm tr')
      have in1 := law.2.2.2.2.2.1 i Y Xi m j _ _ li hB hz
      have in2 := lawJ.2.2.2.2.2.1 a M Xl m j _ _ la an az
      have in3 := (desc.1 l i Xi Xl ij).2.2.2 _ _ in1
      have left := (cfwd Xl Xt pair.1).1 (m + j) _ _ in3 in2 step
      have lb' : OpModDomLiftsInto I (c.affHom.base 0) b T Xt := h0.symm ▸ lb
      have right := csemi M T Xl Xt pair.1 la lb' td tm m j _ _ an az
      rw [h0] at right
      exact ⟨step,mtChain left right⟩
    have gen := generator_analytic li.2.2.2.1 li.2.2.2.2.1
    obtain ⟨fan,finv⟩ := iso'.2.2.1 0 opModGen0 gen
    refine ⟨Fv,Tv,gen,fan,finv,?_,?_,localIso⟩
    · intro j z hz
      have an := (desc.1 l i Xi Xl ij).2.2.2 j _ hz
      obtain ⟨bn,eq⟩ := iso'.2.2.1 j z hz
      refine ⟨an,bn,(fv Xl Xt pair).2.2.2.2.1 j _ an,eq,
        rmod Xl la.2.2.2.1 la.2.2.2.2.1 rl j _ an,
        smod Xt lb.2.2.2.1 lb.2.2.2.2.1 sk j _ bn,?_,?_⟩
      · intro m B' hB
        exact ⟨(eqAct m j B' z hB hz).2,(oldSemi j z hz m B' hB).2⟩
      · intro m B' hB
        exact oldSemi j z hz m (A p B') (art'.2.2.2.2.1 m B' hB).1
    · intro j z hz
      obtain ⟨an,eq⟩ := iso'.2.2.2 j z hz
      refine ⟨an,eq,?_⟩
      intro m B' hB
      have az := re.filtered m j B' (Rv z) hB an
      obtain ⟨fa,fu⟩ := iso'.2.2.1 (m + j) _ az
      have hK := (image hB).2
      have kZ := lawI.2.2.2.2.2.1 b T Xt m j _ _ lb hK hz
      have fz := (iso'.2.2.1 j _ an).1
      have ec := lawI.2.2.2.2.1 b T Xt m j _ _ _ _ lb hK hK fz hz (fun _ _ _ => rfl) eq
      have sem := (oldSemi j (Rv z) an m _ (art'.2.2.2.2.1 m B' hB).1).2
      have e := mtChain sem ec
      exact mtChain (iso'.2.1 (m + j) _ _ kZ fa (mtSymm e)) fu

end ProjectiveTwistorEinsteinGerms.Cards
end
