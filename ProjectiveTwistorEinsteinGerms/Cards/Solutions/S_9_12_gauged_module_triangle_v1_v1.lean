module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_module_triangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_module_fibre_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Restriction of a test symbol does not require any extension from
-- the common cone to either of the original source windows.
private theorem restrictSymbol {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]

private lemma alignGauges (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    {Ψ Φ G' Ψ' t : P → F1PhasePt → F1PhasePt} {k φ A' k' H : P → F1ZSym → F1ZSym}
    {T U : P → F1ZSym} {p : P} {W : Set F1PhasePt} (ow : IsOpen W) (cw : f1IsConic W)
    (both : ∃ Ω X J S Z N Ω' X₀ J₀ S₀ Z₀ N₀,
        h912GaugedEdgeV1 Ω X J S Z N Ψ Φ G' Ψ' t k φ A' k' H U ∧
        p ∈ Ω ∧ W ⊆ Z ∧
        h912GaugedEdgeV1 Ω' X₀ J₀ S₀ Z₀ N₀ Ψ Φ G' Ψ' t k φ A' k' H T ∧
        p ∈ Ω' ∧ W ⊆ Z₀ ∧ IsOpen S₀ ∧ f1IsConic S₀ ∧ MapsTo (t p) W S₀) :
    f1ZEqOn W (T p) (U p) ∧ g5IsNormalizedUnitary W (T p) ∧
    g5IsNormalizedUnitary W (U p) ∧
    ∀ V, IsOpen V → f1IsConic V → MapsTo (t p) W V →
      ∀ m A, f1ZIsAnalytic m V A →
      f1ZEqOn W (h912RechartOpV1 k φ A' p A) (g5Ad (T p) m (H p A)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,S,_,_,g,hp,wg,b,hb,wb,os,cs,ms⟩ := both
  have ht := tools.1.1 _ _ _ ow cw wb (b.normalized _ hb)
  have inner (V) (ov : IsOpen V) (cv : f1IsConic V) (mv : MapsTo (t p) W V)
      (m A) (ha : f1ZIsAnalytic m V A) :
      f1ZEqOn W (h912RechartOpV1 k φ A' p A) (g5Ad (T p) m (H p A)) := by
    have oi := ov.inter os
    have ci : f1IsConic (V ∩ S) := fun z hz a h => ⟨cv _ hz.1 a h,cs _ hz.2 a h⟩
    exact b.inner.sections p hb (V ∩ S) W oi ci inter_subset_right ow cw wb
      (fun _ hz => ⟨mv hz,ms hz⟩) m A (restrictSymbol oi ci inter_subset_left ha)
  exact ⟨g.unique _ hp W ow cw wg _ ht (fun V ov cv _ mv => inner V ov cv mv 0),
    ht,tools.1.1 _ _ _ ow cw wg (g.normalized _ hp),inner⟩

private lemma cutPhase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Set E} {S M N : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {A : E → F1ZSym → F1ZSym} (h : h912ForwardEdgeV1 B S M f A)
    {p : E} (hp : p ∈ B) (oN : IsOpen N) (cN : f1IsConic N) :
    IsOpen (M ∩ f p ⁻¹' N) ∧ f1IsConic (M ∩ f p ⁻¹' N) := by
  have hc : ContinuousOn (f p) M :=
    h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)
  refine ⟨hc.isOpen_inter_preimage h.tgtOpen oN,?_⟩
  intro z hz a ha
  refine ⟨h.tgtConic z hz.1 a ha,?_⟩
  change f p (z.1,a • z.2) ∈ N
  rw [h.homog p hp z hz.1 a ha]
  exact cN _ hz.2 a ha

-- Recover semilinearity on the small middle cone. Both preimages are
-- taken in the same fibre and the original lifted sections are retained.
private lemma firstEdge (remod : T_9_12_recharted_module_v1)
    (twist : T_9_12_gauged_module_fibre_v1)
    {ι : Type} {Q : P → IndependentOperatorTuple ι} {p : P} {x : MPt} {i j : ι}
    {Gi Ψi Gj Ψj f : P → F1PhasePt → F1PhasePt} {Ai ki Aj kj A : P → F1ZSym → F1ZSym}
    {D I L : Set F1PhasePt} {Zi Zj : Set ((ℂ × ℂ) × ℂ)} {T : F1ZSym}
    {Bi Si Vi Ni Wi Ω X J M Z N Bt St Dt}
    (inv : h912InverseEdgeV1 Bi Si Vi Ni Wi Gi Ψi Ai ki)
    (edge : h912RechartedEdgeV1 Ω X J M Z N Ψi (h912OldPhaseV1 Q i j) Gj Ψj
      ki (h912OldOpV1 Q i j) Aj kj)
    (ind : h912ForwardEdgeV1 Bt St Dt f A)
    (oD : IsOpen D) (cD : f1IsConic D) (oI : IsOpen I) (cI : f1IsConic I)
    (dz : D ⊆ Z) (dn : D ⊆ Ni) (dt : D ⊆ Dt) (isub : I ⊆ N) (it : I ⊆ St) (mv : M ⊆ Vi)
    (pi : p ∈ Bi) (po : p ∈ Ω) (pt : p ∈ Bt)
    (eq : EqOn (h912RechartPhaseV1 Ψi (h912OldPhaseV1 Q i j) Gj p) (f p) D)
    (map : MapsTo (f p) D I) (mo : M ⊆ (Q p).OOp i j)
    (law : OpIsLocallyStandardModuleAtV2 (Q p) x)
    (pair : OpModOvPair (Q p) x i j Zj Zi) (rev : OpModOvPair (Q p) x j i Zi Zj)
    (li : OpModDomLiftsInto (Q p) x i L Zi) (lw : L ⊆ Wi) (lm : MapsTo (Gi p) L D)
    (lj : OpModDomLiftsInto (Q p) x j J Zj)
    (image : ∀ y ∈ Zj, Gj p (h1SymbolSkyLift (Q p) x j y) ∈ I)
    (un : g5IsNormalizedUnitary D T)
    (inner : ∀ m H, f1ZIsAnalytic m I H →
      f1ZEqOn D (h912RechartOpV1 ki (h912OldOpV1 Q i j) Aj p H) (g5Ad T m (A p H))) :
    let act := h912RechartActV1 (Q p) x i (Ai p)
    let actJ := h912RechartActV1 (Q p) x j (Aj p)
    let tr := (Q p).tauMod x i j
    let a := fun v => act (f1ZAdjoint 0 T) (tr v)
    h912RechartedModuleV1 (Q p) x i (Ai p) L D Zi ∧
    (∃ J', h912RechartedModuleV1 (Q p) x j (Aj p) J' I Zj) ∧
    h4IsOpModSemiOn I Zj Zi actJ act (A p) a ∧
    ∀ d v, opModIsAnalytic d Zj v → opModEqOn Zi (tr v) (act T (a v)) := by
  intro act actJ tr a
  let Φ := h912OldPhaseV1 Q i j
  let J' := J ∩ Gj p ⁻¹' I
  let Y := M ∩ Φ p ⁻¹' J'
  obtain ⟨oj,cj⟩ := cutPhase edge.backJ po oI cI
  obtain ⟨oy,cy⟩ := cutPhase edge.old po oj cj
  have ψ : MapsTo (Ψi p) D Y := by
    intro y hy
    have h := edge.outI.maps p po (dz hy)
    exact ⟨h,edge.old.maps p po h,(congrArg (fun z => z ∈ I) (eq hy)).mpr (map hy)⟩
  have ly : L ⊆ Y := fun z hz =>
    (congrArg (fun q => q ∈ Y) (inv.left p pi z (inv.innerSub (lw hz)))).mp (ψ (lm hz))
  have lift : OpModDomLiftsInto (Q p) x j J' Zj := by
    refine ⟨oj,cj,inter_subset_left.trans lj.2.2.1,lj.2.2.2.1,lj.2.2.2.2.1,lj.2.2.2.2.2.1,?_⟩
    intro y hy
    have h := lj.2.2.2.2.2.2 y hy
    exact ⟨h.1,h.2,image y hy⟩
  obtain ⟨mi,mj,semi⟩ := ((remod Q p x i law).2 inv pi).2.2 j edge po
    Y J' D I L Zi Zj oy cy inter_subset_left (inter_subset_left.trans mv)
    oD cD dz dn oI cI isub pair li lw ly (ly.trans (inter_subset_left.trans mo))
    lift inter_subset_left lm ψ (fun _ h => h.2) (fun _ h => h.2)
  have ha := ind.sheaf p pt I D oI cI it oD cD dt map
  have desc := law.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨R,hr⟩ := desc.2.1 i j
  obtain ⟨_,_,_,ran,_,right⟩ := hr Zj Zi pair rev
  have tw := twist law pair rev mi mj un
    (fun m H hH => ⟨(ha.2.2.2.2.1 m H hH).1,inner m H hH⟩)
    (fun d v hv m H hH =>
      let h := (semi d v hv).2.2 m H hH
      ⟨h.1,h.2.2⟩)
    (R := R) (fun d v hv => ⟨ran d v hv,right d v hv⟩)
  exact ⟨mi,⟨J',mj⟩,tw.1,fun d v hv => (tw.2.1 d v hv).1⟩

end

section
variable {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {Ai Aj K A : F1ZSym → F1ZSym} {M Z J S : Set F1PhasePt}
    {Zi Zj : Set ((ℂ × ℂ) × ℂ)} {U : F1ZSym}

private lemma chainSec {v w b : OpModSec} (e : opModEqOn Zi v w) (f : opModEqOn Zi w b) :
    opModEqOn Zi v b := fun l z hz => (e l z hz).trans (f l z hz)

private lemma revSec {v w : OpModSec} (e : opModEqOn Zi v w) :
    opModEqOn Zi w v := fun l z hz => (e l z hz).symm

private lemma orderZero (mi : h912RechartedModuleV1 O x i Ai M Z Zi)
    {d : ℤ} {b : OpModSec} (hU : f1ZIsAnalytic 0 Z U) (hb : opModIsAnalytic d Zi b) :
    opModIsAnalytic d Zi (h912RechartActV1 O x i Ai U b) := by
  simpa only [zero_add] using mi.filtered 0 d _ _ hU hb

private lemma cancelAct (alg : T_f_1_local_model_v1)
    (mi : h912RechartedModuleV1 O x i Ai M Z Zi)
    {V : F1ZSym} (hU : f1ZIsAnalytic 0 Z U) (hV : f1ZIsAnalytic 0 Z V)
    (e : f1ZEqOn Z (f1ZProd 0 0 U V) f1ZOne) {d : ℤ} {b : OpModSec}
    (hb : opModIsAnalytic d Zi b) :
    let act := h912RechartActV1 O x i Ai
    opModEqOn Zi (act U (act V b)) b := by
  have cl := alg.2.2.2.2.2.2.2.2.2.2.1
  have one := cl.2.1 Z mi.newOpen mi.newConic
  have prod := cl.2.2.2.2.2.2.2.1 Z 0 0 U V hU hV
  exact chainSec (revSec (mi.mul 0 0 d _ _ _ hU hV hb))
    (chainSec (mi.congr 0 d _ _ _ _ prod one hb hb e (fun _ _ _ => rfl)) (mi.one d _ hb))

private lemma third (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mi : h912RechartedModuleV1 O x i Ai M Z Zi)
    {T : F1ZSym} (ht : g5IsNormalizedUnitary Z T) (hu : g5IsNormalizedUnitary Z U)
    (eq : f1ZEqOn Z T U) {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d Zi v) :
    let act := h912RechartActV1 O x i Ai
    let b := act (f1ZAdjoint 0 T) v
    opModIsAnalytic d Zi b ∧ opModEqOn Zi v (act U b) := by
  have ha := (tools.1.2.1 Z _ ht).1
  have hb := orderZero mi ha hv
  exact ⟨hb,chainSec (revSec (cancelAct alg mi ht.1 ha ht.2.2.2 hv))
    (mi.congr 0 d _ _ _ _ ht.1 hu.1 hb hb eq (fun _ _ _ => rfl))⟩

private lemma injectiveAct (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mi : h912RechartedModuleV1 O x i Ai M Z Zi)
    (hu : g5IsNormalizedUnitary Z U) {d : ℤ} {v w : OpModSec}
    (hv : opModIsAnalytic d Zi v) (hw : opModIsAnalytic d Zi w)
    (e : opModEqOn Zi (h912RechartActV1 O x i Ai U v) (h912RechartActV1 O x i Ai U w)) :
    opModEqOn Zi v w := by
  have ha := (tools.1.2.1 Z _ hu).1
  exact chainSec (revSec (cancelAct alg mi ha hu.1 hu.2.2.1 hv)) (chainSec
    (mi.congr 0 d _ _ _ _ ha ha (orderZero mi hu.1 hv) (orderZero mi hu.1 hw)
      (fun _ _ _ => rfl) e) (cancelAct alg mi ha hu.1 hu.2.2.1 hw))

-- The old composite is expanded with the first two doubles and with
-- the direct double. The order of factors in both products matters.
private lemma compose (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (mi : h912RechartedModuleV1 O x i Ai M Z Zi)
    (mj : h912RechartedModuleV1 O x j Aj J S Zj)
    {T₁ U₁ T₂ U₂ T₃ U₃ Cs Ct : F1ZSym}
    (ht : g5IsNormalizedUnitary Z T₁) (hu : g5IsNormalizedUnitary Z U₁)
    (e₁ : f1ZEqOn Z T₁ U₁)
    (ht₂ : g5IsNormalizedUnitary S T₂) (hu₂ : g5IsNormalizedUnitary S U₂)
    (e₂ : f1ZEqOn S T₂ U₂)
    (ht₃ : g5IsNormalizedUnitary Z T₃) (hu₃ : g5IsNormalizedUnitary Z U₃)
    (e₃ : f1ZEqOn Z T₃ U₃)
    (cs : f1ZIsAnalytic 0 Z Cs) (ct : g5IsNormalizedUnitary Z Ct)
    (ha : g5IsNormalizedUnitary Z (A U₂)) :
    let act := h912RechartActV1 O x i Ai
    let actJ := h912RechartActV1 O x j Aj
    let tr := O.tauMod x i j
    let a := fun v => act (f1ZAdjoint 0 T₁) (tr v)
    let R := f1ZProd 0 0 U₁ (A U₂)
    let X := f1ZProd 0 0 R Ct
    let Y := f1ZProd 0 0 Cs U₃
    f1ZEqOn Z X Y →
    h4IsOpModSemiOn S Zj Zi actJ act A a →
    (∀ d v, opModIsAnalytic d Zj v → opModEqOn Zi (tr v) (act T₁ (a v))) →
    ∀ d v w, opModIsAnalytic d Zj v → opModIsAnalytic d Zi w →
    opModEqOn Zi (tr v) (act Cs w) →
    let b := actJ (f1ZAdjoint 0 T₂) v
    let c := act (f1ZAdjoint 0 T₃) w
    let u := a b
    let z := act Ct c
    opModIsAnalytic d Zj b ∧ opModIsAnalytic d Zi c ∧
    opModIsAnalytic d Zi u ∧ opModIsAnalytic d Zi z ∧
    opModEqOn Zi (tr v) (act R u) ∧ opModEqOn Zi (tr v) (act Y c) ∧
    opModEqOn Zi (tr v) (act X c) ∧ opModEqOn Zi u z := by
  intro act actJ tr a R X Y xy semi first d v w hv hw old b c u z
  have hr : g5IsNormalizedUnitary Z R := tools.1.2.2.1 Z _ _ hu ha
  have hx : g5IsNormalizedUnitary Z X := tools.1.2.2.1 Z _ _ hr ct
  have hy : f1ZIsAnalytic 0 Z Y := alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 Z 0 0 _ _ cs hu₃.1
  obtain ⟨hb,eb⟩ := third alg tools mj ht₂ hu₂ e₂ hv
  obtain ⟨hc,ec⟩ := third alg tools mi ht₃ hu₃ e₃ hw
  have hu' := semi.2.2.2.1 d b hb
  have hz := orderZero mi ct.1 hc
  have hv' := semi.2.2.2.1 d v hv
  have mid : opModEqOn Zi (a v) (act (A U₂) u) :=
    chainSec (semi.1 d _ _ hv (orderZero mj hu₂.1 hb) eb)
      (semi.2.2.2.2 0 d _ _ hu₂.1 hb)
  have er : opModEqOn Zi (tr v) (act R u) :=
    chainSec (first d v hv) (chainSec
      (mi.congr 0 d _ _ _ _ ht.1 hu.1 hv' (orderZero mi ha.1 hu') e₁ mid)
      (revSec (mi.mul 0 0 d _ _ _ hu.1 ha.1 hu')))
  have ey : opModEqOn Zi (tr v) (act Y c) :=
    chainSec old (chainSec
      (mi.congr 0 d _ _ _ _ cs cs hw (orderZero mi hu₃.1 hc) (fun _ _ _ => rfl) ec)
      (revSec (mi.mul 0 0 d _ _ _ cs hu₃.1 hc)))
  have ex : opModEqOn Zi (tr v) (act X c) :=
    chainSec ey (revSec (mi.congr 0 d _ _ _ _ hx.1 hy hc hc xy (fun _ _ _ => rfl)))
  exact ⟨hb,hc,hu',hz,er,ey,ex,injectiveAct alg tools mi hr hu' hz
    (chainSec (revSec er) (chainSec ex (mi.mul 0 0 d _ _ _ hr.1 ct.1 hc)))⟩

private lemma frameCongr {Y V : Set H3ModQ} {q r t ψ K F F'}
    (law : OpIsLocallyStandardModuleAtV2 O x)
    (ch : H1ChosenStraighteningV1 O x i q V r t ψ K F F') (oy : IsOpen Y) (yv : Y ⊆ V)
    {d : ℤ} {v w : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone Y) v)
    (hw : opModIsAnalytic d (h1SymbolCone Y) w) (he : opModEqOn (h1SymbolCone Y) v w) :
    opModEqOn (h1SymbolCone Y) (F v) (F w) := by
  have hl := ch.2.2.2.2.2.2.2.2.2.2.2.2 Y oy yv
  have e : {pt ∈ O.modDom x i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ Y} = h1SymbolCone Y := by
    ext pt
    constructor
    · rintro ⟨hm,hy⟩
      exact ⟨hy,((law.1 _).2 pt hm).1⟩
    · rintro ⟨hy,hn⟩
      exact ⟨by simpa using ch.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (yv hy) pt.2 hn,hy⟩
  rw [e] at hl
  exact (hl.1 d _ _ hv hw he).1

end

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext q
  change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
  rw [vec_eta]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩

-- Fibrewise equality on an open cone transfers all parts of the
-- definition, including analyticity of the new representative itself.
private lemma fibre_congr {V : Set H3ModQ} {d : ℤ} {v w : OpModSec}
    (hv : opModIsAnalytic d (h1SymbolCone V) v)
    (he : opModEqOn (h1SymbolCone V) w v) :
    opModIsAnalytic d (h1SymbolCone V) w := by
  have h := hv.2
  rw [cone_eq] at h
  have eq (r : ℕ) (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      h3ModPiece (opModToH3Form d w) r p = h3ModPiece (opModToH3Form d v) r p :=
    he _ _ (conePt hp.1 hp.2)
  refine ⟨fun a ha p hp => (he a p hp).trans (hv.1 a ha p hp),?_⟩
  rw [cone_eq]
  refine ⟨h.1,h.2.1,h.2.2.1,fun r => ⟨?_,?_⟩,?_⟩
  · intro p hp
    exact ((h.2.2.2.1 r).1 p hp).congr
      (Filter.eventually_of_mem (h.1.mem_nhds hp) fun x hx => (eq r x hx).symm)
  · intro p hp c hc
    rw [eq r _ (h.2.1 p hp c hc),eq r _ hp]
    exact (h.2.2.2.1 r).2 p hp c hc
  · intro K hK hs
    obtain ⟨M,A,hM,hA,hf⟩ := h.2.2.2.2 K hK hs
    refine ⟨M,A,hM,hA,fun r p hp => ?_⟩
    change ‖h3ModPiece (opModToH3Form d w) r p‖ ≤ _
    rw [eq r p (hs hp)]
    exact hf r p hp

-- Equality on the full punctured cone preserves the compact estimates.
private lemma joint_congr {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hv : h4JointModuleFamilyV1 Ω V d v)
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (w μ) (v μ)) :
    h4JointModuleFamilyV1 Ω V d w := by
  have eq (μ : E) (hμ : μ ∈ Ω) (r : ℕ) (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      opModToH3Form d (w μ) r p.1 p.2 = opModToH3Form d (v μ) r p.1 p.2 :=
    he μ hμ _ ((p.1 0,p.1 1),p.2) ⟨by simpa only [vec_eta] using hp.1,hp.2⟩
  refine ⟨fun p hp => fibre_congr (hv.1 p hp) (he p hp),?_,?_⟩
  · intro r x hx
    refine (hv.2.1 r x hx).congr ?_
    filter_upwards [(hΩ.prod (show IsOpen (h3ConeDom V) from hV.prod isOpen_ne)).mem_nhds hx] with y hy
    exact (eq _ hy.1 r _ hy.2).symm
  · intro K W hK hk hW hsub
    obtain ⟨M,A,hM,hA,hf⟩ := hv.2.2 K W hK hk hW hsub
    refine ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,?_⟩⟩
    intro r p hp
    change ‖opModToH3Form d (w μ) r p.1 p.2‖ ≤ M * A ^ r * (r.factorial : ℝ)
    rw [eq μ (hk hμ) r p (hsub hp)]
    exact (hf μ hμ).2.2 r p hp

private lemma eqJets (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {Z : Set H3ModQ} {l : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z)
    (hv : h4JointModuleFamilyV1 Δ Z l v)
    (he : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    ∀ (a : ℤ) (n : ℕ) (z : E × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Z →
      h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2) := by
  have ho : IsOpen (Δ ×ˢ h3ConeDom Z) := hΔ.prod (hZ.prod isOpen_ne)
  intro a n z hz
  refine (jets (E × H3ModPt) ℂ ℂ).2.1 n z _ _ ?_
    (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
      he _ hx.1 a _ (conePt hx.2.1 hx.2.2))
  by_cases ha : l < a
  · exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
        ((hv.1 _ hx.1).1 a ha _ (conePt hx.2.1 hx.2.2)).symm)
  · have e : a = l - ((l - a).toNat : ℤ) := by omega
    rw [e]
    exact hv.2.1 (l - a).toNat z hz

end

set_option maxHeartbeats 600000 in
/-- Restrict every symbol at its true source, compare the two sets of
gauges and cancel the product acting on the original sections. Finally
carry the resulting equality to the chosen moving frame. -/
theorem S_9_12_gauged_module_triangle_v1_v1
    (remod : T_9_12_recharted_module_v1)
    (twist : T_9_12_gauged_module_fibre_v1)
    (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (jets : T_h_5_finite_analytic_jets_v1) : T_9_12_gauged_module_triangle_v1 := by
  intro E P ι _ _ _ _ Q μ x i j l Gi Ψi Gj Ψj Gl Ψl f h m
    Ai ki Aj kj Al kl A B C T₁ T₂ T₃ U₁ U₂ U₃ Ct Δ Yi Yj Yl D I O Zi Zj Zl Φ φ
    act actJ tr a b c Cs R X' Y' gauges
    Bi Si Vi Ni Wi Ω X J M Z N Bt St Dt inv edge ind oΔ oi _ _ oD cD oI cI
    dz dn dt isub it mv atPoint
  have fibre :
      ∀ z ∈ Δ,
        let p := μ z
        f1ZEqOn D (T₁ p) (U₁ p) ∧ f1ZEqOn I (T₂ p) (U₂ p) ∧ f1ZEqOn D (T₃ p) (U₃ p) ∧
        g5IsNormalizedUnitary D (R p) ∧
        h4IsOpModSemiOn I Zj Zi (actJ z) (act z) (A p) (a z) ∧
        ∀ d v, opModIsAnalytic d Zl v →
          let n := tr z i j (tr z j l v)
          let u := a z (b z v)
          let w := act z (Ct p) (c z v)
          opModIsAnalytic d Zj (b z v) ∧ opModIsAnalytic d Zi (c z v) ∧
          opModIsAnalytic d Zi u ∧ opModIsAnalytic d Zi w ∧
          opModEqOn Zi n (act z (R p) u) ∧ opModEqOn Zi n (act z (Y' p) (c z v)) ∧
          opModEqOn Zi n (act z (X' p) (c z v)) ∧ opModEqOn Zi u w := by
    intro z hz p
    obtain ⟨pi,po,pt,eq,map,mo,law,pair,rev,jl,il,⟨L,li,lw,lm⟩,lj,image,
      g₁,g₂,g₃,cs,ct,xy,old⟩ := atPoint z hz
    obtain ⟨e₁,t₁,u₁,inner⟩ := alignGauges tools oD cD g₁
    obtain ⟨e₂,t₂,u₂,_⟩ := alignGauges tools oI cI g₂
    obtain ⟨e₃,t₃,u₃,_⟩ := alignGauges tools oD cD g₃
    obtain ⟨mi,⟨J',mj⟩,semi,third₁⟩ := firstEdge remod twist inv edge ind oD cD oI cI
      dz dn dt isub it mv pi po pt eq map mo law pair rev li lw lm lj image t₁ (inner I oI cI map)
    have ha := tools.1.2.2.2.1 _ _ I D _ _ _ (ind.sheaf p pt) oI cI it oD cD dt map u₂
    have desc := law.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨e₁,e₂,e₃,tools.1.2.2.1 _ _ _ u₁ ha,semi,?_⟩
    intro d v hv
    exact compose (A := A p) alg tools mi mj t₁ u₁ e₁ t₂ u₂ e₂ t₃ u₃ e₃ cs ct ha
      xy semi third₁ d _ _ ((desc j l Zl Zj jl).2.2.2 d v hv)
      ((desc i l Zl Zi il).2.2.2 d v hv) (old d v hv)
  refine ⟨fibre,?_⟩
  intro F G H chart reg₁ reg₂ d v hv joint lhs rhs
  have read (z) (hz : z ∈ Δ) := (fibre z hz).2.2.2.2.2 d _ (hv z hz)
  have left : h4JointModuleFamilyV1 Δ Yi d lhs :=
    reg₁ d (fun z => b z (v z)) (fun z hz => (read z hz).1) (reg₂ d v hv joint)
  have eq (z) (hz : z ∈ Δ) : opModEqOn Zi (lhs z) (rhs z) := by
    obtain ⟨_,_,_,_,_,_,_,yv,ch⟩ := chart z hz
    obtain ⟨_,_,hu,hw,_,_,_,e⟩ := read z hz
    exact frameCongr (atPoint z hz).2.2.2.2.2.2.1 ch oi yv hu hw e
  exact ⟨eq,left,joint_congr (w := rhs) oΔ oi left (fun z hz => revSec (eq z hz)),
    eqJets jets (w := rhs) oΔ oi left eq⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
