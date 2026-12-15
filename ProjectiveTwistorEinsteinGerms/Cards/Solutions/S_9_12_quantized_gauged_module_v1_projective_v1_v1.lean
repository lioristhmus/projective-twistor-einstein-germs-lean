module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_module_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_overlap_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_edge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_moving_action_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_old_module_angles_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_module_fibre_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩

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

end

private lemma tubeSmall {Y V : Set H3ModQ} {z h : ℝ} (hy : Y ⊆ V) :
    h3Tube Y z h ⊆ h3Tube V z h :=
  fun _ hv => ⟨hv.1,hy hv.2.1,hv.2.2⟩

set_option maxHeartbeats 570000 in
/-- Use the gauge through the prescribed phase and take the moving
action tube inside its domain. In each fibre, pull the common symbol
source back through the two old maps before using semilinearity.
Use the same inverse and moving frames throughout the restriction. -/
theorem S_9_12_quantized_gauged_module_v1_projective_v1_v1
    (overlap : T_9_12_quantized_module_overlap_v1_projective_v1)
    (gauge : T_9_12_quantized_gauged_edge_v1_projective_v1)
    (action : T_9_12_moving_action_v1_projective_v1)
    (angles : T_9_12_old_module_angles_v1_projective_v1)
    (remod : T_9_12_recharted_module_v1)
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (twistFibre : T_9_12_gauged_module_fibre_v1)
    (alg : T_f_1_local_model_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_9_12_quantized_gauged_module_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F n W cover
    s c u q d v r P pack π Q B i j w wj σ τ χ Φ φ G Ψ η K hc hu hd hv same
    si sj qi rj Bi Bj I J Λ Wi Wj Rv sky Bt St Ut Vt Wt f g A R' indep t ht x z₀
    hsT hzT H oH hH eqH
  have vi := cover.valid c u
  have vj := cover.valid d v
  obtain ⟨b₀,Λ₀,Wi₀,Wj₀,_,_,_,_,_,_,skyData⟩ := sky.2.2.2.2.2.2.2.2
  have bounds := skyData.2.2.2.2.2.2.2.2.2.2.2.2.2
  have inverse := bounds.1
  obtain ⟨Λ₁,Vi,Vj,_,_,_,_,parent⟩ := bounds.2
  have l₀ := parent.2.2.1
  have lI := parent.2.2.2.2.1
  have tI := parent.2.2.2.2.2.2.2.2.1
  have skyPair := parent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have sΛ := skyPair.2.1
  have ll := skyPair.2.2.1
  have qi' := skyPair.2.2.2.2.2.1
  have it := skyPair.2.2.2.2.2.2.1
  have chart := skyPair.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have family := skyPair.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have oΛ := chart.open_base
  have oi := chart.open_target
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,restrict,_⟩ :=
    angles F c d b₀ σ τ Λ Wi Wj chart s sΛ q qi'
  obtain ⟨hr,_,_,_,_,b,B₀,Δ₀,Ui,Uj,I₀,J₀,M₀,Z₀,N,X,pair,sΔ₀,qUi,_,_,_,dj,_,
    _,sB₀,si₀,sj₀,_,oi₀,ci₀,xi,_,im,mw,jw,zw,nw,maps,edge,fib⟩ :=
    overlap cover s c u q d v r hc hu hd hv same t ht
  have hx : z₀ ∈ Z₀ := ((maps _ sB₀).2.2 _ xi).1
  obtain ⟨Ω,D₀,T,oΩ,sΩ,ΩB,ΩT,oD,cD,zd,dz,dw,_,eq,gau,gmaps,_,_⟩ :=
    (gauge cover c u d v).1 edge sj₀ jw zw nw indep (pack s) sB₀ hsT z₀ hx hzT H oH hH eqH
  have oS := edge.transition.srcOpen.inter indep.fwd.srcOpen
  have cS : f1IsConic (N ∩ St) := fun y hy a ha =>
    ⟨edge.transition.srcConic _ hy.1 a ha,indep.fwd.srcConic _ hy.2 a ha⟩
  have target (μ) (hμ : μ ∈ Ω) : MapsTo (f μ) D₀ (N ∩ St) :=
    fun z hz => ⟨(gmaps μ hμ z hz).2.2.1.1,(gmaps μ hμ z hz).2.2.2.1⟩
  obtain ⟨_,small,pointed⟩ := action vi I
  have oPack : IsOpen (pack ⁻¹' Ω) := oΩ.preimage (thm912UnpackPointV1 k).symm.continuous
  obtain ⟨Δ,ρ,z,h,M,Z,oΔ,sΔ,subΔ,dI,di,hρ,subV,vI,inside,hz,lz,hh,lh,
    oM,cM,xM,mi,mI,mw',oZ,cZ,zZ,zd',zw',into,send,scales,_⟩ :=
    pointed s q t hu (lI (ll sΛ)) (tI (it qi')) ht (Λ ∩ (Δ₀ ∩ pack ⁻¹' Ω)) (Wi ∩ Ui) I₀ D₀
      (oΛ.inter (pair.open_base.inter oPack)) ⟨sΛ,sΔ₀,sΩ⟩ (oi.inter pair.open_target) ⟨qi',qUi⟩
      oi₀ ci₀ xi oD cD zd
  let V₀ := Metric.ball q ρ
  have oV : IsOpen V₀ := Metric.isOpen_ball
  have qV : q ∈ V₀ := Metric.mem_ball_self hρ
  have vWi : V₀ ⊆ Wi := subV.trans inter_subset_left
  have vUi : V₀ ⊆ Ui := subV.trans inter_subset_right
  have dΛ : Δ ⊆ Λ := subΔ.trans inter_subset_left
  have dΔ₀ : Δ ⊆ Δ₀ := fun _ hp => (subΔ hp).2.1
  have dΩ : Δ ⊆ pack ⁻¹' Ω := fun _ hp => (subΔ hp).2.2
  have imageUi : χ '' V₀ ⊆ Uj := by
    obtain ⟨_,_,map,_⟩ := angles F c d b σ τ Δ₀ Ui Uj pair s sΔ₀ q qUi
    exact image_subset_iff.mpr (fun _ hy => map (vUi hy))
  have insideJ := (prod_mono dΔ₀ imageUi).trans dj
  refine ⟨Ω,X,J₀,N,D₀,T,Δ,V₀,M,Z,?_⟩
  intro S act actJ tr tr' back F₀
  refine ⟨hr,oΩ,sΩ,ΩT,oD,cD,zd,dw,oS,cS,gau,fun μ hμ => ⟨eq μ hμ,target μ hμ⟩,
    oΔ,sΔ,dΛ,dΩ,oV,qV,vWi,(restrict V₀ vWi).2.2.2.1.mp oV,⟨q,qV,hr⟩,(restrict V₀ vWi).1,
    inside,insideJ,oM,cM,xM,oZ,cZ,zZ,zd',?_,?_⟩
  · intro p hp y hy l hl ξ
    obtain ⟨a₁,a₂,_⟩ := scales p hp y hy l hl
    obtain ⟨_,_,_,_,_,phase,_⟩ := fib p (dΔ₀ hp)
    exact ⟨a₁,a₂,target _ (dΩ hp) (zd' a₂),(phase y (vUi hy) l hl).2.2.2.2⟩
  intro Δ' Y oΔ' d' oY yV Zi Zj
  have yWi := yV.trans vWi
  have yUi := yV.trans vUi
  have yI := yV.trans vI
  have d'Ω := d'.trans dΩ
  have d'Λ := d'.trans dΛ
  have d'I := d'.trans dI
  have d'Λ₀ := (d'Λ.trans ll).trans l₀
  have hY := restrict Y yWi
  have oYj := hY.2.2.2.1.mp oY
  obtain ⟨mods,applyAct⟩ :=
    small Δ' Y z h M Z oΔ' d'I (d'.trans di) oY yI hz lz hh lh oM cM mI
      (mw'.trans vi.edge.innerSub) oZ cZ (zw'.trans vi.edge.revSub)
      (fun p hp => (into p (d' hp)).mono_left (tubeSmall yV)) (fun p hp => send p (d' hp))
  have un (p) (hp : p ∈ Δ') : g5IsNormalizedUnitary Z (T (pack p)) :=
    tools.1.1 D₀ Z _ oZ cZ zd' (gau.normalized _ (d'Ω hp))
  have Hpair := hY.2.2.2.2.2.2 Δ' d'Λ oΔ' oY
  have inv (p) (hp : p ∈ Δ') :=
    inverse p (d'Λ₀ hp) Zj Zi (Hpair.forward p hp) (Hpair.backward p hp)
  constructor
  · intro p hp μ U₀
    have pΩ : μ ∈ Ω := d'Ω hp
    have pB := ΩB pΩ
    obtain ⟨eQ,law,system,frame,gen,phase,_,windows⟩ := fib p (dΔ₀ (d' hp))
    obtain ⟨pair',rev,_,oldJ,_⟩ := windows Y yUi oY
    -- Cut the old operator domains by the actual new symbol source.
    let J' := J₀ ∩ G wj μ ⁻¹' S
    let Y' := M₀ ∩ Φ μ ⁻¹' J'
    obtain ⟨oJ',cJ'⟩ := cutPhase edge.backJ pB oS cS
    obtain ⟨oY',cY'⟩ := cutPhase edge.old pB oJ' cJ'
    have zY : MapsTo (Ψ w μ) Z Y' := by
      intro a ha
      have aD := zd' ha
      exact ⟨(gmaps μ pΩ _ aD).1,(gmaps μ pΩ _ aD).2.1,
        (congrArg (fun z => z ∈ S) (eq μ pΩ aD)).mpr (target μ pΩ aD)⟩
    have mY : M ⊆ Y' := by
      intro a ha
      have h₁ := zY (send p (d' hp) ha)
      exact (congrArg (fun z => z ∈ Y') (vi.edge.left μ (si₀ pB) a (vi.edge.innerSub (mw' ha)))).mp h₁
    have mJ : MapsTo (Φ μ) M J' := fun _ ha => (mY ha).2
    have liftJ : OpModDomLiftsInto (B p) p.2 j J' Zj := by
      refine reliftCone oldJ.lift oJ' cJ' (inter_subset_left.trans oldJ.lift.2.2.1) ?_
      rintro _ ⟨y,hy,rfl⟩ a ha
      have hy' := originalRay vj (h := p) (z := χ y)
        (insideJ ⟨d' hp,⟨y,yV hy,rfl⟩⟩)
      obtain ⟨_,hn,e,_⟩ := phase y (yUi hy) 1 one_ne_zero
      have hm := mJ (scales p (d' hp) y (yV hy) 1 one_ne_zero).1
      have ha' := allScales cJ' hn ((congrArg (fun z => z ∈ J') e).mp hm) a ha
      exact (congrArg (fun y => f1ContactToPhase y a ∈ J') hy').mp ha'
    have hM : M₀ ⊆ (B p).OOp i j :=
      (congrArg (fun C : IndependentOperatorTuple ι => M₀ ⊆ C.OOp i j) eQ).mp (maps μ pB).1
    have use := remod Q μ p.2 i
    change Q μ = B p at eQ
    rw [eQ] at use
    have pa := ((use law).2 vi.edge (si₀ pB)).2.2
    obtain ⟨_,mj,forward⟩ := pa j edge pB Y' J' Z S M Zi Zj oY' cY' inter_subset_left
      (inter_subset_left.trans (mw.trans vi.edge.innerSub)) oZ cZ (zd'.trans dz) zw'
      oS cS inter_subset_left pair' (mods p hp).lift mw' mY ((mi.trans im).trans hM)
      liftJ inter_subset_left (send p (d' hp)) zY (fun _ hy => hy.2) (fun _ hy => hy.2)
    have mapZ : MapsTo (f μ) Z S := fun _ ha => target μ pΩ (zd' ha)
    have hA := indep.fwd.sheaf μ (ΩT pΩ) S Z oS cS inter_subset_right
      oZ cZ ((zd'.trans dw).trans indep.innerSub) mapZ
    have inner (m P) (hP : f1ZIsAnalytic m S P) :
        f1ZIsAnalytic m Z (A μ P) ∧ f1ZEqOn Z (K μ P) (g5Ad U₀ m (A μ P)) :=
      ⟨(hA.2.2.2.2.1 m P hP).1,gau.inner.sections μ pΩ S Z oS cS Subset.rfl oZ cZ zd' mapZ m P hP⟩
    have semi (l b) (hb : opModIsAnalytic l Zj b) (m P) (hP : f1ZIsAnalytic m S P) :
        f1ZIsAnalytic m Z (K μ P) ∧ opModEqOn Zi (tr p (actJ p P b)) (act p (K μ P) (tr p b)) :=
      let h₁ := (forward l b hb).2.2 m P hP
      ⟨h₁.1,h₁.2.2⟩
    obtain ⟨sem,third,reverse,root⟩ := twistFibre law pair' rev (mods p hp) mj
      (un p hp) inner semi (inv p hp).2
    refine ⟨pair',rev,mods p hp,⟨J',mj⟩,un p hp,system,frame,gen,inner,sem,third,reverse,root,?_⟩
    intro y hy l hl
    have hg : opModIsAnalytic 0 Zj opModGen0 :=
      lin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ pair'.1 pair'.2.1
    exact ((root ⟨_,hg⟩).1 _ (conePt hy hl)).trans (phase y (yUi hy) l hl).2.2.2.2.2.1
  -- Use the regularity of the original transport in exactly these two
  -- frames. Neither the inverse nor the moving charts are selected again.
  have old := ((family _ Y oYj hY.1 oY yWi).2 Δ' oΔ' d'Λ).2.2
    (fun _ hy => mem_image_of_mem χ hy) hY.2.2.1
  have hpAn : AnalyticOnNhd ℂ pack Δ' :=
    fun p _ => ((thm912UnpackPointV1 k).symm : H1PassivePointV1 k →L[ℂ] P).analyticAt p
  have hT := pull.1 pack Δ' Ω D₀ 0 T oΔ' hpAn d'Ω gau.symbol
  have hTa := pull.1 pack Δ' Ω D₀ 0 _ oΔ' hpAn d'Ω gau.adjoint
  have regular (R : H1PassivePointV1 k → F1ZSym) (hR : f4FamilyIsAnalytic 0 Δ' D₀ R)
      (l : ℤ) (b : H1PassivePointV1 k → OpModSec)
      (hb : ∀ p ∈ Δ', opModIsAnalytic l Zi (b p))
      (hj : h4JointModuleFamilyV1 Δ' Y l (fun p => I.iso p (b p))) :
      h4JointModuleFamilyV1 Δ' Y l (fun p => I.iso p (act p (R p) (b p))) := by
    have hact := applyAct 0 l R b (Subset.refl _) zd' (Subset.refl _) (Subset.refl _) hR hb hj
    simpa only [zero_add] using hact.2.2.2.1
  constructor
  · intro l b hb hj
    have oldTr := (old.2.2.1 l b hb hj).2.2.1
    have htr (p) (hp : p ∈ Δ') := ((inv p hp).1 l _ (hb p hp)).1
    have htr' (p) (hp : p ∈ Δ') : opModIsAnalytic l Zi (tr' p (b p)) :=
      orderZero (mods p hp) (tools.1.2.1 Z _ (un p hp)).1 (htr p hp)
    have twisted := regular _ hTa l _ htr oldTr
    refine ⟨twisted,oldTr,regular _ hT l _ htr' twisted,eqJets jets
      (v := fun p => I.iso p (tr p (b p)))
      (w := fun p => I.iso p (act p (T (pack p)) (tr' p (b p)))) oΔ' oY oldTr ?_⟩
    intro p hp
    have ch := I.chosen p (d'I hp)
    have hl := ch.2.2.2.2.2.2.2.2.2.2.2.2 Y oY yI
    have law := F.base.locally_standard p (F.base.rootParent_inside c (I.root (d'I hp)))
    have hw : {pt ∈ (B p).modDom p.2 i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ Y} = h1SymbolCone Y := by
      ext pt
      constructor
      · rintro ⟨hm,hy⟩
        exact ⟨hy,((law.1 _).2 pt hm).1⟩
      · rintro ⟨hy,hn⟩
        exact ⟨by simpa using ch.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (yI hy) pt.2 hn,hy⟩
    dsimp only [B,i] at hw
    rw [hw] at hl
    have hU := un p hp
    exact (hl.1 l _ _ (htr p hp) (orderZero (mods p hp) hU.1 (htr' p hp))
      (revSec (cancelAct alg (mods p hp) hU.1 (tools.1.2.1 Z _ hU).1 hU.2.2.2 (htr p hp)))).1
  · intro l b hb hj
    have h₁ := regular _ hT l b hb hj
    exact (old.2.2.2 l _ (fun p hp => orderZero (mods p hp) (un p hp).1 (hb p hp)) h₁).2.2.1

end ProjectiveTwistorEinsteinGerms.Cards
end
