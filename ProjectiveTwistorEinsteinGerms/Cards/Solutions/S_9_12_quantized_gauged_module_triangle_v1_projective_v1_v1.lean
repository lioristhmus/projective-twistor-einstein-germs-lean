module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_module_triangle_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_module_triangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_triangle_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_overlap_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_moving_action_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext q
  change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
  rw [vec_eta]

private lemma fibreRestrict {V Z : Set H3ModQ} {d : ℤ} {v : OpModSec}
    (ho : IsOpen Z) (hz : Z ⊆ V) (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    opModIsAnalytic d (h1SymbolCone Z) v := by
  have hs : h3ConeDom Z ⊆ h3ConeDom V := fun _ hp => ⟨hz hp.1,hp.2⟩
  obtain ⟨hf,ha⟩ := hv
  refine ⟨fun k hk p hp => hf k hk p ⟨hz hp.1,hp.2⟩,?_⟩
  rw [cone_eq] at ha ⊢
  exact ⟨ho.prod isOpen_ne,fun _ hp c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩,fun _ hp => hp.2,
    fun r => ⟨(ha.2.2.2.1 r).1.mono hs,fun p hp => (ha.2.2.2.1 r).2 p (hs hp)⟩,
    fun K hK hk => ha.2.2.2.2 K hK (hk.trans hs)⟩

private lemma jointRestrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω Δ : Set E} {V Z : Set H3ModQ} {d : ℤ} {v : E → OpModSec}
    (hΔ : Δ ⊆ Ω) (hZ : IsOpen Z) (hz : Z ⊆ V) (hv : h4JointModuleFamilyV1 Ω V d v) :
    h4JointModuleFamilyV1 Δ Z d v := by
  have hs : h3ConeDom Z ⊆ h3ConeDom V := fun _ hp => ⟨hz hp.1,hp.2⟩
  exact ⟨fun p hp => fibreRestrict hZ hz (hv.1 p (hΔ hp)),
    fun r x hx => hv.2.1 r x ⟨hΔ hx.1,hs hx.2⟩,
    fun K W hK hk hW hw => hv.2.2 K W hK (hk.trans hΔ) hW (hw.trans hs)⟩

private lemma qgt912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma qgt912_rect (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {A B : Set P} {S U D I : Set F1PhasePt}
    {f : P → F1PhasePt → F1PhasePt} {a : P → F1ZSym → F1ZSym}
    (edge : h912ForwardEdgeV1 A S U f a)
    (ob : IsOpen B) (ba : B ⊆ A) (od : IsOpen D) (cd : f1IsConic D) (du : D ⊆ U)
    (oi : IsOpen I) (ci : f1IsConic I) {p : P} (hp : p ∈ B)
    {z : F1PhasePt} (hz : z ∈ D) (hi : f p z ∈ I) :
    ∃ (Γ : Set P) (Y : Set F1PhasePt),
      IsOpen Γ ∧ p ∈ Γ ∧ Γ ⊆ B ∧ IsOpen Y ∧ f1IsConic Y ∧ z ∈ Y ∧ Y ⊆ D ∧
      ∀ μ ∈ Γ, MapsTo (f μ) Y I :=
  rect B D I f ob od cd oi ci (edge.cont.mono (Set.prod_mono ba du))
    (fun μ hμ y hy => edge.homog μ (ba hμ) y (du hy)) p hp z hz hi

private theorem restrictSymbol {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩

private lemma angleOpen {V : Set H3ModQ} (hv : IsOpen (h1SymbolCone V)) : IsOpen V := by
  let e : H3ModQ → (ℂ × ℂ) × ℂ := fun q => ((q 0,q 1),1)
  have ce : Continuous e := ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const
  have eq : e ⁻¹' h1SymbolCone V = V := by
    ext q
    change ((![q 0,q 1] : H3ModQ) ∈ V ∧ (1 : ℂ) ≠ 0) ↔ q ∈ V
    rw [vec_eta, and_iff_left one_ne_zero]
  rw [← eq]
  exact hv.preimage ce

private lemma angleMap {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i j : ι} {Y V : Set H3ModQ}
    (pair : OpModOvPair O x i j (h1SymbolCone V) (h1SymbolCone Y)) :
    MapsTo (h912OldAngleV1 (O.modPatch i) (O.modPatch j)) Y V := by
  intro y hy
  exact (pair.2.2.2.2.2.2 ((y 0,y 1),1) ⟨by simpa only [vec_eta] using hy,one_ne_zero⟩).1

private lemma narrowTarget {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i j : ι} {Y V W : Set H3ModQ}
    (pair : OpModOvPair O x i j (h1SymbolCone V) (h1SymbolCone Y))
    (ho : IsOpen (h1SymbolCone W)) (hw : W ⊆ Y) :
    OpModOvPair O x i j (h1SymbolCone V) (h1SymbolCone W) := by
  have hs : h1SymbolCone W ⊆ h1SymbolCone Y := fun _ h => ⟨hw h.1,h.2⟩
  exact ⟨pair.1,pair.2.1,pair.2.2.1,ho,fun _ h => ⟨h.2,fun _ ha => ⟨h.1,mul_ne_zero ha h.2⟩⟩,
    hs.trans pair.2.2.2.2.2.1,fun y hy => pair.2.2.2.2.2.2 y (hs hy)⟩

-- One pointed tube yields all the smaller lifted angular cones.
private lemma pointedLift (action : T_9_12_moving_action_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {c : α} {w : Thm912QuantizedWindowV1 k ι}
    (valid : Thm912ValidQuantizedWindowV1Projective Can β F c w)
    {si : H1PassivePointV1 k} {qi : H3ModQ} {Bi : Set (H1PassivePointV1 k)}
    (I : Thm912MovingModuleChartV1Projective F c si qi Bi w.tgt)
    {s : H1PassivePointV1 k} {q : H3ModQ} {t : ℂ} (ht : t ≠ 0)
    (hu : (s,q) ∈ thm912WindowDomainV1 w) (hs : s ∈ I.Ω) (hq : q ∈ Metric.ball qi I.rV)
    {Z : Set F1PhasePt} (oZ : IsOpen Z) (cZ : f1IsConic Z)
    (hz : thm912WindowPhaseV1 w (thm912PackPointV1 s)
      (f1ContactToPhase (thm912WindowRayV1 w s q) t) ∈ Z) :
    ∃ (Δ : Set (H1PassivePointV1 k)) (Y : Set H3ModQ) (M : Set F1PhasePt),
      IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ I.Ω ∧ IsOpen Y ∧ q ∈ Y ∧ Y ⊆ Metric.ball qi I.rV ∧
      M ⊆ w.inv ∧
      ∀ z ∈ Δ, ∀ X, IsOpen X → X ⊆ Y →
        OpModDomLiftsInto (O z.1.1 z.1.2) z.2 (F.base.rootAtlas.index c) M (h1SymbolCone X) ∧
        MapsTo (thm912WindowPhaseV1 w (thm912PackPointV1 z)) M Z := by
  obtain ⟨_,small,pointed⟩ := action valid I
  obtain ⟨Δ,r,b,h,M,N,oΔ,sΔ,_,dI,di,hr,_,sub,_,hb,lb,hh,lh,
    oM,cM,_,_,mi,ms,oN,cN,_,nz,nw,into,send,_⟩ :=
    pointed s q t hu hs hq ht univ univ univ Z isOpen_univ (mem_univ s)
      isOpen_univ (mem_univ q) isOpen_univ (fun _ _ _ _ => mem_univ _) (mem_univ _) oZ cZ hz
  refine ⟨Δ,Metric.ball q r,M,oΔ,sΔ,dI,Metric.isOpen_ball,Metric.mem_ball_self hr,sub,ms,?_⟩
  intro z hz X ox xy
  have rd := small Δ X b h M N oΔ dI di ox (xy.trans sub) hb lb hh lh
    oM cM mi (ms.trans valid.edge.innerSub) oN cN (nw.trans valid.edge.revSub)
    (fun p hp => (into p hp).mono_left (fun _ hv => ⟨hv.1,xy hv.2.1,hv.2.2⟩)) send
  exact ⟨(rd.1 z hz).lift,fun _ hy => nz (send z hz hy)⟩

set_option maxHeartbeats 2800000 in
/-- First pull the intersection at j back to the i phase. Then lift the
two marked rays to the resulting cones and fit the old triple into
these charts. The third source may be larger than the image of the
second angle, so restrict its sections before transporting them. -/
theorem S_9_12_quantized_gauged_module_triangle_v1_projective_v1_v1
    (low : T_9_12_gauged_module_triangle_v1)
    (cone : T_9_12_quantized_module_triangle_v1_projective_v1)
    (overlap : T_9_12_quantized_module_overlap_v1_projective_v1)
    (action : T_9_12_moving_action_v1_projective_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1) :
    T_9_12_quantized_gauged_module_triangle_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a₀ Tin R D L O sites Can β F n W cover
    s c u q P π Q p₀ A idx i w σ y Φ φ G Ψ root hc hu d v r hd j wj t ht x xj
    parent e v' r' he l wl χ z₀ zj pack Q₀ χij χjl si sj sl qi qj ql Bi Bj Bl I J K
    si' qi' sj' qj' sl' ql' Bt St Dt f h m a b g T₁ T₂ T₃ U₁ U₂ U₃ Ct B D₀ N₀
    Cs R' X' Y' pairs act actJ tr tij tjl til regular ind ob pb bt od cd zd dt oni cni zn ns
    tri pair₁ pair₂ pair₃ reg₁ reg₂ Vi vi Vj vj Vl vl
  have hi := cover.valid c u
  have hj := cover.valid d v
  obtain ⟨_,_,eqy,_,_,_,_,_,_,Ω₀,Do,_,_,_,_,Zo,_,_,_,po,_,_,_,_,_,_,xo,
    _,_,_,_,_,_,_,_,center,_,_,_,_,_,hg,_,_,_,_,_,_,modules⟩ :=
    cone cover s c u q hc hu d v r hd t ht parent e v' r' he
  have zx : z₀ ∈ Zo := (center _ po _ xo).1
  obtain ⟨er,_,_,_,_,_,Ω,Δ₀,Wi,Wj,Lo,Jo,M,Z,N,X,old,sΔ₀,qWi,_,_,_,_,_,
    _,pΩ,oi,_,packΩ,_,_,xin,_,_,mw,_,zw,_,maps,edge,fib⟩ :=
    overlap cover s c u q d v r hc hu hd.1 hd.2.1 hd.2.2 t ht
  have xi : x ∈ Lo := (congrArg (fun a => f1ContactToPhase a t ∈ Lo) eqy).mp xin
  obtain ⟨zz,_,zjn,eχ⟩ := (maps p₀ pΩ).2.2 x xi
  have ef : f p₀ z₀ = zj := ((tri _ pb).1 zd).symm.trans eχ
  obtain ⟨_,_,_,_,_,phase,_⟩ := fib s sΔ₀
  obtain ⟨_,tj,exj,_⟩ := phase q qWi t ht
  rw [er] at exj
  obtain ⟨⟨_,_,_,_,_,_,ug₁,bu₁,du₁⟩,Ω₁,_,_,_,H₁,_,tg₁,p₁,z₁,os₁,cs₁,ms₁⟩ := pair₁
  obtain ⟨⟨_,_,_,_,_,_,ug₂,bu₂,nu₂⟩,Ω₂,_,_,_,H₂,_,tg₂,p₂,z₂,os₂,cs₂,ms₂⟩ := pair₂
  obtain ⟨⟨_,_,_,_,_,_,ug₃,bu₃,du₃⟩,Ω₃,_,_,_,H₃,_,tg₃,p₃,z₃,os₃,cs₃,ms₃⟩ := pair₃
  obtain ⟨Λ₁,V₁,oΛ₁,sΛ₁,o₁,q₁,rg₁⟩ := reg₁
  obtain ⟨Λ₂,V₂,oΛ₂,sΛ₂,o₂,q₂,rg₂⟩ := reg₂
  let N' := (N₀ ∩ N) ∩ H₂
  have oN : IsOpen N' := (oni.inter edge.transition.srcOpen).inter tg₂.symbol.1.2.1
  have cN : f1IsConic N' :=
    qgt912_inter (qgt912_inter cni edge.transition.srcConic) tg₂.symbol.1.2.2.1
  have zjN : zj ∈ N' := ⟨⟨zn,zjn⟩,z₂⟩
  let Y := ((D₀ ∩ Z) ∩ Zo) ∩ (H₁ ∩ H₃)
  have oY : IsOpen Y := ((od.inter edge.transition.tgtOpen).inter hg.tgtOpen).inter
    (tg₁.symbol.1.2.1.inter tg₃.symbol.1.2.1)
  have cY : f1IsConic Y :=
    qgt912_inter (qgt912_inter (qgt912_inter cd edge.transition.tgtConic) hg.tgtConic)
      (qgt912_inter tg₁.symbol.1.2.2.1 tg₃.symbol.1.2.2.1)
  have zy : z₀ ∈ Y := ⟨⟨⟨zd,zz⟩,zx⟩,z₁,z₃⟩
  obtain ⟨Γ,D',oΓ,pΓ,gb,oD,cD,zD,dy,send⟩ := qgt912_rect rect ind ob bt oY cY
    (fun _ hy => dt hy.1.1.1) oN cN pb zy (ef.symm ▸ zjN)
  have dd : D' ⊆ D₀ := fun _ hz => (dy hz).1.1.1
  have dz : D' ⊆ Z := fun _ hz => (dy hz).1.1.2
  have dzo : D' ⊆ Zo := fun _ hz => (dy hz).1.2
  have nn : N' ⊆ N₀ := fun _ hz => hz.1.1
  obtain ⟨Δi,Ai,Mi,odi,sdi,di,oai,qai,ai,im,lifti⟩ :=
    pointedLift action hi I ht hu si' qi' oD cD (by rw [eqy]; exact zD)
  obtain ⟨Δj,Aj,Mj,odj,sdj,dj,oaj,qaj,aj,_,liftj⟩ :=
    pointedLift action hj J tj hd.2.1 sj' qj' oN cN (by rw [← exj,eqy]; exact zjN)
  obtain ⟨Δ₃,Yi,Y₀,Yl,o₃,s₃,sky,_,oyi,qyi,yi,winI,_,_,yj,winJ,oyl,qyl,yl,winL,face⟩ :=
    modules _ (inter_mem vi (inter_mem (oai.mem_nhds qai)
      (inter_mem (o₁.mem_nhds q₁) (old.open_target.mem_nhds qWi))))
      _ (inter_mem vj (inter_mem (oaj.mem_nhds qaj) (o₂.mem_nhds q₂)))
      _ (inter_mem vl (Metric.isOpen_ball.mem_nhds ql'))
  let Yj := χij '' Yi
  have qeq (z : H1PassivePointV1 k) : Q (pack z) = Q₀ z := by
    dsimp only [Q,Q₀,π,pack,thm912PackPointV1]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have map₁ : Yj ⊆ Y₀ := by
    have hm : MapsTo (h912OldAngleV1 ((Q (pack s)).modPatch i) ((Q (pack s)).modPatch j))
        Yi Y₀ := angleMap (face s s₃).2.1
    rw [qeq] at hm
    exact image_subset_iff.mpr hm
  have map₂ : MapsTo χjl Yj Yl := by
    have hm : MapsTo (h912OldAngleV1 ((Q (pack s)).modPatch j) ((Q (pack s)).modPatch l))
        Y₀ Yl := angleMap (face s s₃).2.2.1
    rw [qeq] at hm
    exact hm.mono_left map₁
  have onbase : ∀ᶠ z in 𝓝 s, z ∈ Δ₃ ∧ z ∈ Δ₀ ∧ z ∈ Δi ∧ z ∈ Δj ∧ z ∈ K.Ω ∧
      z ∈ Λ₁ ∧ z ∈ Λ₂ ∧ pack z ∈ Γ ∧ pack z ∈ Ω₁ ∧ pack z ∈ Ω₂ ∧ pack z ∈ Ω₃ := by
    have pulled {S : Set P} (os : IsOpen S) (ps : p₀ ∈ S) : pack ⁻¹' S ∈ 𝓝 s :=
      (os.preimage (thm912UnpackPointV1 k).symm.continuous).mem_nhds ps
    filter_upwards [o₃.mem_nhds s₃,old.open_base.mem_nhds sΔ₀,odi.mem_nhds sdi,odj.mem_nhds sdj,
      K.open_base.mem_nhds sl',oΛ₁.mem_nhds sΛ₁,oΛ₂.mem_nhds sΛ₂,pulled oΓ pΓ,
      pulled tg₁.symbol.1.1 p₁,pulled tg₂.symbol.1.1 p₂,pulled tg₃.symbol.1.1 p₃]
      with z a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁
    exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁⟩
  obtain ⟨Δ,sub,oΔ,sΔ⟩ := mem_nhds_iff.mp onbase
  have d₃ : Δ ⊆ Δ₃ := fun _ h => (sub h).1
  have dI : Δ ⊆ I.Ω := fun _ h => di (sub h).2.2.1
  have dJ : Δ ⊆ J.Ω := fun _ h => dj (sub h).2.2.2.1
  have dK : Δ ⊆ K.Ω := fun _ h => (sub h).2.2.2.2.1
  have d₁ : Δ ⊆ Λ₁ := fun _ h => (sub h).2.2.2.2.2.1
  have d₂ : Δ ⊆ Λ₂ := fun _ h => (sub h).2.2.2.2.2.2.1
  have pg : MapsTo pack Δ Γ := fun _ h => (sub h).2.2.2.2.2.2.2.1
  have sa : Yi ⊆ Ai := fun _ h => (yi h).2.1
  have sb : Yj ⊆ Aj := fun _ h => (yj (map₁ h)).2.1
  have s₁ : Yi ⊆ V₁ := fun _ h => (yi h).2.2.1
  have s₂ : Yj ⊆ V₂ := fun _ h => (yj (map₁ h)).2.2
  have sw : Yi ⊆ Wi := fun _ h => (yi h).2.2.2
  have openCone : IsOpen (h1SymbolCone Yj) := (rg₁ Δ Yi oΔ d₁ oyi s₁).1 s sΔ
  have oyj := angleOpen openCone
  have oimg : IsOpen (χjl '' Yj) := angleOpen ((rg₂ Δ Yj oΔ d₂ oyj s₂).1 s sΔ)
  refine ⟨Δ,Yi,Yj,Yl,D',N',?_⟩
  intro Zi Zj Zl
  refine ⟨oΔ,sΔ,d₃.trans sky,fun _ hz => gb (pg hz),dI,dJ,dK,oyi,qyi,
    fun _ hy => (yi hy).1,sa.trans ai,(prod_mono d₃ (Subset.refl _)).trans winI,
    oyj,⟨q,qyi,er⟩,fun _ hy => (yj (map₁ hy)).1,sb.trans aj,(prod_mono d₃ map₁).trans winJ,
    oyl,qyl,fun _ hy => (yl hy).1,fun _ hy => (yl hy).2,(prod_mono d₃ (Subset.refl _)).trans winL,
    rfl,map₂,oD,cD,zD,dd,oN,cN,zjN,nn,?_⟩
  let gauges := fun (p : P) (u v : ι) (Ψ G' Ψ' t : P → F1PhasePt → F1PhasePt)
      (k A' k' H : P → F1ZSym → F1ZSym) (W : Set F1PhasePt) (T U : P → F1ZSym) =>
    ∃ Ω X J S Z N Ω' X₀ J₀ S₀ Z₀ N₀,
      h912GaugedEdgeV1 Ω X J S Z N Ψ (Φ u v) G' Ψ' t k (φ u v) A' k' H U ∧
      p ∈ Ω ∧ W ⊆ Z ∧
      h912GaugedEdgeV1 Ω' X₀ J₀ S₀ Z₀ N₀ Ψ (Φ u v) G' Ψ' t k (φ u v) A' k' H T ∧
      p ∈ Ω' ∧ W ⊆ Z₀ ∧ IsOpen S₀ ∧ f1IsConic S₀ ∧ MapsTo (t p) W S₀
  have ready (z : H1PassivePointV1 k) (hz : z ∈ Δ) :
      let p := pack z
      let O' := Q p
      p ∈ w.inner ∧ p ∈ Ω ∧ p ∈ Bt ∧
      EqOn (χ p) (f p) D' ∧ MapsTo (f p) D' N' ∧ M ⊆ O'.OOp i j ∧
      OpIsLocallyStandardModuleAtV2 O' z.2 ∧
      OpModOvPair O' z.2 i j Zj Zi ∧ OpModOvPair O' z.2 j i Zi Zj ∧
      OpModOvPair O' z.2 j l Zl Zj ∧ OpModOvPair O' z.2 i l Zl Zi ∧
      (∃ L, OpModDomLiftsInto O' z.2 i L Zi ∧ L ⊆ w.inv ∧ MapsTo (G w p) L D') ∧
      OpModDomLiftsInto O' z.2 j Jo Zj ∧
      (∀ y ∈ Zj, G wj p (h1SymbolSkyLift O' z.2 j y) ∈ N') ∧
      gauges p i j (Ψ w) (G wj) (Ψ wj) f w.kInv wj.kQ wj.kInv a D' T₁ U₁ ∧
      gauges p j l (Ψ wj) (G wl) (Ψ wl) h wj.kInv wl.kQ wl.kInv b N' T₂ U₂ ∧
      gauges p i l (Ψ w) (G wl) (Ψ wl) m w.kInv wl.kQ wl.kInv g D' T₃ U₃ ∧
      f1ZIsAnalytic 0 D' (Cs p) ∧ g5IsNormalizedUnitary D' (Ct p) ∧ f1ZEqOn D' (X' p) (Y' p) ∧
      ∀ d v, opModIsAnalytic d Zl v →
        opModEqOn Zi (O'.tauMod z.2 i j (O'.tauMod z.2 j l v))
          (h912RechartActV1 O' z.2 i (w.kQ p) (Cs p) (O'.tauMod z.2 i l v)) := by
    intro p O'
    obtain ⟨h₃,h₀,hil,hjl,_,_,_,hΓ,h₁,h₂,h'⟩ := sub hz
    have hp : p ∈ B := gb hΓ
    have pΩ' : p ∈ Ω := packΩ h₀
    obtain ⟨eq,ct,xy⟩ := tri p hp
    obtain ⟨_,_,jl,il,_,_,_,_,cs,_,oldLaw⟩ := face z h₃
    obtain ⟨_,law,_,_,_,_,_,onY⟩ := fib z h₀
    obtain ⟨ij,ji,_,modj,_⟩ := onY Yi sw oyi
    obtain ⟨li,sendi⟩ := lifti z hil Yi oyi sa
    obtain ⟨lj,sendj⟩ := liftj z hjl Yj oyj sb
    have eqO : O' = Q₀ z := qeq z
    refine ⟨oi pΩ',pΩ',bt hp,fun _ hy => eq (dd hy),send p hΓ,(maps p pΩ').1,
      ?_,?_,?_,narrowTarget jl openCone map₁,il,⟨Mi,?_,im,sendi⟩,?_,?_,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,ug₁,bu₁ hp,dd.trans du₁,tg₁,h₁,fun _ hy => (dy hy).2.1,
        os₁,cs₁,fun _ hy => ms₁ _ h₁ (dy hy).2.1⟩,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,ug₂,bu₂ hp,nn.trans nu₂,tg₂,h₂,inter_subset_right,
        os₂,cs₂,fun _ hy => ms₂ _ h₂ hy.2⟩,
      ⟨_,_,_,_,_,_,_,_,_,_,_,_,ug₃,bu₃ hp,dd.trans du₃,tg₃,h',fun _ hy => (dy hy).2.2,
        os₃,cs₃,fun _ hy => ms₃ _ h' (dy hy).2.2⟩,
      restrictSymbol oD cD dzo cs,tools.1.1 _ _ _ oD cD dd ct,
      fun a y hy => xy a y (dd hy),fun d v hv => (oldLaw d v hv).2.2.2.2⟩
    · rw [eqO]; exact law
    · rw [eqO]; exact ij
    · rw [eqO]; exact ji
    · rw [eqO]; exact li
    · rw [eqO]; exact modj.lift
    · rw [eqO]; exact fun y hy => sendj (lj.2.2.2.2.2.2 y hy).2
  have result (Λ : Set (H1PassivePointV1 k)) (oΛ : IsOpen Λ) (sd : Λ ⊆ Δ) :=
    low Q pack (fun z => z.2) i j l (G w) (Ψ w) (G wj) (Ψ wj) (G wl) (Ψ wl) f h m
      w.kQ w.kInv wj.kQ wj.kInv wl.kQ wl.kInv a b g T₁ T₂ T₃ U₁ U₂ U₃ Ct Λ Yi Yj Yl D' N'
      hi.edge edge ind oΛ oyi oyj oyl oD cD oN cN dz (dz.trans zw) (dd.trans dt)
      (fun _ hy => hy.1.2) (nn.trans ns) (mw.trans hi.edge.innerSub) (fun z hz => ready z (sd hz))
  constructor
  · intro z hz p
    have h0 := (result Δ oΔ (Subset.refl _)).1 z hz
    obtain ⟨_,_,_,_,_,_,_,ij,_,jl,il,_⟩ := ready z hz
    obtain ⟨_,_,_,_,triple,_,_,_,_,_,oldLaw⟩ := face z (d₃ hz)
    obtain ⟨li,si⟩ := lifti z (sub hz).2.2.1 Yi oyi sa
    obtain ⟨lj,sj⟩ := liftj z (sub hz).2.2.2.1 Yj oyj sb
    have eq : Q (pack z) = Q₀ z := qeq z
    change OpModOvPair (Q (pack z)) z.2 i j Zj Zi at ij
    change OpModOvPair (Q (pack z)) z.2 j l Zl Zj at jl
    change OpModOvPair (Q (pack z)) z.2 i l Zl Zi at il
    change Zi ⊆ opModDom3 (Q (pack z)) z.2 i j l at triple
    have orig (d v) (hv : opModIsAnalytic d Zl v) :
        let O' := Q (pack z)
        let mm := O'.tauMod z.2 i l v
        let nn := O'.tauMod z.2 i j (O'.tauMod z.2 j l v)
        opModEqOn Zi nn (O'.modAct z.2 i (O'.COp i j l) mm) ∧
        opModEqOn Zi nn (h912RechartActV1 O' z.2 i (w.kQ (pack z)) (Cs (pack z)) mm) :=
      ⟨(oldLaw d v hv).2.2.1,(oldLaw d v hv).2.2.2.2⟩
    simp only [qeq] at h0 ij jl il triple orig
    obtain ⟨e₁,e₂,e₃,unit,semi,formula⟩ := h0
    refine ⟨eq,send p (pg hz),fun y hy => si (li.2.2.2.2.2.2 y hy).2,
      fun y hy => sj (lj.2.2.2.2.2.2 y hy).2,ij,jl,il,triple,e₁,e₂,e₃,unit,semi,?_⟩
    intro d v hv
    obtain ⟨hb,hc,hu',hw,chain⟩ := formula d v hv
    obtain ⟨first,last⟩ := orig d v hv
    have ey : Y' p = f1ZProd 0 0 (w.kInv p ((Q₀ z).COp i j l)) (U₃ p) :=
      congrArg (fun o : IndependentOperatorTuple ι =>
        f1ZProd 0 0 (w.kInv p (o.COp i j l)) (U₃ p)) eq
    refine ⟨hb,hc,hu',hw,first,last,?_⟩
    rw [ey]
    exact chain
  intro Λ oΛ sd
  have family := (result Λ oΛ sd).2 I.iso J.iso K.iso
  simp only [qeq] at family
  refine family (fun z hz => ⟨_,_,_,_,_,_,_,sa.trans ai,I.chosen z (dI (sd hz))⟩)
    (rg₁ Λ Yi oΛ (sd.trans d₁) oyi s₁).2 ?_
  intro d v hv joint
  have small : χjl '' Yj ⊆ Yl := image_subset_iff.mpr map₂
  exact (rg₂ Λ Yj oΛ (sd.trans d₂) oyj s₂).2 d v
    (fun z hz => fibreRestrict oimg small (hv z hz))
    (jointRestrict (Subset.refl _) oimg small joint)

end ProjectiveTwistorEinsteinGerms.Cards
end
