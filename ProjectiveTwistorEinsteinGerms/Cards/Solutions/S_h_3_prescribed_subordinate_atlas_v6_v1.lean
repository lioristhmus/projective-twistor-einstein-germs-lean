module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_refined_incidence_stars_v5

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_subordinate_atlas_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_joint_marked_stars_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_incident_pair_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_root_symbol_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_position_transport_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_selected_cone_comparison_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

private lemma h3WindowSubset {A B : Set H3ModQ} {z t z' t' : ℝ}
    (h : A ⊆ B) (l : z ≤ z') (m : t ≤ t') :
    h3Tube A z t ⊆ h3Tube B z' t' := by
  rintro x ⟨a,b,c,d,e⟩
  exact ⟨a,h b,c.trans_le l,d.trans_le m,e.trans_le m⟩

private lemma h3WindowMap {A B C D : Set F1PhasePt}
    {f : F1ZSym → F1ZSym} {g : F1PhasePt → F1PhasePt}
    (h : f1IsSheafLocalOpMap A B f g) (h₁ : C ⊆ A) (h₂ : D ⊆ B) :
    f1IsSheafLocalOpMap C D f g := by
  exact fun X Y a b c d e j => h X Y a b (c.trans h₁) d e (j.trans h₂)

private lemma h3TupleEval (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  ext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i <;> rfl

theorem S_h_3_prescribed_subordinate_atlas_v6_v1
    (adapt : T_h_3_refined_incidence_stars_v5)
    (source : T_h_3_prescribed_joint_marked_stars_v6)
    (shrink : T_h_3_incident_pair_parents_v5)
    (symbols : T_h_3_relative_root_symbol_v5)
    (transport : T_h_3_position_transport_v5)
    (selected : T_h_3_selected_cone_comparison_v5) : T_h_3_prescribed_subordinate_atlas_v6 := by
  classical
  intro D ι _ _ _ s Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang Old
  obtain ⟨old,central,W,ow,zw,wp,refineW⟩ :=
    source s Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal
      P R op hp subP loc sq an units coc ang
  refine ⟨old,central,W,ow,zw,wp,?_⟩
  intro B cb hb X₀ γ lab dom odom hit₀
  obtain ⟨n,slot,σ,K,r,hr,hK,cover,compact,all,parents,fields⟩ :=
    adapt W B O R cb (fun i' p m => loc i' _ (subP p (wp m)).1) (refineW B cb hb) lab dom odom hit₀
  let ref := lab ∘ slot
  let X := fun a => X₀ (ref a) ∩ dom (slot a)
  obtain ⟨δ,pos,S₁,Z,V,g,local₀,full,hg,rule,change⟩ :=
    symbols D ι (Fin n) O R ref X K parents fields
  let β := Σ a, ↥(S₁ a)
  let U := fun i : β => Z i ×ˢ V i
  let patch := fun (a : β) (p : D × MPt) => (O p.1).modPatch (ref a.1)
  let shaft := B ×ˢ closedBall (0 : MPt) r
  have co : IsCompact shaft := cb.prod (isCompact_closedBall _ _)
  have o (i) : IsOpen (U i) := (local₀ i).1.prod (local₀ i).2.1
  have lc (i : β) (p) (u : H3ModQ) (h : (p,u) ∈ U i) :
      ∀ᶠ t in 𝓝 p, patch i t = patch i p := by
    have m : p ∈ W := ((local₀ i).2.2.2.2 h).1.1
    exact (continuous_fst.tendsto p).eventually (loc _ _ (subP _ (wp m)).1)
  have cov (p) (h : p ∈ shaft) (γ : P1P1Chart) (w : ℂ × ℂ) :
      ∃ i, ∃ u : H3ModQ, (p,u) ∈ U i ∧
        P1P1Same γ.1 γ.2 w (patch i p).1 (patch i p).2 (u 0,u 1) := by
    obtain ⟨a,u,e,h₁⟩ := cover (p.1,0) ⟨h.1,rfl⟩ γ w
    have m : (p,u) ∈ K a := by
      apply h₁
      rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,dist_self,dist_self]
      exact max_le (max_le hr.le (mem_closedBall.mp h.2)) hr.le
    obtain ⟨j,h₂⟩ := full a (p,u) m
    refine ⟨⟨a,j⟩,u,h₂ (mem_closedBall_self pos.le),?_⟩
    have g₁ : patch ⟨a,j⟩ p = σ a := ((hK a).2 _ m).2.2
    rw [g₁]
    exact e
  obtain ⟨M,index,angle,core,η,hη,hC,hh,cp,supply⟩ :=
    shrink shaft U patch co o lc cov
  refine ⟨n,slot,σ,K,r,hr,hK,cover,compact,all,parents,fields,δ,pos,S₁,Z,V,g,
    local₀,full,hg,rule,change,M,index,angle,core,η,hη,hC,hh,cp,?_⟩
  intro I up lower back i k E Vs Vt zs ts zt tt Φ ΦInv χInv scale ref' send rev move value
    Tile Good hits base h
  obtain ⟨J',fj,l,L',t,ht,hL,hit⟩ :=
    supply I i k (fun e => E e ×ˢ Vt e)
      (fun e => (h e).1.prod (h e).2.2.2.1) hits
  have out := selected D ι β J' O ref' up lower back g (i ∘ l) (k ∘ l)
    (E ∘ l) (Vs ∘ l) (Vt ∘ l) (zs ∘ l) (ts ∘ l) (zt ∘ l) (tt ∘ l) (Φ ∘ l)
    (ΦInv ∘ l) (χInv ∘ l) (scale ∘ l) L' hL
    (fun e μ hμ => (old μ (base (l e) hμ)).1) (by
      intro z
      let e := l z
      obtain ⟨o',c',V',A',B',p₁,p₂,p₃,p₄,hΦ,hI,hχ,hχi,hlam,h₁,hmap,hedge,
        hp',hop,dir,inv,test,hf,hb'⟩ := h e
      obtain ⟨j,law⟩ := rule (i e) (k e) ((E e) ×ˢ (Vt e)) h₁ hmap hedge hχ
      refine ⟨o',c',V',A',B',p₁,p₂,p₃,p₄,hΦ,hI,hχ,hχi,hlam,j,?_,hop,dir,inv,test,?_,?_⟩
      · intro μ hμ q hq
        obtain ⟨dom,bck,nz⟩ := hp' μ hμ q hq
        obtain ⟨nn,square,_⟩ := law (μ,q) ⟨hμ,hq⟩
        exact ⟨dom,bck,nz,nn,square⟩
      · exact transport Prod.fst (E e) (h3Tube (Vs e) (zs e) (ts e))
          (h3Tube (Vt e) (zt e) (tt e)) (Φ e) (lower (k e))
          (fun b => (O b).phiOp (ref' (i e)) (ref' (k e))) (up (i e))
          (fun _ _ => analyticAt_fst) hf
      intro B ob sub U₁ U₂ m a₁ b₁ c₁ a₂ b₂ c₂ map
      exact transport Prod.fst (E e) (h3Tube (Vt e) (zt e) (tt e))
        (h3Tube (Vs e) (zs e) (ts e)) (ΦInv e) (lower (i e))
        (fun b => back b (ref' (i e)) (ref' (k e))) (up (k e))
        (fun _ _ => analyticAt_fst) hb' B ob sub U₂ U₁ m a₂ b₂ c₂ a₁ b₁ c₁ map)
  obtain ⟨r',keep,atlas,hr',good,compat⟩ := out
  refine ⟨J',fj,l,L',r',keep,atlas,hr',hL,fun e => (good e).1,?_,?_,@compat⟩
  · intro a b p h₁
    obtain ⟨e,hi,hj,h₂⟩ := hit a b p h₁
    have m : p ∈ L' e := h₂ (mem_closedBall_self ht.le)
    exact ⟨e,hi,hj,m,(good e).2 p m⟩
  intro e e₁ e₂ a b c' ha' hb' hc' α₁ α₂ α₃ z z₁ z₂ j τik τij τjk μ m m₁ m₂
    Vi₀ Vi Vk₀ Vk Vj zi₀ ti₀ zi ti zk₀ tk₀ zk tk zj tj q A' B' X' pa rb pb rc
    Ui Uk₀ Uk Uj Wi₀ Wk Y ia jb kc C
    u v w mq lz lt sz st hz ht' mv inv mv₀ f₀ zi₀p ti₀p zi₀l ti₀l
    oi₀ vi₀ oi ok₀ ck nk vk₀ ok zip tip zk₀p tk₀p zk₀l tk₀l fwd rev'
    A₁ l₁ t₁ B₁ z₁' s₁ A₂ l₂ t₂ B₂ z₂' s₂ oj zjp tjp hmv₁ hmv₂ f₁ f₂
    oa ca sa ob cb' sb ox cx sx hab hbx hax hpa q₁ q₂ q₃ q₄ q₅
  change i (l e₁) = i (l e) at α₁
  change i (l e₂) = k (l e₁) at α₂
  change k (l e₂) = k (l e) at α₃
  obtain ⟨_,_,bo,_,_,_,mti,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,law⟩ := (good e).1 a ha'
  obtain ⟨_,_,bo₁,_,_,_,mti₁,_,_,_,_,_,sz₁,_,st₁,_,_,_,_,_,_,_,_,_,_,_,one,_⟩ := (good e₁).1 b hb'
  obtain ⟨_,_,bo₂,_,_,_,mti₂,_,_,_,_,_,sz₂,_,st₂,_,_,_,_,_,_,_,_,_,_,_,two,_⟩ := (good e₂).1 c' hc'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,domain,_⟩ := h (l e)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,toU,domain₁,motion,phase,fop,_⟩ := h (l e₁)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,gop,_⟩ := h (l e₂)
  obtain ⟨_,_,_,_,_,_,mark₁,_,_,semi₁,_⟩ := one μ m₁
  obtain ⟨_,_,_,_,_,_,mark₂,_,_,semi₂,_⟩ := two μ m₂
  have hq := vi₀ mq
  have hq₁ := A₁ hq
  have hq₂ := A₂ (hmv₁ hq)
  have ma : μ ∈ E (l e) := bo m
  have mb : μ ∈ E (l e₁) := bo₁ m₁
  have mc : μ ∈ E (l e₂) := bo₂ m₂
  have V₁ := mti₁ hq₁
  have V₂ := mti₂ hq₂
  have eik := domain (μ,q) ⟨ma,mti (u hq)⟩
  have eij := domain₁ (μ,q) ⟨mb,V₁⟩
  have clear := (motion μ mb q V₁).2.2
  have inframe := toU (show (μ,q) ∈ E (l e₁) ×ˢ Vt (l e₁) from ⟨mb,V₁⟩)
  have nz := ((hg _).2 _ inframe).1
  have eval₁ := mark₁ ((q 0,q 1),1) ⟨by rw [h3TupleEval]; exact hq₁,one_ne_zero⟩
  let q' := move (i (l e)) j μ q
  have eval₂ := mark₂ ((q' 0,q' 1),scale (l e₁) μ q) ⟨by rw [h3TupleEval]; exact hq₂,clear⟩
  have angle₁ := (phase μ mb).2.2.2.2 q V₁ 1 one_ne_zero
  have het := h3WindowMap (fop μ mb) (h3WindowSubset B₁ z₁' s₁)
    (h3WindowSubset (A₁.trans mti₁) (l₁.trans sz₁) (t₁.trans st₁))
  have hgt := h3WindowMap (gop μ mc) (h3WindowSubset B₂ z₂' s₂)
    (h3WindowSubset (A₂.trans mti₂) (l₂.trans sz₂) (t₂.trans st₂))
  dsimp only [Function.comp_apply] at eval₁ eval₂ semi₁ semi₂
  rw [α₁] at eij angle₁ eval₁ semi₁ het nz
  rw [α₂,α₃] at eval₂ semi₂ hgt
  rw [mul_one] at angle₁
  rw [h3TupleEval] at eval₁ eval₂
  have g₁ := semi₁ Vj Vi zj tj zi ti oj B₁ oi A₁ zjp z₁' tjp s₁ zip l₁ tip t₁ hmv₁ f₁
  have g₂ := semi₂ Vk Vj zk tk zj tj ok B₂ oj A₂ (lt_of_lt_of_le zk₀p zk₀l) z₂'
    (lt_of_lt_of_le tk₀p tk₀l) s₂ zjp l₂ tjp t₂ hmv₂ f₂
  have both := (law μ m Vi₀ Vi Vk₀ Vk zi₀ ti₀ zi ti zk₀ tk₀ zk tk q u v w mq
    lz lt sz st hz ht' mv inv mv₀ f₀ zi₀p ti₀p zi₀l ti₀l oi₀ vi₀ oi ok₀ ck nk vk₀ ok
    zip tip zk₀p tk₀p zk₀l tk₀l fwd rev').2
  exact both j Vj zj tj (Φ (l e₁) μ) (Φ (l e₂) μ) (τij μ) (τjk μ) A' B' X' pa rb pb rc
    (scale (l e₁) μ q) oj zjp tjp f₁ f₂ het hgt
    oa ca sa ob cb' sb ox cx sx hab hbx hax hpa q₁ q₂ q₃ q₄ q₅
    g₁ g₂ angle₁ eval₁ eval₂ eij.2.2.2.1 eij.2.2.2.2.1
    eik.2.2.2.2.1 eij.2.1 eij.2.2.1 nz

end ProjectiveTwistorEinsteinGerms.Cards
end
