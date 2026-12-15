module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_target_angular_enlargement_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_tagged_root_pair_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pulled_original_edge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private theorem targAngle {a a' : Bool} {x x' : ℂ} (h : P1Same a x a' x') :
    p1FactorCoord a a' x = x' ∧ (a ≠ a' → x ≠ 0) := by
  rcases h with ⟨p,q⟩ | ⟨p,q,r⟩
  · simp [p1FactorCoord,p,q]
  · exact ⟨by simp [p1FactorCoord,p,r], fun _ => q⟩

private theorem targPull (coord : T_9_12_coordinate_to_family_transport_v1)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {D : Set B} {S T : Set F1PhasePt}
    {Φ : B → F1PhasePt → F1PhasePt} {A : B → F1ZSym → F1ZSym}
    (hD : IsOpen D)
    (h : ∀ {n : ℕ} (r : H1PassiveParameterV1 n → B), AnalyticOnNhd ℂ r (r ⁻¹' D) →
        IsOpen (r ⁻¹' D) → h912ForwardEdgeV1 (r ⁻¹' D) S T
          (fun x => Φ (r x)) (fun x => A (r x))) :
    h912ForwardEdgeV1 D S T Φ A := by
  let n := Module.finrank ℂ B
  let e : B ≃L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let a := fun t : H1PassiveParameterV1 n => e.symm t.1
  let j := fun u : B => ((e u, (0 : ℂ)) : H1PassiveParameterV1 n)
  have hj : AnalyticOnNhd ℂ j D := fun u _ => (e.analyticAt u).prod analyticAt_const
  have haj (u : B) : a (j u) = u := e.symm_apply_apply u
  have hcont : Continuous a := e.symm.continuous.comp continuous_fst
  have ha : AnalyticOnNhd ℂ a (a ⁻¹' D) := fun _ _ => (e.symm.analyticAt _).comp analyticAt_fst
  have hm : MapsTo j D (a ⁻¹' D) := fun u hu => show a (j u) ∈ D by rwa [haj]
  have f := h a ha (hD.preimage hcont)
  refine ⟨hD,f.srcOpen,f.srcConic,f.tgtOpen,f.tgtConic,?_,?_,?_,?_,?_⟩
  · have c : ContinuousOn (fun x : B × F1PhasePt => Φ (a (j x.1)) x.2) (D ×ˢ T) :=
      f.cont.comp (f := fun x : B × F1PhasePt => (j x.1,x.2))
        ((hj.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd)
        (fun _ h => ⟨hm h.1,h.2⟩)
    simpa only [haj] using c
  · intro p hp q hq c hc
    simpa only [haj] using f.homog (j p) (hm hp) q hq c hc
  · intro p hp
    simpa only [haj] using f.maps (j p) (hm hp)
  · intro p hp
    simpa only [haj] using f.sheaf (j p) (hm hp)
  · intro L X Y oL lD oX cX xs oY cY yt hg m P hP
    have ol := oL.preimage hcont
    have hs : (a ⁻¹' L) ⊆ (a ⁻¹' D) := preimage_mono lD
    have hQ := coord.1 a (a ⁻¹' L) L X m P ol (fun u hu => ha u (hs hu))
      (fun _ hu => hu) hP
    have ht := f.transport (a ⁻¹' L) X Y ol hs oX cX xs oY cY yt (fun u hu => hg (a u) hu)
      m _ hQ
    have hg' := coord.1 j L (a ⁻¹' L) Y m (fun u => A (a u) (P (a u))) oL
      (fun u hu => hj u (lD hu)) (fun u hu => show a (j u) ∈ L by rwa [haj]) ht
    simpa only [haj] using hg'

private lemma sepAngle {E : Type} [TopologicalSpace E] (s t : Bool)
    {f g : E → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {z | P1Same s (f z) t (g z)} := by
  by_cases h : s = t
  · simpa only [P1Same,h,ne_eq,not_true_eq_false, and_false, false_and, true_and,
      or_false] using isClosed_eq hf hg
  · suffices eq : {z | P1Same s (f z) t (g z)} = {z | f z * g z = 1} by
      rw [eq]; exact isClosed_eq (hf.mul hg) continuous_const
    ext z
    simp only [mem_ofPred_eq,P1Same,h,ne_eq,not_false_eq_true,false_and,false_or,true_and]
    constructor
    · rintro ⟨hn,he⟩; rw [he,mul_inv_cancel₀ hn]
    · intro he
      have hn : f z ≠ 0 := left_ne_zero_of_mul_eq_one he
      exact ⟨hn, (mul_left_cancel₀ hn (he.trans (mul_inv_cancel₀ hn).symm))⟩

private lemma sepSky (u v : P1P1Chart) :
    IsClosed {z : H3ModQ × H3ModQ | P1P1Same u.1 u.2 (z.1 0,z.1 1) v.1 v.2 (z.2 0,z.2 1)} :=
  (sepAngle u.1 v.1 ((continuous_apply 0).comp continuous_fst)
    ((continuous_apply 0).comp continuous_snd)).inter
      (sepAngle u.2 v.2 ((continuous_apply 1).comp continuous_fst)
        ((continuous_apply 1).comp continuous_snd))

private lemma expandFam {α : Type} [Fintype α] (C : α → Set H3ModQ)
    (compact : ∀ i, IsCompact (C i)) (ang : α → P1P1Chart) (G : α → α → H3ModQ → Prop)
    (sub : ∀ i j, ∀ q ∈ C i, ∀ w ∈ C j,
      P1P1Same (ang i).1 (ang i).2 (q 0,q 1) (ang j).1 (ang j).2 (w 0,w 1) →
        ∀ᶠ u in 𝓝 q, G i j u) :
    ∃ W : α → Set H3ModQ, (∀ i, IsOpen (W i) ∧ C i ⊆ W i) ∧
    ∀ i j, ∀ q ∈ W i, ∀ w ∈ W j,
      P1P1Same (ang i).1 (ang i).2 (q 0,q 1) (ang j).1 (ang j).2 (w 0,w 1) → G i j q := by
  have step (i j) : ∃ X Y : Set H3ModQ, IsOpen X ∧ IsOpen Y ∧ C i ⊆ X ∧ C j ⊆ Y ∧
      ∀ q ∈ X, ∀ w ∈ Y, P1P1Same (ang i).1 (ang i).2 (q 0,q 1) (ang j).1 (ang j).2 (w 0,w 1) →
        G i j q := by
    let S := {z : H3ModQ × H3ModQ | P1P1Same (ang i).1 (ang i).2 (z.1 0,z.1 1)
      (ang j).1 (ang j).2 (z.2 0,z.2 1)}
    let U := Sᶜ ∪ Prod.fst ⁻¹' interior {q | G i j q}
    have op : IsOpen U := (sepSky _ _).isOpen_compl.union (isOpen_interior.preimage continuous_fst)
    have co : C i ×ˢ C j ⊆ U := by
      intro y hy
      by_cases h : y ∈ S
      · exact Or.inr (mem_interior_iff_mem_nhds.mpr (sub i j y.1 hy.1 y.2 hy.2 h))
      · exact Or.inl h
    obtain ⟨X,Y,ox,oy,x,y,t⟩ := generalized_tube_lemma (compact i) (compact j) op co
    refine ⟨X,Y,ox,oy,x,y,?_⟩
    intro q hq w hw h
    exact interior_subset ((t (show (q,w) ∈ X ×ˢ Y from ⟨hq,hw⟩)).resolve_left (fun n => n h))
  choose X Y op op' x y g using step
  refine ⟨fun i => ⋂ j, X i j ∩ Y j i,fun i => ⟨isOpen_iInter_of_finite (fun j =>
    (op i j).inter (op' j i)),fun z hz => mem_iInter.mpr fun j => ⟨x i j hz,y j i hz⟩⟩,?_⟩
  exact fun i j q hq w hw => g i j q (mem_iInter.mp hq j).1 w (mem_iInter.mp hw i).2

theorem S_h_4_target_angular_enlargement_v6_v1
    (tags : T_9_12_tagged_root_pair_v1_projective_v1)
    (old : T_9_12_pulled_original_edge_v1_projective_v1)
    (coord : T_9_12_coordinate_to_family_transport_v1) :
    T_h_4_target_angular_enlargement_v6 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F B _ _ _ π b x hπ
  let K := fun c => {q | ((π b,x),q) ∈ F.base.rootCore c}
  have cmp (c) : IsCompact (K c) := by
    let Y := {y : H1PassivePointV1 k × H3ModQ | y.1 = (π b,x)}
    have hy : IsClosed Y := isClosed_eq continuous_fst continuous_const
    have eq : K c = Prod.snd '' (F.base.rootCore c ∩ Y) := by
      refine Subset.antisymm (fun q hq => ⟨_,⟨hq,rfl⟩,rfl⟩) ?_
      rintro _ ⟨⟨s,q⟩,⟨h,sh⟩,rfl⟩
      change s = (π b,x) at sh
      subst s
      exact h
    rw [eq]
    exact ((F.base.rootCore_compact c).inter_right hy).image continuous_snd
  let Q (u : B) := O (π u).1 (π u).2
  let index := F.base.rootAtlas.index
  let patch := fun c => (Q b).modPatch (index c)
  let G := fun (c d : α) (q : H3ModQ) =>
    let i := index c
    let j := index d
    let σ := patch c
    ∀ t : ℂ, t ≠ 0 →
    let z := f1ContactToPhase (atlasCoord (Q b).phiY ((Q b).Q x σ.1 σ.2 (q 0,q 1)) i) t
    let Φ (u : B) := f1ContactSymplect ((Q u).phiY i j) ((Q u).cY i j)
    ∃ (Δ : Set B) (S T : Set F1PhasePt),
      h912ForwardEdgeV1 Δ S T Φ (fun u => (Q u).phiOp i j) ∧
      b ∈ Δ ∧ z ∈ T ∧ Φ b z ∈ S ∧
      (∀ p ∈ Δ, T ⊆ (Q p).OOp i j ∧ S ⊆ (Q p).UOp j) ∧
      AnalyticAt ℂ (fun y : B × F1PhasePt => Φ y.1 y.2) (b,z)
  have all (c d : α) (q : H3ModQ) (hc : q ∈ K c) (w : H3ModQ) (hd : w ∈ K d)
      (hs : P1P1Same (patch c).1 (patch c).2 (q 0,q 1) (patch d).1 (patch d).2 (w 0,w 1)) :
      ∀ᶠ m in 𝓝 q, G c d m := by
    let i := index c
    let j := index d
    let σ := patch c
    let τ := patch d
    have r₁ := targAngle hs.1
    have r₂ := targAngle hs.2
    have ew : h912OldAngleV1 σ τ q = w := by
      funext u
      fin_cases u
      · exact r₁.1
      · exact r₂.1
    obtain ⟨l,G,W,Z,H,mg,_,mw,_,_,_,_,_,_,h⟩ :=
      tags F c d (π b,x) q hc (ew.symm ▸ hd : ((π b,x),h912OldAngleV1 σ τ q) ∈ F.base.rootCore d)
        r₁.2 r₂.2 univ univ_mem univ univ_mem univ univ_mem
    filter_upwards [H.open_target.mem_nhds mw] with q' hq'
    intro t ht
    let z := f1ContactToPhase (atlasCoord (Q b).phiY ((Q b).Q x σ.1 σ.2 (q' 0,q' 1)) i) t
    obtain ⟨_,hl,_,_,_,_,_,_,mz,_,Ω,S,T,N,I,ψ,oΩ,hb,hsub,hI,_,act,inv,_⟩ :=
      h (π b,x) mg q' hq' t ht
    obtain ⟨Δ,hΔ,oΔ,uΔ⟩ := _root_.mem_nhds_iff.mp
      (hπ.eventually_analyticAt.and (hπ.continuousAt.eventually (oΩ.mem_nhds hb)))
    have han : AnalyticOnNhd ℂ π Δ := fun y hy => (hΔ hy).1
    have hm : MapsTo π Δ Ω := fun _ hy => (hΔ hy).2
    have zt : z ∈ T := inv.innerSub hI
    refine ⟨Δ,S,T,targPull coord oΔ ?_,uΔ,zt,inv.fwd.maps _ hb zt,
      fun _ hu => ⟨(act _ (hm hu)).2.1,(act _ (hm hu)).1⟩,?_⟩
    · intro n r hr or'
      exact ((old F).1 i j Ω S T N I ψ ⟨_,hb⟩ hsub act inv (fun y => π (r y)) (r ⁻¹' Δ)
        or' (fun y hy => (han (r y) hy).comp (hr y hy)) (fun y hy => hm hy)).2.2.fwd
    · have hp := (F.base.opParent l).forward_phase_an (π b,z) ⟨hl,mz⟩
      rw [H.label_i,H.label_j] at hp
      exact hp.comp (f := fun y : B × F1PhasePt => (π y.1,y.2))
        (show AnalyticAt ℂ (fun y : B × F1PhasePt => (π y.1,y.2)) (b,z) from
          (hπ.comp (show AnalyticAt ℂ (Prod.fst : B × F1PhasePt → B) (b,z) from analyticAt_fst)).prod analyticAt_snd)
  obtain ⟨W,ho,hval⟩ := expandFam K cmp patch G all
  exact ⟨W,fun c => ⟨(ho c).1,fun _ h => (ho c).2 h⟩,fun c d q w hc hd =>
    hval c d q hc w hd⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
