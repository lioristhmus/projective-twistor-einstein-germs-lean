module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_finite_return_boxes_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
private lemma closedWindows {X : Type} [MetricSpace X] (K : Set X)
    (hc : IsCompact K) (good : Set X → Prop)
    (step : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ good U) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∃ A : Finset (Set X),
      (∀ U ∈ A, IsOpen U ∧ good U) ∧ ∀ x ∈ K, ∃ U ∈ A, closedBall x δ ⊆ U := by
  classical
  choose U ho hmem hg using fun x : K => step x x.property
  have shrink (x : K) : ∃ r : ℝ, 0 < r ∧ closedBall x.val (2*r) ⊆ U x := by
    obtain ⟨t,ht,h⟩ := Metric.isOpen_iff.mp (ho x) _ (hmem x)
    exact ⟨t/3,by linarith,(closedBall_subset_ball (by linarith : 2*(t/3) < t)).trans h⟩
  choose r hr sub using shrink
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun x : K => ball x.val (r x)) (fun _ => isOpen_ball)
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,mem_ball_self (hr ⟨x,h⟩)⟩)
  have pos : ∀ᶠ δ : ℝ in 𝓝 0, ∀ u : s, δ < r u.val :=
    eventually_all.mpr fun u => Iio_mem_nhds (hr u.val)
  filter_upwards [pos] with δ h
  refine ⟨s.image U,?_,?_⟩
  · intro w hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨ho _,hg _⟩
  intro x hx
  obtain ⟨y,my,xy⟩ := mem_iUnion₂.mp (hs hx)
  refine ⟨U y,Finset.mem_image_of_mem _ my,?_⟩
  intro z hz
  have d := dist_triangle z x y.val
  have lt : δ < r y := h ⟨y,my⟩
  have dx : dist x y.val < r y := mem_ball.mp xy
  refine sub y (mem_closedBall.mpr ?_)
  rw [mem_closedBall] at hz
  linarith



theorem S_h_4_finite_return_boxes_v6_v1 : T_h_4_finite_return_boxes_v6 := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro D ι κ _ _ O Z f h i j a b p₀ v u ct cs init
    unfold H4MovingReturnAtV6 H4MovingReturnSystemV6 at init
    obtain ⟨ha,hb,pa,pb,va,ub,av,au,nv,nu,χ,ψ,J,Φ,Ψ,c,
      ch,af,ag,ac,nc,eq,l,r,mp,full,Δ,S₀,U₀,B,A,k,back,
      d,ip,iq,ss,us,inv,con,rx,ax,shrink⟩ := init
    obtain ⟨Ω,St,x⟩ := shrink univ univ univ_mem univ_mem
    have ex := x
    obtain ⟨R,Ss,z,t,r₀,F,G,ho,po,os,_,vs,_⟩ := ex
    refine ⟨Ω ×ˢ St,ho.prod os,⟨po,vs⟩,?_⟩
    exact ⟨ha,hb,pa,pb,va,ub,av,au,nv,nu,χ,ψ,J,Φ,Ψ,c,
      ch,af,ag,ac,nc,eq,l,r,mp,full,Δ,S₀,U₀,B,A,k,back,
      d,ip,iq,ss,us,inv,con,rx,ax,shrink,Ω,St,rfl,x⟩
  · intro D I _ _ core K good compact hK take
    let valid := fun i W => good i W ∨ ∀ y ∈ W, y.1.2 ≠ (0 : MPt)
    let L := fun i => core i ∩ {x | x.1.1 ∈ K}
    have cp (i) : IsCompact (L i) :=
      (compact i).inter_right (hK.isClosed.preimage (continuous_fst.comp continuous_fst))
    have localChoice (i) (y) (h : y ∈ L i) : ∃ W, IsOpen W ∧ y ∈ W ∧ valid i W := by
      rcases y with ⟨⟨b,x⟩,v⟩
      by_cases hx : x = 0
      · subst x
        obtain ⟨U,o,m,g⟩ := take b h.2 i v h.1
        exact ⟨U,o,m,Or.inl g⟩
      · exact ⟨{y | y.1.2 ≠ (0 : MPt)},
          isOpen_ne_fun (continuous_snd.comp continuous_fst) continuous_const, hx,Or.inr fun _ h => h⟩
    have ev : ∀ᶠ δ : ℝ in 𝓝 0, ∀ l, ∃ A : Finset (Set ((D × MPt) × H3ModQ)),
        (∀ U ∈ A, IsOpen U ∧ valid l U) ∧ ∀ x ∈ L l, ∃ U ∈ A, closedBall x δ ⊆ U :=
      eventually_all.mpr fun l => closedWindows _ (cp l) _ (localChoice l)
    have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,hd,hδ⟩ := (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨δ,hd,?_⟩
    intro i
    obtain ⟨A,f,g⟩ := hδ i
    refine ⟨A.filter (good i),fun U h => ⟨(f U (Finset.mem_filter.mp h).1).1,
      (Finset.mem_filter.mp h).2⟩,?_⟩
    intro b hb x hx v h
    obtain ⟨W,m,ss⟩ := g ((b,x),v) ⟨h,hb⟩
    refine ⟨W,Finset.mem_filter.mpr ⟨m,(f W m).2.resolve_right ?_⟩,ss⟩
    intro away
    have zz : ((b,(0 : MPt)),v) ∈ closedBall ((b,x),v) δ := by
      rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,dist_self,dist_self,dist_comm (0 : MPt)]
      exact max_le (max_le hd.le (mem_closedBall.mp hx)) hd.le
    exact away _ (ss zz) rfl
  · intro D I _ K s U cp o sub
    have pick (b : K) : ∃ t ∈ s, ∃ r : ℝ, 0 < r ∧ closedBall b.val (2*r) ⊆ U t := by
      obtain ⟨t,m,h⟩ := mem_iUnion₂.mp (sub b.property)
      obtain ⟨r,pos,cover⟩ := Metric.isOpen_iff.mp (o t m) _ h
      exact ⟨t,m,r/3,by linarith,(closedBall_subset_ball (by linarith : 2*(r/3) < r)).trans cover⟩
    choose t m r p h using pick
    obtain ⟨z,hz⟩ := cp.elim_finite_subcover (fun x : K => ball x.val (r x)) (fun _ => isOpen_ball)
      (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,mem_ball_self (p ⟨x,h⟩)⟩)
    let N := fun x : K => K ∩ closedBall x.val (2*r x)
    refine ⟨z.image N,?_,?_⟩
    · intro V hV
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hV
      exact ⟨cp.inter_right isClosed_closedBall, t x,m x,fun _ v => ⟨v.1,h x v.2⟩⟩
    have ev : ∀ᶠ δ : ℝ in 𝓝 0, ∀ x : z, δ < r x.val :=
      eventually_all.mpr fun x => Iio_mem_nhds (p x.val)
    have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,hd,hδ⟩ := (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨δ,hd,?_⟩
    intro b hb
    obtain ⟨x,mx,bx⟩ := mem_iUnion₂.mp (hz hb)
    refine ⟨N x,Finset.mem_image_of_mem _ mx,?_⟩
    rintro y ⟨hy,dy⟩
    have d := dist_triangle y b x.val
    have lt : δ < r x := hδ ⟨x,mx⟩
    have dx : dist b x.val < r x := mem_ball.mp bx
    refine ⟨hy,mem_closedBall.mpr ?_⟩
    rw [mem_closedBall] at dy
    linarith

end ProjectiveTwistorEinsteinGerms.Cards

end
