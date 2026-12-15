module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_finite_cells_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_square_on_stars_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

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


private theorem capSlice {E : Type} [MetricSpace E]
    (K : Set (E × H3ModQ)) (hK : IsCompact K) (p : E)
    (V : Set H3ModQ) (o : IsOpen V) (h : ∀ x, (p,x) ∈ K → x ∈ V) :
    ∀ᶠ μ in 𝓝 p, ∀ x, (μ,x) ∈ K → x ∈ V := by
  let B := Prod.fst '' (K ∩ Prod.snd ⁻¹' Vᶜ)
  have co : IsCompact B :=
    (hK.inter_right (o.isClosed_compl.preimage continuous_snd)).image continuous_fst
  have hp : p ∈ Bᶜ := by
    rintro ⟨⟨y,x⟩,⟨m,n⟩,e⟩
    change y = p at e
    subst y
    exact n (h x m)
  filter_upwards [co.isClosed.isOpen_compl.mem_nhds hp] with μ hμ
  exact fun x hx => Classical.byContradiction fun hm => hμ ⟨(μ,x),⟨hx,hm⟩,rfl⟩

private theorem capTest {E : Type} [MetricSpace E] (p : E) (K : Set (H3ModQ × H3ModQ))
    (c : IsCompact K) (test : E → H3ModQ → Prop)
    (h : ∀ z ∈ K, ∀ᶠ y : E × H3ModQ in 𝓝 (p,z.1), test y.1 y.2) :
    ∀ᶠ μ in 𝓝 p, ∀ z ∈ K, test μ z.1 := by
  let M := {u : E × H3ModQ | test u.1 u.2}
  let proj := fun y : E × (H3ModQ × H3ModQ) => (y.1,y.2.1)
  have co : Continuous proj := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have box : ({p} : Set E) ×ˢ K ⊆ proj ⁻¹' interior M := by
    rintro ⟨x,z⟩ ⟨(rfl : x = p),hz⟩
    exact mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨U,V,oU,_,m,n,s⟩ := generalized_tube_lemma isCompact_singleton c
    (isOpen_interior.preimage co) box
  filter_upwards [oU.mem_nhds (m (mem_singleton p))] with μ hm
  intro z hz
  change proj (μ,z) ∈ M
  exact interior_subset (s (show (μ,z) ∈ U ×ˢ V from ⟨hm,n hz⟩))

private theorem compactCells :
  ∀ {E I L : Type} [MetricSpace E] [Fintype I] (p : E)
    (K : I → Set (E × H3ModQ)) (a : I → P1P1Chart)
    (good : I → L → Prop) (window : L → Set H3ModQ) (live : L → Set E)
    (test : L → L → E → H3ModQ → Prop),
    let rel := fun i j (u v : H3ModQ) =>
      P1P1Same (a i).1 (a i).2 (u 0,u 1) (a j).1 (a j).2 (v 0,v 1)
    (∀ i, IsCompact (K i)) →
    (∀ i x, (p,x) ∈ K i → ∃ l, good i l ∧ x ∈ window l) →
    (∀ i l, good i l → IsOpen (window l) ∧ live l ∈ 𝓝 p) →
    (∀ i j l m, good i l → good j m → ∀ u ∈ window l, ∀ v ∈ window m, rel i j u v →
      ∀ᶠ y : E × H3ModQ in 𝓝 (p,u), test l m y.1 y.2) →
    ∃ (n : ℕ) (r : Fin n → I) (lift : Fin n → L) (V : Fin n → Set H3ModQ),
      (∀ b, good (r b) (lift b) ∧ IsOpen (V b) ∧ V b ⊆ window (lift b)) ∧
      ∀ᶠ μ in 𝓝 p,
        (∀ b, μ ∈ live (lift b)) ∧
        (∀ i x, (μ,x) ∈ K i → ∃ b, r b = i ∧ x ∈ V b) ∧
        ∀ b d, ∀ u ∈ V b, ∀ v ∈ V d, rel (r b) (r d) u v → test (lift b) (lift d) μ u := by
  classical
  intro E I L _ _ p K a good window live test rel compact step cond meet
  let X := fun i => Prod.snd '' (K i ∩ Prod.fst ⁻¹' {p})
  have cx (i) : IsCompact (X i) := ((compact i).inter_right
    (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  have chooseOne (i) (x : X i) :
      ∃ l : L, good i l ∧ ∃ r : ℝ, 0 < r ∧ closedBall x.val r ⊆ window l := by
    have m : (p,x.val) ∈ K i := by
      obtain ⟨⟨y,z⟩,⟨m,hp⟩,e⟩ := x.property
      change y = p at hp
      change z = x.val at e
      rwa [← hp,← e]
    obtain ⟨l,hl,xl⟩ := step i _ m
    obtain ⟨r,pr,hr⟩ := Metric.mem_nhds_iff.mp ((cond i l hl).1.mem_nhds xl)
    obtain ⟨s,ps,lt⟩ := exists_between pr
    exact ⟨l,hl,s,ps,(closedBall_subset_ball lt).trans hr⟩
  choose l gl rad pr incl using chooseOne
  have cv (i) := (cx i).elim_finite_subcover (fun x : X i => ball x.val (rad i x))
    (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (pr i ⟨y,hy⟩)⟩)
  choose s hs using cv
  let J := Σ i, ↥(s i)
  let n := Fintype.card J
  let e : Fin n ≃ J := (Fintype.equivFin J).symm
  let r := fun b => (e b).1
  let u := fun b => (e b).2.val
  let d := fun b => l (r b) (u b)
  let V := fun b => ball (u b).val (rad (r b) (u b))
  let W := fun b => closedBall (u b).val (rad (r b) (u b))
  have fit (b) : W b ⊆ window (d b) := incl _ _
  have g (b) : good (r b) (d b) := gl _ _
  have cc (b) : IsCompact (W b) := isCompact_closedBall _ _
  refine ⟨n,r,d,V,fun b => ⟨g b,isOpen_ball,ball_subset_closedBall.trans (fit b)⟩,?_⟩
  have remain (i) : ∀ᶠ μ in 𝓝 p, ∀ x, (μ,x) ∈ K i → ∃ b, r b = i ∧ x ∈ V b := by
    let B := ⋃ b, ⋃ (_ : r b = i), V b
    have bo : IsOpen B := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    have sub : ∀ x, (p,x) ∈ K i → x ∈ B := by
      intro x hx
      obtain ⟨z,mz,mem⟩ := mem_iUnion₂.mp (hs i (show x ∈ X i from ⟨(p,x),⟨hx,rfl⟩,rfl⟩))
      let j : J := ⟨i,⟨z,mz⟩⟩
      have eq : e (e.symm j) = j := e.apply_symm_apply _
      refine mem_iUnion₂.mpr ⟨e.symm j,congrArg Sigma.fst eq,?_⟩
      change x ∈ (fun w : J => ball w.2.val.val (rad w.1 w.2.val)) (e (e.symm j))
      rw [eq]
      exact mem
    filter_upwards [capSlice _ (compact i) p _ bo sub] with μ h
    intro x hx
    obtain ⟨b,hb,bx⟩ := mem_iUnion₂.mp (h x hx)
    exact ⟨b,hb,bx⟩
  have st (b c) : ∀ᶠ μ in 𝓝 p, ∀ x ∈ V b, ∀ y ∈ V c,
      rel (r b) (r c) x y → test (d b) (d c) μ x := by
    have compact' := ((cc b).prod (cc c)).inter_right (sepSky (a (r b)) (a (r c)))
    have eq := capTest p _ compact' (test (d b) (d c)) fun z h =>
      meet _ _ _ _ (g b) (g c) _ (fit b h.1.1) _ (fit c h.1.2) h.2
    filter_upwards [eq] with μ h
    exact fun x hx y hy hxy => h (x,y) ⟨⟨ball_subset_closedBall hx,ball_subset_closedBall hy⟩,hxy⟩
  exact (eventually_all.mpr (fun b => (cond _ _ (g b)).2)).and
    ((eventually_all.mpr remain).and (eventually_all.mpr fun b => eventually_all.mpr (st b)))
private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
private lemma axisAt : Continuous (fun q : H3ModQ => h1ChosenStraighteningAxisV1 q 1) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
  fin_cases i
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1



theorem S_h_4_native_finite_cells_v6_v1
    (stars : T_h_4_native_square_on_stars_v6) :
    T_h_4_native_finite_cells_v6 := by
  intro k κ V E U C α β _ _ _ _ _ _ _ a Tin R Dg L Y sites H D ι _ _ _ π O f h p β₀ E₀ A allow Ω back Λ Z S T hp hedge hal hπ he hnear sel compact patch provision
  obtain ⟨W,hw,hpair⟩ := stars H π O f h p Ω back Λ hp hedge hal hπ he hnear
  let J := H4NativeLinkV6 D ι κ × α
  let good := fun i (j : J) => sel i j.1 j.2
  let window := fun j : J => W j.1 j.2
  let live := fun j : J => j.1.Ω
  let rel := fun i j (u v : H3ModQ) => P1P1Same (A.angle i).1 (A.angle i).2 (u 0,u 1)
    (A.angle j).1 (A.angle j).2 (v 0,v 1)
  let test := fun (l m : J) (μ : D × MPt) u =>
    ∃ Δ P M N S U, μ.1 ∈ Δ ∧ l.1.a.f μ (h1ChosenStraighteningAxisV1 u 1) ∈ P ∧
      l.1.square m.1 O Z Δ P M N S U
  let p₀ := (p,(0 : MPt))
  have seed (i) (l : J) (hl : good i l) := hw l.1 l.2
    ⟨hl.2.2.2.1,hl.2.2.2.2.1,hl.2.2.2.2.2.1,patch _⟩
  have step (i) (x) (hx : (p₀,x) ∈ A.core i) : ∃ l, good i l ∧ x ∈ window l := by
    obtain ⟨l,c,g,hv⟩ := provision i x hx
    exact ⟨(l,c),g,hv ▸ (seed i (l,c) g).2.1⟩
  have cond (i) (l) (hl : good i l) : IsOpen (window l) ∧ live l ∈ 𝓝 p₀ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,op,inΩ,_⟩ := hl.2.2.2.1
    exact ⟨(seed i l hl).1,op.mem_nhds inΩ⟩
  have meet (i j l m) (hl : good i l) (hm : good j m)
      (u) (hu : u ∈ window l) (v) (hv : v ∈ window m) (eq : rel i j u v) :
      ∀ᶠ y : (D × MPt) × H3ModQ in 𝓝 (p₀,u), test l m y.1 y.2 := by
    have q := hpair l.1 m.1 l.2 m.2
      ⟨hl.2.2.2.1,hl.2.2.2.2.1,hl.2.2.2.2.2.1,patch _⟩
      ⟨hm.2.2.2.1,hm.2.2.2.2.1,hm.2.2.2.2.2.1,patch _⟩ u hu v hv
    obtain ⟨Δ,P,M,N,B,U,mΔ,ma,s⟩ := q (by
      rw [hl.2.2.1,hm.2.2.1]
      exact eq)
    obtain ⟨ha,_,pa,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z,t,_,sub,_⟩ := hl.2.2.2.1
    have ax := (chosen_axis_mem ((seed _ _ hl).2.2 hu) z t one_ne_zero).1
    have cont : ContinuousAt (fun y : (D × MPt) × H3ModQ =>
        l.1.a.f y.1 (h1ChosenStraighteningAxisV1 y.2 1)) (p₀,u) :=
      (ha.pair.analytic _ ⟨pa,sub ax⟩).continuousAt.comp
        (f := fun y : (D × MPt) × H3ModQ => (y.1,h1ChosenStraighteningAxisV1 y.2 1))
        (continuousAt_fst.prodMk (axisAt.continuousAt.comp continuousAt_snd))
    have forward := s.2.2.2.2.2.2.1
    filter_upwards [((continuous_fst.comp continuous_fst).continuousAt.eventually
      (forward.paramOpen.mem_nhds mΔ)),cont.eventually (forward.tgtOpen.mem_nhds ma)] with y hn hp'
    exact ⟨Δ,P,M,N,B,U,hn,hp',s⟩
  obtain ⟨n,r,d,V',all,ev⟩ := compactCells p₀ A.core A.angle good window live test compact
    step cond meet
  exact ⟨n,r,fun b => (d b).1,fun b => (d b).2,V',
    fun b => ⟨(all b).1,(all b).2.1,((all b).2.2.trans (seed _ _ (all b).1).2.2)⟩,ev⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
