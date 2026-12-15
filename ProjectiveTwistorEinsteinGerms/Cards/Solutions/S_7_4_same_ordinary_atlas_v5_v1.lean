module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_same_ordinary_atlas_v5

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

set_option maxHeartbeats 4700000
set_option maxRecDepth 4600

private abbrev OA := Fin 3 → ℂ
private abbrev At {ι : Type} (A : OrdinaryTuple ι) :=
  IsHoloAtlas 3 A.U A.O A.φ
private abbrev EqA {ι : Type} (A : OrdinaryTuple ι) := AtlasSame A.O A.φ
private abbrev InA {ι : Type} (A : OrdinaryTuple ι) := AtlasInChart A.O
private abbrev Dta {ι : Type} (A : OrdinaryTuple ι) :=
  IsOrdinaryDataPartial A.U A.O A.φ A.ℓ A.lam A.aK A.τ A.β A.κ

section
variable {ι : Type} {A : OrdinaryTuple ι} {p q r : ι × (Fin 3 → ℂ)} {i j : ι}

private lemma reflA (h : At A) (hp : p.2 ∈ A.U p.1) : EqA A p p :=
  ⟨(h.2.2.1 p.1).1.symm ▸ hp, (h.2.2.1 p.1).2 p.2 hp⟩

private lemma symA (h : At A) (e : EqA A p q) : EqA A q p :=
  ⟨e.2 ▸ h.2.2.2.2.1 p.1 q.1 e.1, by rw [← e.2, h.2.2.2.2.2.1 p.1 q.1 p.2 e.1]⟩

private lemma trA (h : At A) (e : EqA A p q) (d : EqA A q r) : EqA A p r := by
  have ht := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 e.1 (e.2.symm ▸ d.1)
  exact ⟨ht.1, by rw [← ht.2, e.2, d.2]⟩

private lemma inA (h : At A) (e : EqA A p q) (hp : InA A p i) :
    InA A q i ∧ atlasCoord A.φ p i = atlasCoord A.φ q i := by
  have s := symA h e
  have t := h.2.2.2.2.2.2.1 q.1 p.1 i q.2 s.1 (s.2.symm ▸ hp)
  exact ⟨t.1, by unfold atlasCoord; rw [← s.2, t.2]⟩

private lemma coA (h : At A) (hi : InA A p i) (hj : InA A p j) :
    EqA A (i, atlasCoord A.φ p i) (j, atlasCoord A.φ p j) :=
  trA h (symA h (show EqA A p (i, atlasCoord A.φ p i) from ⟨hi,rfl⟩)) ⟨hj,rfl⟩

private lemma apartA (h : At A) (hp : p.2 ∈ A.U p.1) (hq : q.2 ∈ A.U q.1)
    (hne : ¬ EqA A p q) :
    ∀ᶠ t in 𝓝 (p.2,q.2), ¬ EqA A (p.1,t.1) (q.1,t.2) := by
  let R := {t : OA × OA | EqA A (p.1,t.1) (q.1,t.2)}
  have hcl : (p.2,q.2) ∉ closure R := by
    intro hm
    obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hm
    apply hne
    refine h.2.2.2.2.2.2.2 _ _ _ hp _ hq ⟨fun n => (s n).1,fun n => (hs n).1,
      continuous_fst.continuousAt.tendsto.comp ht,?_⟩
    exact (continuous_snd.continuousAt.tendsto.comp ht).congr
      (fun n => (hs n).2.symm)
  exact (isClosed_closure.isOpen_compl.eventually_mem hcl).mono
    fun _ ht hm => ht (subset_closure hm)

-- Composition of a change of frame and a weight-six translation.
private def starA (u v : ℂ × ℂ) : ℂ × ℂ :=
  (v.1 * u.1,u.2 + u.1 ^ 6 * v.2)
private def leg (A : OrdinaryTuple ι) (p q : ι × OA) : ℂ × ℂ :=
  (A.lam p.1 q.1 p.2,A.β p.1 q.1 p.2)

private lemma assocA (u v w : ℂ × ℂ) :
    starA (starA u v) w = starA u (starA v w) := by
  ext <;> simp only [starA] <;> ring

private lemma unitA (u : ℂ × ℂ) : starA (1,0) u = u ∧ starA u (1,0) = u := by
  simp [starA]

private lemma cocA (h : Dta A) (e : EqA A p q) (d : EqA A q r) :
    starA (leg A p q) (leg A q r) = leg A p r := by
  have h' : A.φ p.1 q.1 p.2 ∈ A.O q.1 r.1 := e.2.symm ▸ d.1
  have l := h.2.1.2.2 p.1 q.1 r.1 p.2 e.1 h'
  have b := h.2.2.2.2.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 e.1 h'
  rw [e.2] at l b
  exact Prod.ext l b.symm

private lemma diagA (h : Dta A) (hp : p.2 ∈ A.U p.1) : leg A p p = (1,0) := by
  have d := cocA h (reflA h.1 hp) (reflA h.1 hp)
  have l : (leg A p p).1 = 1 := h.2.1.2.1 _ _ hp
  have b := congrArg Prod.snd d
  simp only [starA,l,one_pow,one_mul] at b
  exact Prod.ext l (add_eq_left.mp b)

private lemma leg_ne (h : Dta A) (e : EqA A p q) : A.lam p.1 q.1 p.2 ≠ 0 := by
  have h' := congrArg Prod.fst ((cocA h e (symA h.1 e)).trans
    (diagA h ((h.1.2.1 _ _).2 e.1)))
  exact right_ne_zero_of_mul_eq_one h'

end

-- A compact family of compatible germs of arbitrary values. Select a
-- finite cover by balls with their closures still inside the domains.
private lemma glueA {ι B : Type} [Nonempty B] {S : Set (Fin 3 → ℂ)} (hS : IsCompact S)
    (D : ι → Set (Fin 3 → ℂ)) (G : ι → (Fin 3 → ℂ) → B) (hop : ∀ i, IsOpen (D i))
    (hcov : ∀ y ∈ S, ∃ i, y ∈ D i)
    (hag : ∀ y ∈ S, ∀ i j, y ∈ D i → y ∈ D j → G i =ᶠ[𝓝 y] G j) :
    ∃ g : (Fin 3 → ℂ) → B, ∀ y ∈ S, ∀ i, y ∈ D i → g =ᶠ[𝓝 y] G i := by
  classical
  choose i hi using fun y : S => hcov y y.property
  choose r hr hsub using fun y : S =>
    Metric.mem_nhds_iff.mp ((hop (i y)).mem_nhds (hi y))
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover (fun y : S => ball (y : OA) (r y / 2))
    (fun _ => isOpen_ball) (fun y hy =>
      mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (half_pos (hr _))⟩)
  let R := fun x : OA => ∃ y ∈ t, x ∈ ball (y : OA) (r y / 2)
  let g : OA → B := fun x => if hx : R x then G (i hx.choose) x else Classical.arbitrary B
  refine ⟨g,?_⟩
  intro x hx j hj
  have hR : ∀ᶠ w in 𝓝 x, R w := by
    obtain ⟨y,hyt,hy⟩ := mem_iUnion₂.mp (ht hx)
    exact (isOpen_ball.eventually_mem hy).mono fun _ hw => ⟨y,hyt,hw⟩
  have hh (y : S) : ∀ᶠ w in 𝓝 x, w ∈ ball (y : OA) (r y / 2) → G (i y) w = G j w := by
    by_cases h : x ∈ closedBall (y : OA) (r y / 2)
    · exact (hag x hx (i y) j (hsub y (closedBall_subset_ball (half_lt_self (hr y)) h)) hj).mono
        fun _ e _ => e
    exact (isClosed_closedBall.isOpen_compl.eventually_mem h).mono
      fun _ hn hw => (hn (ball_subset_closedBall hw)).elim
  filter_upwards [hR, eventually_all.mpr (fun y : t => hh y)]
    with w hw he
  dsimp only [g]; rw [dite_eq_left hw]
  exact he ⟨_,hw.choose_spec.1⟩ hw.choose_spec.2


private def locI {ι : Type} (W : OrdinaryTuple ι) (Y : OA → ι × OA) (x : OA) :=
  ∃ (i : ι) (I : OA → OA), let F := fun y => atlasCoord W.φ (Y y) i
    (∀ᶠ y in 𝓝 x, InA W (Y y) i ∧ I (F y) = y) ∧
    ∀ᶠ w in 𝓝 (F x), DifferentiableAt ℂ I w ∧ F (I w) = w

private lemma inverseA {ι : Type} {W : OrdinaryTuple ι} {Z : OrdinaryTuple Bool}
    (hW : At W) (hZ : At Z) (V : Bool → Set OA) (Y : Bool → OA → ι × OA)
    (hv : ∀ a, IsOpen (V a) ∧ V a ⊆ Z.U a)
    (hI : ∀ a, ∀ x ∈ V a, locI W (Y a) x)
    (inj : ∀ a b x y, x ∈ V a → y ∈ V b → EqA W (Y a x) (Y b y) →
      EqA Z (a,x) (b,y)) :
    let f := fun p : Bool × OA => Y p.1 p.2
    ∃ (V' : ι → Set OA) (g : ι × OA → Bool × OA),
      (∀ i, IsOpen (V' i) ∧ V' i ⊆ W.U i) ∧
      IsAtlasMapOn W.O W.φ Z.O Z.φ V' g ∧
      (∀ p q, AtlasMapsTo Z.O Z.φ W.O W.φ V f p q ↔ AtlasMapsTo W.O W.φ Z.O Z.φ V' g q p) ∧
      ∀ a x, x ∈ V a → ∀ q, EqA W (Y a x) q → q.2 ∈ V' q.1 ∧ EqA Z (g q) (a,x) := by
  intro f
  classical
  let V' := fun i => {w : OA | ∃ p : Bool × OA, p.2 ∈ V p.1 ∧ EqA W (f p) (i,w)}
  choose! g hg using fun (q : ι × OA) (hq : q.2 ∈ V' q.1) =>
    (show ∃ p : Bool × OA, p.2 ∈ V p.1 ∧ EqA W (f p) q from hq)
  have hs (a x) (hx : x ∈ V a) (q) (e : EqA W (Y a x) q) :
      q.2 ∈ V' q.1 ∧ EqA Z (g q) (a,x) := by
    have hq : q.2 ∈ V' q.1 := ⟨(a,x),hx,e⟩
    exact ⟨hq,inj _ _ _ _ (hg q hq).1 hx (trA hW (hg q hq).2 (symA hW e))⟩
  have ht (i w) (hw : w ∈ V' i) :
      (∀ᶠ w' in 𝓝 w, w' ∈ V' i) ∧ ∃ a, IsAtlasHolAt Z.O Z.φ (fun w' => g (i,w')) w a := by
    obtain ⟨⟨a,x⟩,hx,he⟩ := hw
    change EqA W (Y a x) (i,w) at he
    obtain ⟨j,I,hj,hi⟩ := hI a x hx
    have hc := trA hW (symA hW he)
      (show EqA W (Y a x) (j,atlasCoord W.φ (Y a x) j) from ⟨hj.self_of_nhds.1,rfl⟩)
    have hd := (hW.2.2.2.1 i j).differentiableAt ((hW.2.1 i j).1.mem_nhds hc.1)
    have e : W.φ i j w = atlasCoord W.φ (Y a x) j := hc.2
    have te := hd.continuousAt.tendsto
    rw [e] at te
    have ti := hi.self_of_nhds.1.continuousAt.tendsto.comp te
    rw [hj.self_of_nhds.2] at ti
    have he' : ∀ᶠ w' in 𝓝 w, w' ∈ V' i ∧
        EqA Z (g (i,w')) (a,I (W.φ i j w')) := by
      filter_upwards [ti.eventually ((hv a).1.eventually_mem hx),ti.eventually hj,
        te.eventually hi,(hW.2.1 i j).1.eventually_mem hc.1] with w' hw' hj' hi' hm
      exact hs a _ hw' (i,w') (trA hW
        (show EqA W (Y a (I (W.φ i j w'))) (j,W.φ i j w') from ⟨hj'.1,hi'.2⟩)
        (symA hW ⟨hm,rfl⟩))
    refine ⟨he'.mono fun _ h => h.1,a,he'.mono fun _ h => h.2.1,?_⟩
    have di : DifferentiableAt ℂ I (atlasCoord W.φ (Y a x) j) := hi.self_of_nhds.1
    rw [← e] at di
    exact (di.comp w hd).congr_of_eventuallyEq (he'.mono fun _ h => h.2.2)
  refine ⟨V',g,fun i => ⟨isOpen_iff_mem_nhds.mpr (fun w hw => (ht i w hw).1),?_⟩,
    ⟨?_,fun p hp => (ht _ _ hp).2⟩,?_,hs⟩
  · rintro w ⟨p,_,he⟩
    exact (hW.2.1 i (f p).1).2 (symA hW he).1
  · intro p q hp hq he
    exact inj _ _ _ _ (hg p hp).1 (hg q hq).1
      (trA hW (trA hW (hg p hp).2 he) (symA hW (hg q hq).2))
  · intro p q
    constructor
    · rintro ⟨x,hpx,hx,e⟩
      obtain ⟨hq,he⟩ := hs x.1 x.2 hx q e
      exact ⟨q,reflA hW ((hW.2.1 _ _).2 (symA hW e).1),hq,trA hZ he (symA hZ hpx)⟩
    · rintro ⟨y,hqy,hy,e⟩
      exact ⟨g y,symA hZ e,(hg y hy).1,trA hW (hg y hy).2 (symA hW hqy)⟩


private def nice {ι : Type} (Z : OrdinaryTuple Bool) (W : OrdinaryTuple ι)
    (a : Bool) (Y : OA → ι × OA) (L v : ι → OA → ℂ) (i : ι) (y : OA) :=
  let F := fun x => atlasCoord W.φ (Y x) i
  (∀ᶠ x in 𝓝 y, InA W (Y x) i) ∧ DifferentiableAt ℂ F y ∧
    DifferentiableAt ℂ (L i) y ∧ DifferentiableAt ℂ (v i) y ∧ L i y ≠ 0 ∧
    W.aK i (F y) * (transJac F y).det = L i y ^ 4 * Z.aK a y ∧
    ∀ w, W.τ i (F y) (fderiv ℂ F y w) = L i y ^ 2 * Z.τ a y w

private lemma moveA {ι : Type} {Z : OrdinaryTuple Bool} {W : OrdinaryTuple ι}
    {a : Bool} {Y : OA → ι × OA} {L v : ι → OA → ℂ} {i j : ι} {y : OA}
    (h : Dta W) (hi : nice Z W a Y L v i y) (hj : InA W (Y y) j)
    (he : ∀ᶠ x in 𝓝 y, InA W (Y x) j →
      L j x = W.lam i j (atlasCoord W.φ (Y x) i) * L i x ∧
      v j x = v i x - L i x ^ 6 * W.β i j (atlasCoord W.φ (Y x) i)) :
    nice Z W a Y L v j y := by
  let F := fun x => atlasCoord W.φ (Y x) i
  let G := fun x => atlasCoord W.φ (Y x) j
  obtain ⟨hm,hf,hl,hv,hn,ha,ht⟩ := hi
  have ex := coA h.1 hm.self_of_nhds hj
  have ho : W.O i j ∈ 𝓝 (F y) := (h.1.2.1 i j).1.mem_nhds ex.1
  have hnear : ∀ᶠ x in 𝓝 y, InA W (Y x) j ∧ G x = W.φ i j (F x) := by
    filter_upwards [hm,hf.continuousAt.tendsto.eventually ho] with x hx hx'
    have hh := trA h.1 (show EqA W (Y x) (i,F x) from ⟨hx,rfl⟩)
      (show EqA W (i,F x) (j,W.φ i j (F x)) from ⟨hx',rfl⟩)
    exact ⟨hh.1,hh.2⟩
  have ee := (he.and hnear).mono fun _ e => e.1 e.2.1
  have eg : G =ᶠ[𝓝 y] W.φ i j ∘ F := hnear.mono fun _ h => h.2
  have dp := (h.1.2.2.2.1 i j).differentiableAt ho
  have dl := (h.2.1.1 i j).differentiableAt ho
  have db := (h.2.2.2.2.2.2.2.2.2.1 i j).differentiableAt ho
  have ej : transJac G y = transJac (W.φ i j) (F y) * transJac F y := by
    unfold transJac
    rw [eg.fderiv_eq,fderiv_comp y dp hf]
    exact LinearMap.toMatrix'_comp (fderiv ℂ (W.φ i j) (F y)).toLinearMap (fderiv ℂ F y).toLinearMap
  refine ⟨hnear.mono fun _ h => h.1,(dp.comp y hf).congr_of_eventuallyEq eg,
    ((dl.comp y hf).mul hl).congr_of_eventuallyEq (ee.mono fun _ e => e.1),
    (hv.sub ((hl.pow 6).mul (db.comp y hf))).congr_of_eventuallyEq (ee.mono fun _ e => e.2),
    ?_,?_,?_⟩
  · rw [ee.self_of_nhds.1]
    exact mul_ne_zero (leg_ne h ex) hn
  · change W.aK j (G y) * (transJac G y).det = _
    rw [ee.self_of_nhds.1,hnear.self_of_nhds.2,ej,Matrix.det_mul,← mul_assoc,
      h.2.2.2.2.2.2.1 i j (F y) ex.1,mul_assoc,ha,mul_pow,mul_assoc]
  · intro w
    change W.τ j (G y) (fderiv ℂ G y w) = _
    rw [ee.self_of_nhds.1,hnear.self_of_nhds.2,eg.fderiv_eq,fderiv_comp y dp hf,
      ContinuousLinearMap.comp_apply,h.2.2.2.2.2.2.2.2.1 i j (F y) ex.1,ht,mul_pow,mul_assoc]


private lemma tubesA {S : Set OA} (hs : IsCompact S)
    (R : Bool → Bool → OA → OA → Prop)
    (hr : ∀ a b, ∀ x ∈ S, ∀ y ∈ S, ∀ᶠ t in 𝓝 (x,y), R a b t.1 t.2) :
    ∃ U : Set OA, IsOpen U ∧ S ⊆ U ∧ ∀ a b, ∀ x ∈ U, ∀ y ∈ U, R a b x y := by
  let P := {t : OA × OA | ∀ a b, R a b t.1 t.2}
  have h : S ×ˢ S ⊆ interior P := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact mem_interior_iff_mem_nhds.mpr (eventually_all.mpr fun a =>
      eventually_all.mpr fun b => hr a b x hx y hy)
  obtain ⟨U,V,ho,ho',hm,hm',he⟩ := generalized_tube_lemma hs hs isOpen_interior h
  exact ⟨U ∩ V,ho.inter ho',subset_inter hm hm',fun a b x hx y hy =>
    interior_subset (he (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩)) a b⟩

private lemma smallA (R : Bool → Point × ℂ → Prop)
    (hr : ∀ a (z : ℂ), ‖z‖ ≤ 1 → ∀ᶠ u in 𝓝 ((0 : Point),z), ‖u.2‖ ≤ 1 → R a u) :
    ∀ᶠ x in 𝓝 (0 : Point), ∀ a (z : ℂ), ‖z‖ ≤ 1 → R a (x,z) := by
  let T := {u : Point × ℂ | ∀ a, ‖u.2‖ ≤ 1 → R a u}
  have h : {(0 : Point)} ×ˢ closedBall (0 : ℂ) 1 ⊆ interior T := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    change x = 0 at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (eventually_all.mpr fun a =>
      hr a z (mem_closedBall_zero_iff.mp hz))
  obtain ⟨U,V,ho,_,hm,hm',he⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) isOpen_interior h
  filter_upwards [ho.eventually_mem (hm (mem_singleton _))] with x hx
  exact fun a z hz => interior_subset (he (show (x,z) ∈ U ×ˢ V from
    ⟨hx,hm' (mem_closedBall_zero_iff.mpr hz)⟩)) a hz


section
variable {ι : Type} {Z : OrdinaryTuple Bool} {W : OrdinaryTuple ι}
    {Y : Bool → (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)}
    {M : Bool → (Fin 3 → ℂ) → ι → ℂ × ℂ}

private def repA (W : OrdinaryTuple ι) (p : ι × OA) (i : ι) :=
  (i,atlasCoord W.φ p i)
private def squareA (Z : OrdinaryTuple Bool) (W : OrdinaryTuple ι)
    (Y : Bool → OA → ι × OA) (M : Bool → OA → ι → ℂ × ℂ)
    (a b : Bool) (x y : OA) :=
  EqA W (Y a x) (Y b y) ∧ ∀ i j, InA W (Y a x) i → InA W (Y b y) j →
    starA (leg Z (a,x) (b,y)) (M b y j) =
      starA (M a x i) (leg W (repA W (Y a x) i) (repA W (Y b y) j))

private lemma reverseA (hZ : Dta Z) (hW : Dta W) {a b : Bool} {x y : OA}
    (e : EqA Z (a,x) (b,y)) (h : squareA Z W Y M a b x y) :
    squareA Z W Y M b a y x := by
  refine ⟨symA hW.1 h.1,?_⟩
  intro j i hj hi
  have d : EqA W (repA W (Y a x) i) (repA W (Y b y) j) :=
    trA hW.1 (symA hW.1 (show EqA W (Y a x) (repA W (Y a x) i) from ⟨hi,rfl⟩))
      (trA hW.1 h.1 ⟨hj,rfl⟩)
  have s := congrArg (fun t => starA (leg Z (b,y) (a,x))
    (starA t (leg W (repA W (Y b y) j) (repA W (Y a x) i)))) (h.2 i j hi hj)
  rw [← assocA,← assocA,cocA hZ (symA hZ.1 e) e,
    diagA hZ ((hZ.1.2.1 b a).2 (symA hZ.1 e).1),(unitA _).1,
    assocA (M a x i),cocA hW d (symA hW.1 d),
    diagA hW ((hW.1.2.1 _ _).2 d.1),(unitA _).2] at s
  exact s.symm

private lemma enlargeA (hW : Dta W) {a b : Bool} {x y : OA} {i j : ι}
    (hi : InA W (Y a x) i) (hj : InA W (Y b y) j)
    (e : EqA W (repA W (Y a x) i) (repA W (Y b y) j))
    (hx : ∀ l, InA W (Y a x) l → M a x l =
      starA (M a x i) (leg W (repA W (Y a x) i) (repA W (Y a x) l)))
    (hy : ∀ l, InA W (Y b y) l → M b y l =
      starA (M b y j) (leg W (repA W (Y b y) j) (repA W (Y b y) l)))
    (hs : starA (leg Z (a,x) (b,y)) (M b y j) =
      starA (M a x i) (leg W (repA W (Y a x) i) (repA W (Y b y) j))) :
    squareA Z W Y M a b x y := by
  have hf := trA hW.1 (show EqA W (Y a x) (repA W (Y a x) i) from ⟨hi,rfl⟩)
    (trA hW.1 e (symA hW.1 (show EqA W (Y b y) (repA W (Y b y) j) from ⟨hj,rfl⟩)))
  refine ⟨hf,?_⟩
  intro l m hl hm
  have u : EqA W (repA W (Y a x) i) (repA W (Y a x) l) := coA hW.1 hi hl
  have w : EqA W (repA W (Y b y) j) (repA W (Y b y) m) := coA hW.1 hj hm
  have t := trA hW.1 (symA hW.1 u) (trA hW.1 e w)
  rw [hy m hm,← assocA,hs,hx l hl,assocA,assocA,cocA hW e w,cocA hW u t]

private lemma injectA (hZ : At Z) (hW : At W) {a b : Bool} {x y : OA}
    (hx : ∃ i, IsAtlasHolAt W.O W.φ (Y a) x i)
    (hy : ∃ j, IsAtlasHolAt W.O W.φ (Y b) y j)
    (hl : locI W (Y b) y)
    (hm : EqA W (Y a x) (Y b y) → EqA Z (a,x) (b,y))
    (hf : ∀ᶠ t in 𝓝 (x,y), EqA Z (a,t.1) (b,t.2) → EqA W (Y a t.1) (Y b t.2)) :
    ∀ᶠ t in 𝓝 (x,y), EqA W (Y a t.1) (Y b t.2) → EqA Z (a,t.1) (b,t.2) := by
  by_cases e : EqA W (Y a x) (Y b y)
  · obtain ⟨j,I,hj,_⟩ := hl
    have ez := hm e
    have eq : Z.φ a b x = y := ez.2
    have ho := (hZ.2.1 a b).1.mem_nhds ez.1
    have ht := ((hZ.2.2.2.1 a b).differentiableAt ho).continuousAt.tendsto
    rw [eq] at ht
    have hp : Tendsto (fun w => (w,Z.φ a b w)) (𝓝 x) (𝓝 (x,y)) :=
      tendsto_id.prodMk_nhds ht
    have ht₁ : Tendsto (@Prod.fst OA OA) (𝓝 (x,y)) (𝓝 x) := continuous_fst.continuousAt
    filter_upwards [ht₁.eventually (hp.eventually hf),ht₁.eventually ho,
      ht₁.eventually (ht.eventually hj),continuous_snd.continuousAt.tendsto.eventually hj]
      with t he hu h1 h2
    intro heq
    have hc := trA hW (symA hW (he ⟨hu,rfl⟩)) heq
    have ec := (inA hW hc h1.1).2
    exact ⟨hu,h1.2.symm.trans ((congrArg I ec).trans h2.2)⟩
  obtain ⟨i,hi,di⟩ := hx
  obtain ⟨j,hj,dj⟩ := hy
  have hne : ¬ EqA W (repA W (Y a x) i) (repA W (Y b y) j) :=
    fun h => e (trA hW (show EqA W (Y a x) (repA W (Y a x) i) from ⟨hi.self_of_nhds,rfl⟩) (trA hW h (symA hW
      (show EqA W (Y b y) (repA W (Y b y) j) from ⟨hj.self_of_nhds,rfl⟩))))
  have sep := apartA hW ((hW.2.1 _ _).2 (hW.2.2.2.2.1 _ _ hi.self_of_nhds))
    ((hW.2.1 _ _).2 (hW.2.2.2.2.1 _ _ hj.self_of_nhds)) hne
  have ct := (di.continuousAt.comp (x := (x,y)) continuousAt_fst).prodMk
    (dj.continuousAt.comp (x := (x,y)) continuousAt_snd)
  filter_upwards [ct.tendsto.eventually sep,continuous_fst.continuousAt.tendsto.eventually hi,
    continuous_snd.continuousAt.tendsto.eventually hj] with t hn h1 h2
  intro h
  exact (hn (trA hW (symA hW (show EqA W (Y a t.1) (repA W (Y a t.1) i) from
    ⟨h1,rfl⟩)) (trA hW h ⟨h2,rfl⟩))).elim

end


/-- We use the prescribed map on both hemispheres. Extend each local
coefficient pair to every visible target chart by the bundle and cocycle
laws, then glue the extended germs. Compactness on pairs of closed discs
enforces compatibility and injectivity on a single open neighbourhood. -/
theorem S_7_4_same_ordinary_atlas_v5_v1 : T_7_4_same_ordinary_atlas_v5 := by
  classical
  intro ι Λ₀ Z W H X σ Y D N d hZo hWo hs c F hc hd hl ho ht f
  have hZ : Dta Z := hZo.1.1
  have hW : Dta W := hWo.1.1
  have ez : IsLineEmbedding Z.O Z.φ (Z.ℓ 0) := hZ.2.2.2.1.self_of_nhds.1
  have ew : IsLineEmbedding W.O W.φ (W.ℓ 0) := hW.2.2.2.1.self_of_nhds.1
  let S := c '' closedBall (0 : ℂ) 1
  have cm : Continuous c := continuous_pi fun j => by
    fin_cases j <;> first | exact continuous_id | exact continuous_const
  have cs : IsCompact S := (isCompact_closedBall _ _).image cm
  have sky (a) (z : ℂ) (hz : ‖z‖ ≤ 1) : Z.ℓ 0 a z = (a,c z) := by
    rw [hs,e1QuotientSkyLine,ite_eq_left hz,(hc a z hz).1]
  have cov (a) (y) (hy : y ∈ S) : ∃ i, y ∈ D a i := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact (hc a z (mem_closedBall_zero_iff.mp hz)).2.2.2.1
  let J := fun a i y => (N a i y, -d a i y)
  let P := fun a i y => repA W (Y a y) i
  let G := fun a i y j => if InA W (Y a y) j then
    starA (J a i y) (leg W (P a i y) (P a j y)) else (0,0)
  have coherence (a) (y) (hy : y ∈ S) (i j) (hi : y ∈ D a i) (hj : y ∈ D a j) :
      G a i =ᶠ[𝓝 y] G a j := by
    obtain ⟨z,hz,rfl⟩ := hy
    filter_upwards [(hd a i).1.eventually_mem hi,(hd a j).1.eventually_mem hj,
      ho a i j z (mem_closedBall_zero_iff.mp hz) hi hj] with x xi xj hh
    have tr : J a j x = starA (J a i x) (leg W (P a i x) (P a j x)) := by
      refine Prod.ext hh.1 ?_
      change -d a j x = -d a i x + N a i x ^ 6 * W.β i j (F a i x)
      linear_combination hh.2
    have e : EqA W (P a i x) (P a j x) := coA hW.1 ((hd a i).2 _ xi) ((hd a j).2 _ xj)
    funext l
    dsimp only [G]
    split
    · rename_i hx
      have e' : EqA W (P a j x) (P a l x) := coA hW.1 ((hd a j).2 _ xj) hx
      rw [tr,assocA,cocA hW e e']
    · rfl
  choose M hm using fun a => glueA cs (D a) (G a) (fun i => (hd a i).1) (cov a) (coherence a)
  let L := fun a i y => (M a y i).1
  let v := fun a i y => -(M a y i).2
  have read (a) (i) (x) (hx : x ∈ S) (hi : x ∈ D a i) :
      ∀ᶠ y in 𝓝 x, InA W (Y a y) i ∧ M a y i = J a i y ∧
        ∀ j, InA W (Y a y) j → M a y j =
          starA (M a y i) (leg W (P a i y) (P a j y)) := by
    filter_upwards [hm a x hx i hi,(hd a i).1.eventually_mem hi] with y he hy
    have hyi := (hd a i).2 _ hy
    have hy' : (P a i y).2 ∈ W.U (P a i y).1 :=
      (hW.1.2.1 i _).2 (hW.1.2.2.2.2.1 _ _ hyi)
    have hmi : M a y i = J a i y := by
      rw [he]; dsimp only [G]; rw [ite_eq_left hyi,diagA hW hy',(unitA _).2]
    refine ⟨hyi,hmi,?_⟩
    intro j hj
    rw [hmi,he]; dsimp only [G]; rw [ite_eq_left hj]
  have read' (a i x) (hx : x ∈ S) (hi : x ∈ D a i) :
      ∀ᶠ y in 𝓝 x, L a i y = N a i y ∧ v a i y = d a i y := by
    filter_upwards [read a i x hx hi] with y hy
    dsimp only [L,v]
    rw [hy.2.1]
    exact ⟨rfl,neg_neg _⟩
  let Good := fun a y => y ∈ Z.U a ∧ locI W (Y a) y ∧
    (∃ i, IsAtlasHolAt W.O W.φ (Y a) y i) ∧
    ∀ j, InA W (Y a y) j → nice Z W a (Y a) (L a) (v a) j y
  have good (a) (x) (hx : x ∈ S) : ∀ᶠ y in 𝓝 x, Good a y := by
    obtain ⟨i,hi⟩ := cov a x hx
    have rr := read a i x hx hi
    have rv := read' a i x hx hi
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨I,hI,hF⟩ := (hl a i z (mem_closedBall_zero_iff.mp hz) hi).2
    have te := hF.self_of_nhds.2.2.1.continuousAt.tendsto
    filter_upwards [eventually_eventually_nhds.mpr rr,eventually_eventually_nhds.mpr rv,
      eventually_eventually_nhds.mpr hF,te.eventually (eventually_eventually_nhds.mpr hI)]
      with y ry vy fy iy
    obtain ⟨_,hy,hf,hn,hb,hne,ha,hτ⟩ := fy.self_of_nhds
    have hm' := ry.mono fun _ e => e.1
    refine ⟨hy,⟨i,I,(hm'.and (fy.mono fun _ h => h.1)),iy⟩,⟨i,hm',hf⟩,?_⟩
    intro j hj
    have hv := vy.self_of_nhds.1
    have ni : nice Z W a (Y a) (L a) (v a) i y := by
      refine ⟨hm',hf,hn.congr_of_eventuallyEq (vy.mono fun _ h => h.1),
        hb.congr_of_eventuallyEq (vy.mono fun _ h => h.2),?_,?_,?_⟩
      · rw [hv]; exact hne
      · rw [hv]; exact ha
      · rw [hv]; exact hτ
    refine moveA hW ni hj ?_
    filter_upwards [ry] with u hu
    intro hj'
    dsimp only [L,v]
    rw [hu.2.2 j hj']
    refine ⟨rfl,?_⟩
    change -((M a u i).2 + (M a u i).1 ^ 6 * W.β i j (F a i u)) =
      -(M a u i).2 - (M a u i).1 ^ 6 * W.β i j (F a i u)
    ring


  have flip (z : ℂ) (hz : ‖z‖ = 1) :
      EqA Z (false,c z) (true,c z⁻¹) := by
    have hn : z ≠ 0 := norm_pos_iff.mp (by rw [hz];norm_num)
    rw [← sky false z hz.le,← sky true z⁻¹ (by rw [norm_inv,hz,inv_one])]
    exact ez.1 _ _ _ _ (Or.inr ⟨by decide,hn,rfl⟩)
  have cross (z : ℂ) (hz : ‖z‖ = 1) :
      ∀ᶠ y in 𝓝 (c z), squareA Z W Y M false true y (Z.φ false true y) := by
    have x₀ : c z ∈ S := ⟨z,mem_closedBall_zero_iff.mpr hz.le,rfl⟩
    have x₁ : c z⁻¹ ∈ S := ⟨z⁻¹,mem_closedBall_zero_iff.mpr (by rw [norm_inv,hz,inv_one]),rfl⟩
    obtain ⟨i,hi⟩ := cov false _ x₀
    obtain ⟨j,hj⟩ := cov true _ x₁
    have ef := flip z hz
    have ct := ((hZ.1.2.2.2.1 false true).differentiableAt
      ((hZ.1.2.1 false true).1.mem_nhds ef.1)).continuousAt.tendsto
    have e : Z.φ false true (c z) = c z⁻¹ := ef.2
    rw [e] at ct
    filter_upwards [ht z hz i j hi hj,read false i _ x₀ hi,ct.eventually (read true j _ x₁ hj)]
      with y he h₀ h₁
    refine enlargeA hW h₀.1 h₁.1 ⟨he.1,he.2.1⟩ h₀.2.2 h₁.2.2 ?_
    rw [h₀.2.1,h₁.2.1]
    refine Prod.ext he.2.2.1 ?_
    change Z.β false true y + Z.lam false true y ^ 6 * -d true j (Z.φ false true y) =
      -d false i y + N false i y ^ 6 * W.β i j (F false i y)
    linear_combination he.2.2.2
  have diag (a x) (hx : x ∈ S) : ∀ᶠ y in 𝓝 x, squareA Z W Y M a a y y := by
    obtain ⟨i,hi⟩ := cov a x hx
    filter_upwards [read a i _ hx hi,good a x hx] with y hy hg
    have er : EqA W (P a i y) (P a i y) := coA hW.1 hy.1 hy.1
    refine enlargeA hW hy.1 hy.1 er hy.2.2 hy.2.2 ?_
    rw [diagA hZ (p := (a,y)) hg.1,diagA hW ((hW.1.2.1 _ _).2 er.1),
      (unitA _).1,(unitA _).2]
  have cross' (a b : Bool) (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
      (e : P1Same a z b w) :
      ∀ᶠ t in 𝓝 (c z,c w), EqA Z (a,t.1) (b,t.2) → squareA Z W Y M a b t.1 t.2 := by
    rcases e with ⟨rfl,rfl⟩ | ⟨hne,hn,rfl⟩
    · have hx : c z ∈ S := ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually (diag a _ hx)]
        with t ht'
      intro he
      have hxy : t.1 = t.2 := ((hZ.1.2.2.1 a).2 _ ((hZ.1.2.1 a a).2 he.1)).symm.trans he.2
      rw [← hxy]
      exact ht'
    have hz' : ‖z‖ = 1 := hz.antisymm (by
      rw [norm_inv] at hw
      exact (inv_le_one₀ (norm_pos_iff.mpr hn)).mp hw)
    cases a <;> cases b
    · exact (hne rfl).elim
    · filter_upwards [continuous_fst.continuousAt.tendsto.eventually (cross z hz')] with t hh
      intro he
      have e' : Z.φ false true t.1 = t.2 := he.2
      rw [← e']
      exact hh
    · filter_upwards [continuous_snd.continuousAt.tendsto.eventually
        (cross z⁻¹ (by rw [norm_inv,hz',inv_one]))] with t hh
      intro he
      have s := symA hZ.1 he
      have e' : Z.φ false true t.2 = t.1 := s.2
      rw [e'] at hh
      exact reverseA hZ hW s hh
    · exact (hne rfl).elim
  let R := fun a b x y => (EqA Z (a,x) (b,y) → squareA Z W Y M a b x y) ∧
    (EqA W (Y a x) (Y b y) → EqA Z (a,x) (b,y))
  have pair (a b x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ∀ᶠ t in 𝓝 (x,y), R a b t.1 t.2 := by
    have gx := (good a x hx).self_of_nhds
    have gy := (good b y hy).self_of_nhds
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨w,hw,rfl⟩ := hy
    have nz := mem_closedBall_zero_iff.mp hz
    have nw := mem_closedBall_zero_iff.mp hw
    have hf : ∀ᶠ t in 𝓝 (c z,c w), EqA Z (a,t.1) (b,t.2) → squareA Z W Y M a b t.1 t.2 := by
      by_cases e : EqA Z (a,c z) (b,c w)
      · rw [← sky a z nz,← sky b w nw] at e
        exact cross' a b z w nz nw (ez.2.1 _ _ _ _ e)
      exact (apartA hZ.1 gx.1 gy.1 e).mono fun _ h h' => (h h').elim
    refine hf.and (injectA hZ.1 hW.1 gx.2.2.1 gy.2.2.1 gy.2.1 ?_
      (hf.mono fun _ h e => (h e).1))
    rw [(hc a z nz).2.2.1,(hc b w nw).2.2.1,← sky a z nz,← sky b w nw]
    exact fun he => ez.1 _ _ _ _ (ew.2.1 _ _ _ _ he)
  obtain ⟨U,hU,hSU,hpair⟩ := tubesA cs R pair
  let V := fun a => U ∩ interior {y | Good a y}
  have mV a (x) (hx : x ∈ S) : x ∈ V a :=
    ⟨hSU hx,mem_interior_iff_mem_nhds.mpr (good a x hx)⟩
  have gv a x (hx : x ∈ V a) : Good a x :=
    (show x ∈ {y | Good a y} from interior_subset hx.2)
  have ov (a) : IsOpen (V a) ∧ V a ⊆ Z.U a :=
    ⟨hU.inter isOpen_interior,fun _ hx => (gv a _ hx).1⟩
  obtain ⟨V',g,ov',hg,hiff,hg'⟩ := inverseA hW.1 hZ.1 V Y ov
    (fun a x hx => (gv a x hx).2.1)
    (fun a b x y hx hy => (hpair a b x hx.1 y hy.1).2)


  have mv (a) (z : ℂ) (hz : ‖z‖ ≤ 1) : c z ∈ V a :=
    mV a _ ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩
  have normFlip (z : ℂ) (hz : ¬ ‖z‖ ≤ 1) : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge hz)).le
  have ang (a) (z : ℂ) (hz : ¬ ‖z‖ ≤ 1) :
      EqA W (W.ℓ 0 (!a) z⁻¹) (W.ℓ 0 a z) := by
    exact symA hW.1 (ew.1 _ _ _ _ (Or.inr ⟨by cases a <;> decide,
      norm_pos_iff.mp (lt_trans zero_lt_one (lt_of_not_ge hz)),rfl⟩))
  have base (a z) : (Z.ℓ 0 a z).2 ∈ V (Z.ℓ 0 a z).1 ∧ EqA W (f (Z.ℓ 0 a z)) (W.ℓ 0 a z) := by
    by_cases hz : ‖z‖ ≤ 1
    · rw [sky a z hz]
      refine ⟨mv a z hz,?_⟩
      change EqA W (Y a (c z)) _
      rw [(hc a z hz).2.2.1]
      exact ew.1 _ _ _ _ (Or.inl ⟨rfl,rfl⟩)
    have h := normFlip z hz
    rw [hs,e1QuotientSkyLine,ite_eq_right hz,(hc (!a) z⁻¹ h).1]
    refine ⟨mv (!a) _ h,?_⟩
    change EqA W (Y (!a) (c z⁻¹)) _
    rw [(hc (!a) _ h).2.2.1]
    exact ang a z hz
  have eqL (a b i j x y) (hx : x ∈ V a) (hy : y ∈ V b)
      (hi : InA W (Y a x) i) (hj : InA W (Y b y) j) (he : EqA Z (a,x) (b,y)) :
      L b j y * Z.lam a b x = W.lam i j (F a i x) * L a i x ∧
      Z.β a b x - L a i x ^ 6 * W.β i j (F a i x) = Z.lam a b x ^ 6 * v b j y - v a i x := by
    have h := ((hpair a b x hx.1 y hy.1).1 he).2 i j hi hj
    refine ⟨congrArg Prod.fst h,?_⟩
    have h' := congrArg Prod.snd h
    change Z.β a b x + Z.lam a b x ^ 6 * (M b y j).2 =
      (M a x i).2 + (M a x i).1 ^ 6 * W.β i j (F a i x) at h'
    dsimp only [L,v]
    linear_combination h'
  have cal (a) (z : ℂ) (hz : ‖z‖ ≤ 1) (b i) (hb : InA Z (Z.ℓ 0 a z) b)
      (hy : atlasCoord Z.φ (Z.ℓ 0 a z) b ∈ V b)
      (hj : InA W (Y b (atlasCoord Z.φ (Z.ℓ 0 a z) b)) i)
      (hi : InA W (W.ℓ 0 a z) i) :
      Z.κ a z b = L b i (atlasCoord Z.φ (Z.ℓ 0 a z) b) * W.κ a z i := by
    let y := atlasCoord Z.φ (Z.ℓ 0 a z) b
    have e : EqA Z (a,c z) (b,y) := by rw [← sky a z hz]; exact ⟨hb,rfl⟩
    have ha : InA Z (Z.ℓ 0 a z) a := by
      rw [sky a z hz]
      exact (reflA hZ.1 (p := (a,c z)) ((ov a).2 (mv _ _ hz))).1
    have ec : atlasCoord Z.φ (Z.ℓ 0 a z) a = c z := by
      rw [sky a z hz]; exact (hZ.1.2.2.1 a).2 _ ((ov a).2 (mv _ _ hz))
    obtain ⟨j,hj'⟩ := (hc a z hz).2.2.2.1
    have hj₀ := (hd a j).2 _ hj'
    have wj : InA W (W.ℓ 0 a z) j := (hc a z hz).2.2.1 ▸ hj₀
    have el := (eqL a b j i _ y (mv a z hz) hy hj₀ hj e).1
    have ene : Z.lam a b (c z) ≠ 0 := leg_ne hZ e
    have em : W.lam j i (F a j (c z)) ≠ 0 :=
      leg_ne hW (coA hW.1 hj₀ (show InA W (Y a (c z)) i by rw [(hc a z hz).2.2.1];exact hi))
    have ej : L a j (c z) = N a j (c z) :=
      (read' a j _ ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩ hj').self_of_nhds.1
    have kZ := hZ.2.2.2.2.2.2.2.2.2.2.2.2.1 a z a b ha hb
    have kW := hW.2.2.2.2.2.2.2.2.2.2.2.2.1 a z j i wj hi
    rw [ec,(hl a j z hz hj').1,← ej] at kZ
    have ef : atlasCoord W.φ (W.ℓ 0 a z) j = F a j (c z) := by
      dsimp only [F];rw [(hc a z hz).2.2.1]
    rw [ef] at kW
    rw [kZ,kW]
    change _ = L b i y * _
    apply mul_left_cancel₀ ene
    rw [← mul_assoc,mul_inv_cancel₀ ene,one_mul,← mul_assoc,mul_comm _ (L b i y),el]
    field_simp
  refine ⟨V,V',g,L,v,⟨ov,?_⟩,⟨ov',?_⟩,⟨?_,?_⟩,hg,hiff,?_,?_,?_,?_⟩
  · rintro _ ⟨a,z,rfl⟩
    exact ⟨_,ez.1 _ _ _ _ (Or.inl ⟨rfl,rfl⟩),(base a z).1⟩
  · rintro _ ⟨a,z,rfl⟩
    exact ⟨_,ew.1 _ _ _ _ (Or.inl ⟨rfl,rfl⟩),(hg' _ _ (base a z).1 _ (base a z).2).1⟩
  · intro p q hp hq he
    exact ((hpair p.1 q.1 _ hp.1 _ hq.1).1 he).1
  · exact fun p hp => (gv _ _ hp).2.2.1
  · have hh := smallA (fun a t => H a t ∈ V a ∧
        EqA W (Y a (H a t)) (W.ℓ (X t.1) a (σ a t))) (by
      intro a z hz
      have te := (hc a z hz).2.1.tendsto
      rw [(hc a z hz).1] at te
      filter_upwards [te.eventually ((ov a).1.eventually_mem (mv a z hz)),
        (hc a z hz).2.2.2.2] with u hu h'
      exact fun h => ⟨hu,h' h⟩)
    filter_upwards [hh] with x hx
    refine ⟨fun a z => if ‖z‖ ≤ 1 then (a,σ a (x,z)) else (!a,σ (!a) (x,z⁻¹)),?_⟩
    intro a z
    rw [hs,e1QuotientSkyLine]
    by_cases hz : ‖z‖ ≤ 1
    · simp only [hz,↓reduceIte]
      exact ⟨(a,H a (x,z)),reflA hZ.1 ((ov a).2 (hx a z hz).1),(hx a z hz).1,(hx a z hz).2⟩
    · simp only [hz,↓reduceIte]
      have h := hx (!a) z⁻¹ (normFlip z hz)
      exact ⟨(!a,H (!a) (x,z⁻¹)),reflA hZ.1 ((ov _).2 h.1),h.1,h.2⟩
  · intro a z
    exact ⟨_,ez.1 _ _ _ _ (Or.inl ⟨rfl,rfl⟩),base a z⟩
  · intro a i z hz hi
    have er := read' a i _ ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩ hi
    have e := ((ov a).1.eventually_mem (mv a z hz)).and er
    refine ⟨e,?_⟩
    intro I hI eI inv
    have te := hI.tendsto
    rw [eI] at te
    filter_upwards [te.eventually e,te.eventually ((hd a i).1.eventually_mem hi),inv] with w hw hu he
    exact ⟨(hg' a _ hw.1 (i,w) ⟨(hd a i).2 _ hu,he⟩).1,
      (hg' a _ hw.1 (i,w) ⟨(hd a i).2 _ hu,he⟩).2,hw.2⟩
  intro Dom
  refine ⟨?_,fun a b i j x y hx hy => eqL a b i j x y hx.1 hy.1 hx.2 hy.2,?_⟩
  · intro a i
    have g' (y) (hy : y ∈ Dom a i) := (gv a y hy.1).2.2.2 i hy.2
    exact ⟨isOpen_iff_mem_nhds.mpr (fun y hy =>
      inter_mem ((ov a).1.mem_nhds hy.1) (g' y hy).1),
      fun y hy => (g' y hy).2.1.differentiableWithinAt,
      fun y hy => (g' y hy).2.2.1.differentiableWithinAt,
      fun y hy => (g' y hy).2.2.2.1.differentiableWithinAt,
      fun y hy => (g' y hy).2.2.2.2⟩
  intro a z b i hb hy hi
  by_cases hz : ‖z‖ ≤ 1
  · exact cal a z hz b i hb hy.1 hy.2 hi
  have hn : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (lt_of_not_ge hz))
  have e : Z.ℓ 0 a z = Z.ℓ 0 (!a) z⁻¹ := by
    rw [sky _ _ (normFlip z hz),hs,e1QuotientSkyLine,ite_eq_right hz,(hc _ _ (normFlip z hz)).1]
  have hi' := (inA hW.1 (symA hW.1 (ang a z hz)) hi).1
  have h₀ : InA Z (Z.ℓ 0 (!a) z⁻¹) b := e ▸ hb
  rw [e] at hy ⊢
  have ca := cal (!a) _ (normFlip z hz) b i h₀ hy.1 hy.2 hi'
  have kz := hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have kw := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  cases a
  · rw [show (!false) = true from rfl] at ca ⊢
    rw [kz z b hn hb h₀,kw z i hn hi hi',ca]
    ring
  · rw [show (!true) = false from rfl] at ca ⊢
    have ez' := kz z⁻¹ b (inv_ne_zero hn) h₀ (by rw [inv_inv];exact hb)
    have ew' := kw z⁻¹ i (inv_ne_zero hn) hi' (by rw [inv_inv];exact hi)
    rw [inv_inv] at ez' ew'
    rw [ez',ew'] at ca
    apply mul_left_cancel₀ (inv_ne_zero hn)
    rw [ca,mul_left_comm]

end ProjectiveTwistorEinsteinGerms.Cards
end
