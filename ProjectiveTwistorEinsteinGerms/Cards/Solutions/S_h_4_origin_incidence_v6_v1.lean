module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_incidence_v6
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma h4c2c_p1Same_symm {a b : Bool} {z w : ℂ} (h : P1Same a z b w) : P1Same b w a z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hne.symm, inv_ne_zero hz, (inv_inv z).symm⟩

private lemma h4c2c_p1Same_trans {a b c : Bool} {z1 z2 z3 : ℂ}
    (h1 : P1Same a z1 b z2) (h2 : P1Same b z2 c z3) : P1Same a z1 c z3 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨h1ne, hz1, rfl⟩
  · exact h2
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨h2ne, _, rfl⟩
    · exact Or.inr ⟨h1ne, hz1, rfl⟩
    · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
      exact Or.inl ⟨hac, (inv_inv z1).symm⟩

private theorem h4c2c_p1p1Same_symm {a1 b1 a2 b2 : Bool} {z w : ℂ × ℂ}
    (h : P1P1Same a1 b1 z a2 b2 w) : P1P1Same a2 b2 w a1 b1 z :=
  ⟨h4c2c_p1Same_symm h.1, h4c2c_p1Same_symm h.2⟩

private theorem h4c2c_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h1 : P1P1Same a1 b1 z1 a2 b2 z2) (h2 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 :=
  ⟨h4c2c_p1Same_trans h1.1 h2.1, h4c2c_p1Same_trans h1.2 h2.2⟩

private theorem h4c2c_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
private theorem h4c2_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩
private lemma cs_closed {X : Type} [TopologicalSpace X] (a b : Bool)
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {p | P1Same a (f p) b (g p)} := by
  by_cases e : a = b
  · simpa [P1Same,e] using isClosed_eq hf hg
  have he : {p | P1Same a (f p) b (g p)} = {p | f p * g p = 1} := by
    ext p
    change P1Same _ _ _ _ ↔ _ = _
    constructor
    · rintro (⟨h,_⟩|⟨_,hz,w⟩)
      · exact (e h).elim
      rw [w,mul_inv_cancel₀ hz]
    intro ht
    have h0 : f p ≠ 0 := by intro h; simp [h] at ht
    exact .inr ⟨e,h0,by rw [← mul_right_inj' h0,ht,mul_inv_cancel₀ h0]⟩
  rw [he]
  exact isClosed_eq (hf.mul hg) continuous_const

private lemma cs_hits {E : Type} [NormedAddCommGroup E] (β γ : P1P1Chart)
    (K L : Set (E × H3ModQ)) (hc : IsCompact K) (hd : IsCompact L) :
    IsCompact {t : E × H3ModQ | t ∈ K ∧ ∃ y : H3ModQ,
      (t.1,y) ∈ L ∧ P1P1Same β.1 β.2 (t.2 0,t.2 1) γ.1 γ.2 (y 0,y 1)} := by
  let T := {p : (E × H3ModQ) × (E × H3ModQ) | p.1.1 = p.2.1 ∧
    P1P1Same β.1 β.2 (p.1.2 0,p.1.2 1) γ.1 γ.2 (p.2.2 0,p.2.2 1)}
  have ht : IsClosed T := (isClosed_eq continuous_fst.fst continuous_snd.fst).inter
    ((cs_closed β.1 γ.1 ((continuous_apply 0).comp continuous_fst.snd)
      ((continuous_apply 0).comp continuous_snd.snd)).inter
    (cs_closed β.2 γ.2 ((continuous_apply 1).comp continuous_fst.snd)
      ((continuous_apply 1).comp continuous_snd.snd)))
  have h := ((hc.prod hd).inter_right ht).image continuous_fst
  convert h using 1
  ext u
  constructor
  · rintro ⟨hu,y,hy,e⟩
    exact ⟨(u,(u.1,y)),⟨⟨hu,hy⟩,rfl,e⟩,rfl⟩
  rintro ⟨⟨⟨p,y⟩,⟨q,z⟩⟩,⟨⟨hy,hz⟩,e,c⟩,rfl⟩
  change p = q at e
  subst q
  exact ⟨hy,z,hz,c⟩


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


theorem S_h_4_origin_incidence_v6_v1 : T_h_4_origin_incidence_v6 := by
  classical
  intro D ι β E _ _ O R G H B r η t val geo meets pair K move
  obtain ⟨_,_,_,_,vr,cc,_,two,_⟩ := val
  have compactP (l m) : IsCompact (pair l m) :=
    cs_hits (H.angle l) (H.angle m) _ _ (cc l).1 (cc m).1
  have compactK (l m n) : IsCompact (K l m n) :=
    (compactP l m).inter_right (compactP l n).isClosed
  constructor
  · intro l m n
    refine ⟨compactK l m n,?_⟩
    intro x hx p q i j k y w z
    obtain ⟨⟨xl,v,vm,e⟩,_,u,un,d⟩ := hx
    have mv := (cc m).2 _ vm
    have nw := (cc n).2 _ un
    have lq := (cc l).2 _ xl
    have aq := (vr i).2.2.2.2 _ lq.1
    have av := (vr j).2.2.2.2 _ mv.1
    have au := (vr k).2.2.2.2 _ nw.1
    have zp := aq.1
    obtain ⟨at₀,sky,ph⟩ := geo p zp
    have ey : y = v := by
      change h3FibreMoveV5 (O x.1.1) (H.lab (H.slot l)) (H.lab (H.slot m)) x.2 = v
      unfold h3FibreMoveV5
      rw [lq.2,mv.2,show p1p1Coord (H.angle l) (H.angle m) (x.2 0,x.2 1) = (v 0,v 1) from
        (h4c2c_p1p1Coord_of_same e).2.2]
      exact funext fun a => by fin_cases a <;> rfl
    have ew : w = u := by
      change h3FibreMoveV5 (O x.1.1) (H.lab (H.slot l)) (H.lab (H.slot n)) x.2 = u
      unfold h3FibreMoveV5
      rw [lq.2,nw.2,show p1p1Coord (H.angle l) (H.angle n) (x.2 0,x.2 1) = (u 0,u 1) from
        (h4c2c_p1p1Coord_of_same d).2.2]
      exact funext fun a => by fin_cases a <;> rfl
    have tv : meets m n v u := h4c2c_p1p1Same_trans (h4c2c_p1p1Same_symm e) d
    have orig : z ∈ (O p.1).O3Op (H.lab i) (H.lab j) (H.lab k) := by
      obtain ⟨hq,b,bn,ax⟩ := (vr i).1.axis p aq.2.1 q aq.2.2.1 1 one_ne_zero
      have hv := ((vr j).1.axis p av.2.1 v av.2.2.1 1 one_ne_zero).1
      have hu := ((vr k).1.axis p au.2.1 u au.2.2.1 1 one_ne_zero).1
      have eq1 : (O p.1).modPatch (H.lab i) = H.angle l := lq.2
      have eq2 : (O p.1).modPatch (H.lab j) = H.angle m := mv.2
      have eq3 : (O p.1).modPatch (H.lab k) = H.angle n := nw.2
      have e' : P1P1Same ((O p.1).modPatch (H.lab i)).1 ((O p.1).modPatch (H.lab i)).2
          (q 0,q 1) ((O p.1).modPatch (H.lab j)).1 ((O p.1).modPatch (H.lab j)).2 (v 0,v 1) :=
        by rw [eq1,eq2]; exact e
      have d' : P1P1Same ((O p.1).modPatch (H.lab i)).1 ((O p.1).modPatch (H.lab i)).2
          (q 0,q 1) ((O p.1).modPatch (H.lab k)).1 ((O p.1).modPatch (H.lab k)).2 (u 0,u 1) :=
        by rw [eq1,eq3]; exact d
      have chart {a b : ι × P9Pt} {j : ι} (h : AtlasSame (O p.1).OY (O p.1).phiY a b)
          (m : AtlasInChart (O p.1).OY b j) : AtlasInChart (O p.1).OY a j :=
        (h4c2_atlasSame_trans at₀ h
          (show AtlasSame _ _ b (j,atlasCoord (O p.1).phiY b j) from ⟨m,rfl⟩)).1
      unfold z
      rw [ax]
      exact ph _ b bn _ _ _ hq (chart (sky _ _ _ _ _ _ e') hv) (chart (sky _ _ _ _ _ _ d') hu)
    obtain ⟨a,al,ar,ma⟩ := two l n x xl u un d
    obtain ⟨b,bl,br,mb⟩ := two l m x xl v vm e
    obtain ⟨c,cl,cr,mc⟩ := two m n (p,v) vm u un tv
    rw [ey,ew]
    exact ⟨zp,vm,un,e,d,tv,orig,a,b,c,al,ar,bl,br,cl,cr,ma,mb,mc⟩
  intro good h
  have vi : ∀ᶠ δ : ℝ in 𝓝 0, ∀ l m n, ∃ A : Finset (Set ((D × MPt) × H3ModQ)),
      (∀ U ∈ A, IsOpen U ∧ good l m n U) ∧ ∀ x ∈ K l m n, ∃ U ∈ A, closedBall x δ ⊆ U :=
    eventually_all.mpr fun l => eventually_all.mpr fun m => eventually_all.mpr fun n =>
      closedWindows _ (compactK l m n) _ (h l m n)
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (pos.and (vi.filter_mono nhdsWithin_le_nhds)).exists

end ProjectiveTwistorEinsteinGerms.Cards

end
