module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_uniform_subtiles_v5
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric

/-- A finite net on each old compactum gives small compact pieces.
Intersecting with the old core keeps all labels valid at its boundary. -/
private lemma subtiles_net {X : Type} [MetricSpace X] {M : ℕ}
    (core : Fin M → Set X) (η t : ℝ) (hη : 0 < η)
    (hc : ∀ i, IsCompact (core i)) (ht : 0 < t) :
    ∃ (n : ℕ) (ref : Fin n → Fin M) (K : Fin n → Set X) (ρ : ℝ),
      0 < ρ ∧ ρ ≤ η ∧
      (∀ a, IsCompact (K a) ∧ K a ⊆ core (ref a) ∧
        ∀ p ∈ K a, ∀ q ∈ K a, dist p q + ρ < t) ∧
      (∀ i, ∀ p ∈ core i, ∃ a, ref a = i ∧ p ∈ K a ∧
        closedBall p ρ ∩ core i ⊆ K a ∧ (closedBall p η ⊆ core i → closedBall p ρ ⊆ K a)) := by
  classical
  let ρ := min η (t / 6)
  have pos : 0 < ρ := lt_min hη (by linarith)
  have leη : ρ ≤ η := min_le_left _ _
  have small : ρ ≤ t / 6 := min_le_right _ _
  choose F hF using fun i => (hc i).elim_finite_subcover
    (fun u : ↥(core i) => ball u.val ρ) (fun _ => isOpen_ball)
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,mem_ball_self pos⟩)
  let A := Σ i, ↥(F i)
  let e := (Fintype.equivFin A).symm
  let c := fun a : A => a.2.val.val
  let K := fun a : A => core a.1 ∩ closedBall (c a) (2 * ρ)
  refine ⟨_,fun l => (e l).1,fun l => K (e l),ρ,pos,leη,?_,?_⟩
  · intro l
    refine ⟨(hc _).inter_right isClosed_closedBall,inter_subset_left,?_⟩
    intro p hp q hq
    have a : dist p (c (e l)) ≤ 2 * ρ := mem_closedBall.mp hp.2
    have b : dist (c (e l)) q ≤ 2 * ρ := by
      rw [dist_comm]
      exact mem_closedBall.mp hq.2
    linarith [dist_triangle p (c (e l)) q]
  intro i p hp
  obtain ⟨u,hu,m⟩ := mem_iUnion₂.mp (hF i hp)
  let a : A := ⟨i,u,hu⟩
  have near : closedBall p ρ ∩ core i ⊆ K a := by
    rintro y ⟨hy,hc'⟩
    refine ⟨hc',mem_closedBall.mpr ?_⟩
    change dist y u.val ≤ 2 * ρ
    have a₁ : dist p u.val < ρ := mem_ball.mp m
    have a₂ := mem_closedBall.mp hy
    linarith [dist_triangle y p u.val]
  obtain ⟨l,hl⟩ := e.surjective a
  refine ⟨l,?_⟩
  dsimp only
  rw [hl]
  exact ⟨rfl,near ⟨mem_closedBall_self pos.le,hp⟩,near,
    fun h _ hy => near ⟨hy,h (closedBall_subset_closedBall leη hy)⟩⟩

-- The closed graph argument from the incident-pair construction
-- applies afresh to the two new compact subcores.
private lemma subtiles_closed {X : Type} [TopologicalSpace X] (a b : Bool)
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

private lemma subtiles_hits {E : Type} [NormedAddCommGroup E] (β γ : P1P1Chart)
    (K L : Set (E × H3ModQ)) (hc : IsCompact K) (hd : IsCompact L) :
    IsCompact {t : E × H3ModQ | t ∈ K ∧ ∃ y : H3ModQ,
      (t.1,y) ∈ L ∧ P1P1Same β.1 β.2 (t.2 0,t.2 1) γ.1 γ.2 (y 0,y 1)} := by
  let T := {p : (E × H3ModQ) × (E × H3ModQ) | p.1.1 = p.2.1 ∧
    P1P1Same β.1 β.2 (p.1.2 0,p.1.2 1) γ.1 γ.2 (p.2.2 0,p.2.2 1)}
  have ht : IsClosed T := (isClosed_eq continuous_fst.fst continuous_snd.fst).inter
    ((subtiles_closed β.1 γ.1 ((continuous_apply 0).comp continuous_fst.snd)
      ((continuous_apply 0).comp continuous_snd.snd)).inter
    (subtiles_closed β.2 γ.2 ((continuous_apply 1).comp continuous_fst.snd)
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

/-- Select at one incidence point of each nonempty pair. The common
diameter bound then works for every point of its left subcore. -/
theorem S_h_3_uniform_subtiles_v5_v1 : T_h_3_uniform_subtiles_v5 := by
  classical
  intro E β J _ M index angle core η left right L keep window t meets pair hη hc ht hit
  obtain ⟨n,ref,K,ρ,pos,leη,hK,cov⟩ := subtiles_net core η t hη hc ht
  refine ⟨n,ref,K,ρ,?_⟩
  intro sub
  have inc (a b) : sub a b ⊆ pair (ref a) (ref b) := by
    rintro p ⟨ha,y,hb,hy⟩
    exact ⟨(hK a).2.1 ha,y,(hK b).2.1 hb,hy⟩
  refine ⟨pos,leη,hK,cov,fun a b =>
    ⟨subtiles_hits (angle (ref a)) (angle (ref b)) _ _ (hK a).1 (hK b).1,inc a b⟩,?_,?_⟩
  · rintro i j p ⟨hp,y,hy,he⟩
    obtain ⟨a,rfl,ha,_⟩ := cov i p hp
    obtain ⟨b,rfl,hb,_⟩ := cov j (p.1,y) hy
    exact ⟨a,b,rfl,rfl,ha,y,hb,he⟩
  have step (a b) (h : (sub a b).Nonempty) :
      ∃ z : Σ e, ↥(keep e),
        left z.1 = index (ref a) ∧ right z.1 = index (ref b) ∧
        (∃ p ∈ sub a b, p ∈ L z.1 ∧ closedBall p t ⊆ window z.1 z.2.val) ∧
        ∀ x ∈ K a, closedBall x ρ ⊆ window z.1 z.2.val := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨e,hl,hr,hm,v,hv,hw⟩ := hit _ _ p (inc a b hp)
    refine ⟨⟨e,v,hv⟩,hl,hr,⟨p,hp,hm,hw⟩,?_⟩
    intro x hx y hy
    apply hw
    rw [mem_closedBall] at hy ⊢
    linarith [(hK a).2.2 x hx p hp.1,dist_triangle y x p]
  exact ⟨fun a b h => (step a b h).choose,fun a b h => (step a b h).choose_spec⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
