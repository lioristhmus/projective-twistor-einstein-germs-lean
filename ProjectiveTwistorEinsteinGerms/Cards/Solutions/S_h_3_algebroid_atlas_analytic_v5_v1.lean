module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_algebroid_atlas_analytic_v5

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

private lemma subBase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B A : Set E} {U : Set F1PhasePt} {m : ℤ} {P : E → F1ZSym}
    (ho : IsOpen A) (ha : A ⊆ B) (h : h2FamilyIsAnalytic m B U P) :
    h2FamilyIsAnalytic m A U P := by
  obtain ⟨⟨_,ou,cu,hf,hs⟩,hg⟩ := h
  exact ⟨⟨ho,ou,cu,fun p hp => hf p (ha hp),
    fun j => ⟨(hs j).1.mono (Set.prod_mono ha Subset.rfl),
      fun p hp => (hs j).2 p (ha hp)⟩⟩,
    fun K T hc hh => hg K T hc (hh.trans ha)⟩

private lemma finiteMajorant {I : Type} (s : Finset I) (f : I → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ s, f a ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨b,hb,ht⟩ := ih
    refine ⟨max (f a) b,hb.trans_le (le_max_right ..),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_max_left ..
    · exact (ht i hi).trans (le_max_right ..)

private lemma smallerPiece {E : Type} [PseudoMetricSpace E] {K A : Set E} {p : E}
    (hc : IsCompact K) (ho : IsOpen A) (hp : p ∈ A) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ IsCompact (K ∩ closure W) ∧ K ∩ closure W ⊆ A := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho p hp
  refine ⟨ball p (r/2),isOpen_ball,mem_ball_self (half_pos hr),
    hc.inter_right isClosed_closure,?_⟩
  exact inter_subset_right.trans (closure_ball_subset_closedBall.trans
    ((closedBall_subset_ball (half_lt_self hr)).trans hs))

private lemma patchGevrey {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Set E} {V : Set F1PhasePt} {m : ℤ} {P : E → F1ZSym}
    (localP : ∀ μ ∈ B, ∀ q ∈ V, ∃ A W, μ ∈ A ∧ q ∈ W ∧ h2FamilyIsAnalytic m A W P)
    (S : Set E) (K : Set F1PhasePt) (hc : IsCompact S) (hs : S ⊆ B)
    (hk : IsCompact K) (hi : K ⊆ V) :
    ∃ M R : ℝ, f1DropHasUniformGevrey S K (fun μ => f1ToDrop m (P μ)) M R := by
  classical
  let C := S ×ˢ K
  let d := fun μ => f1ToDrop m (P μ)
  have here : ∀ p : ↥C, ∃ (U : Set (E × F1PhasePt)) (M R : ℝ),
      IsOpen U ∧ p.val ∈ U ∧ 0 ≤ M ∧ 0 < R ∧
      ∀ y ∈ C ∩ U, ∀ n : ℕ,
        ‖d y.1 n y.2.1 y.2.2‖ ≤ M * R ^ n * (n.factorial : ℝ) := by
    intro p
    obtain ⟨A,W,hp,hq,h⟩ := localP p.val.1 (hs p.property.1) p.val.2 (hi p.property.2)
    obtain ⟨X,ox,hx,cx,sx⟩ := smallerPiece hc h.1.1 hp
    obtain ⟨Y,oy,hy,cy,sy⟩ := smallerPiece hk h.1.2.1 hq
    obtain ⟨M,R,hm,hr,hg⟩ := h.2 _ _ cx sx cy sy
    refine ⟨X ×ˢ Y,M,R,ox.prod oy,⟨hx,hy⟩,hm,hr,?_⟩
    intro y hy n
    exact (hg y.1 ⟨hy.1.1,subset_closure hy.2.1⟩).2.2 n y.2 ⟨hy.1.2,subset_closure hy.2.2⟩
  choose U M R oU mU hm hr hG using here
  obtain ⟨F,hF⟩ := (hc.prod hk).elim_finite_subcover U oU
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,mU _⟩)
  obtain ⟨a,ha,hMa⟩ := finiteMajorant F M
  obtain ⟨b,hb,hRb⟩ := finiteMajorant F R
  refine ⟨a,b,ha.le,hb,fun μ hμ => ⟨ha.le,hb,?_⟩⟩
  intro n q hq
  have mem : (μ,q) ∈ C := ⟨hμ,hq⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hF mem)
  obtain ⟨hp,hu⟩ := mem_iUnion.mp hp
  exact (hG p (μ,q) ⟨mem,hu⟩ n).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (hMa p hp) (pow_le_pow_left₀ (hr p).le (hRb p hp) n)
        (pow_nonneg (hr p).le _) ha.le) (Nat.cast_nonneg _))

theorem S_h_3_algebroid_atlas_analytic_v5_v1 :
    T_h_3_algebroid_atlas_analytic_v5 := by
  intro E _ _ B U V m P R φ L ho hc h hP
  let F := fun p => L p (φ p (R p (P p)))
  have hh : ∀ μ ∈ B, ∀ q ∈ V, ∃ A W, μ ∈ A ∧ q ∈ W ∧ h2FamilyIsAnalytic m A W F := by
    intro μ hμ q hq
    obtain ⟨A,X,Y,W,oa,ma,sa,mw,_,h₁,h₂,h₃⟩ := h μ hμ q hq
    exact ⟨A,W,ma,mw,h₃ _ (h₂ _ (h₁ P (subBase oa sa hP)))⟩
  refine ⟨⟨hP.1.1,ho,hc,?_,?_⟩,patchGevrey hh⟩
  · intro μ hμ n hn q hq
    obtain ⟨A,W,ma,mw,hw⟩ := hh μ hμ q hq
    exact hw.1.2.2.2.1 μ ma n hn q mw
  · intro r
    constructor
    · intro y hy
      obtain ⟨A,W,ma,mw,hw⟩ := hh y.1 hy.1 y.2 hy.2
      exact (hw.1.2.2.2.2 r).1 y ⟨ma,mw⟩
    · intro μ hμ q hq
      obtain ⟨A,W,ma,mw,hw⟩ := hh μ hμ q hq
      exact (hw.1.2.2.2.2 r).2 μ ma q mw

end ProjectiveTwistorEinsteinGerms.Cards
end
