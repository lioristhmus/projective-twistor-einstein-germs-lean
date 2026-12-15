module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_incident_pair_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_whole_sky_stars_v5
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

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

theorem S_h_3_incident_pair_parents_v5_v1
    (stars : T_h_3_whole_sky_stars_v5) : T_h_3_incident_pair_parents_v5 := by
  classical
  intro E ι _ _ _ S X patch hc ho hl cov
  let _ : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨n,ref,σ,K,r,hr,hk,cover,_⟩ := stars S X patch hc ho hl cov
  refine ⟨n,ref,σ,K,r,hr,hk,cover,?_⟩
  intro pair
  have hp (a b) : IsCompact (pair a b) :=
    cs_hits (σ a) (σ b) _ _ (hk a).1 (hk b).1
  refine ⟨hp,?_⟩
  intro I i k V o g
  have step (a b) (p : ↥(pair a b)) :
      ∃ e : I, ∃ d : ℝ, 0 < d ∧ i e = ref a ∧ k e = ref b ∧
        closedBall p.val (2*d) ⊆ V e := by
    obtain ⟨e,h₁,h₂,m⟩ := g a b p.val p.property
    obtain ⟨t,ht,hsub⟩ := Metric.isOpen_iff.mp (o e) _ m
    exact ⟨e,t/3,by linarith,h₁,h₂,
      (closedBall_subset_ball (by linarith : 2*(t/3) < t)).trans hsub⟩
  choose e d hd hi hj hv using step
  let W := fun a b (p : ↥(pair a b)) => ball p.val (d a b p)
  choose F hF using fun a b => (hp a b).elim_finite_subcover (W a b) (fun _ => isOpen_ball)
    (fun u hu => mem_iUnion.mpr ⟨⟨u,hu⟩,mem_ball_self (hd _ _ _)⟩)
  let J := Σ a, Σ b, ↥(F a b)
  let diam := fun j : J => d j.1 j.2.1 j.2.2.val
  have hf : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, t < diam j :=
    eventually_all.mpr fun _ => Iio_mem_nhds (hd _ _ _)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hlt⟩ := (pos.and (hf.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨J,inferInstance,fun j => e j.1 j.2.1 j.2.2.val,
    fun j => closedBall j.2.2.val.val (2*diam j),
    t,ht,fun j => ⟨isCompact_closedBall _ _,hv _ _ _⟩,?_⟩
  intro a b p h
  obtain ⟨u,hu,m⟩ := mem_iUnion₂.mp (hF a b h)
  let j : J := ⟨a,b,u,hu⟩
  refine ⟨j,hi _ _ _,hj _ _ _,?_⟩
  intro y hy
  change y ∈ closedBall u.val (2*d a b u)
  have lt : t < d a b u := hlt j
  have lt' : dist p u.val < d a b u := mem_ball.mp m
  rw [mem_closedBall] at hy ⊢
  exact (dist_triangle y p u.val).trans (by linarith)


end ProjectiveTwistorEinsteinGerms.Cards
end
