module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_original_closed_stars_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_compact_actual_edges_v4
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Topology Metric

private lemma cs_eq {a b : Bool} {z w : ℂ} (h : P1Same a z b w) :
    (a ≠ b → z ≠ 0) ∧ p1FactorCoord a b z = w := by
  rcases h with ⟨h,rfl⟩|⟨h,hz,rfl⟩
  · exact ⟨fun e => (e h).elim,by simp [p1FactorCoord,h]⟩
  · exact ⟨fun _ => hz,by simp [p1FactorCoord,h]⟩

private lemma cs_fact {a b : Bool} {z : ℂ} (h : a ≠ b → z ≠ 0) :
    P1Same a z b (p1FactorCoord a b z) := by
  by_cases e : a = b
  · exact .inl ⟨e,by simp [p1FactorCoord,e]⟩
  exact .inr ⟨e,h e,by simp [p1FactorCoord,e]⟩

private lemma cs_comp {a b c : Bool} {x y z : ℂ} (h : P1Same a x b y)
    (g : P1Same b y c z) : P1Same a x c z := by
  rcases h with ⟨rfl,rfl⟩|⟨e,hx,rfl⟩
  · exact g
  rcases g with ⟨rfl,rfl⟩|⟨f,_,rfl⟩
  · exact .inr ⟨e,hx,rfl⟩
  exact .inl ⟨by cases a <;> cases b <;> cases c <;> simp_all, by simp⟩

private lemma cs_near {a b : Bool} {x : ℂ} (h : a ≠ b → x ≠ 0) :
    ContinuousAt (p1FactorCoord a b) x ∧
    ∀ᶠ z in 𝓝 x, P1Same a z b (p1FactorCoord a b z) := by
  by_cases e : a = b
  · have he : p1FactorCoord a b = (id : ℂ → ℂ) := funext fun _ => ite_eq_left e
    exact ⟨by rw [he]; exact continuousAt_id,
      Eventually.of_forall fun _ => cs_fact fun g => (g e).elim⟩
  refine ⟨?_, (eventually_ne_nhds (h e)).mono fun _ hx => cs_fact fun _ => hx⟩
  have he : p1FactorCoord a b = (fun w : ℂ => w⁻¹) := funext fun _ => ite_eq_right e
  rw [he]
  exact continuousAt_id.inv₀ (h e)

private lemma cs_open (β γ : P1P1Chart) (U : Set (ℂ × ℂ)) (ho : IsOpen U) :
    IsOpen {p : ℂ × ℂ | ∃ y ∈ U, P1P1Same β.1 β.2 p γ.1 γ.2 y} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨y,hy,h,k⟩
  obtain ⟨f,hf⟩ := cs_near (cs_eq h).1
  obtain ⟨g,hg⟩ := cs_near (cs_eq k).1
  have he : p1p1Coord β γ p = y := Prod.ext (cs_eq h).2 (cs_eq k).2
  have hφ : ContinuousAt (p1p1Coord β γ) p :=
    (f.comp continuousAt_fst).prodMk_nhds (g.comp continuousAt_snd)
  filter_upwards [hφ.preimage_mem_nhds (ho.mem_nhds (he.symm ▸ hy)),
    continuousAt_fst.tendsto.eventually hf,continuousAt_snd.tendsto.eventually hg] with x hx hx1 hx2
  exact ⟨p1p1Coord β γ x,hx,hx1,hx2⟩

private lemma cs_ball (a : Bool) (x : ℂ) :
    ∃ (b : Bool) (y : ℂ), P1Same a x b y ∧ ‖y‖ ≤ 1 := by
  by_cases h : ‖x‖ ≤ 1
  · exact ⟨a,x,.inl ⟨rfl,rfl⟩,h⟩
  have hx : x ≠ 0 := by intro e; simp [e] at h
  refine ⟨!a,x⁻¹,.inr ⟨by cases a <;> decide,hx,rfl⟩,?_⟩
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (le_of_not_ge h)

private theorem cs_cover {ι : Type} (O : IndependentOperatorTuple ι)
    (hM : OpIsLocallyStandardModuleAtV2 O 0) :
    ∃ (n : ℕ) (j : Fin n → ι) (z : Fin n → ℂ × ℂ) (r : Fin n → ℝ),
      (∀ l, 0 < r l ∧ ∀ y ∈ closedBall (z l) (r l), (y, (1 : ℂ)) ∈ O.modDom 0 (j l)) ∧
      ∀ (β : P1P1Chart) w, ∃ l, ∃ y ∈ ball (z l) (r l),
        P1P1Same β.1 β.2 w (O.modPatch (j l)).1 (O.modPatch (j l)).2 y := by
  classical
  let J := {s : ι × (ℂ × ℂ) × ℝ // 0 < s.2.2 ∧
      ∀ y ∈ closedBall s.2.1 s.2.2, (y, (1 : ℂ)) ∈ O.modDom 0 s.1}
  let U := fun (β : P1P1Chart) (s : J) =>
    {w : ℂ × ℂ | ∃ y ∈ ball s.val.2.1 s.val.2.2,
      P1P1Same β.1 β.2 w (O.modPatch s.val.1).1 (O.modPatch s.val.1).2 y}
  have hcov (β : P1P1Chart) (w : ℂ × ℂ) : w ∈ ⋃ s : J, U β s := by
    obtain ⟨i,ha,hb,hi⟩ := hM.2.2.2.1 β.1 β.2 w
    let y := p1p1Coord β (O.modPatch i) w
    have hDom := (hM.2.1 i y 1).mpr ⟨one_ne_zero,hi⟩
    have hop : IsOpen {z | (z, (1 : ℂ)) ∈ O.modDom 0 i} :=
      (hM.1 i).1.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds (show y ∈ _ from hDom))
    let s : J := ⟨(i,y,r/2),half_pos hr,fun z hz => hsub (closedBall_subset_ball (half_lt_self hr) hz)⟩
    exact mem_iUnion.mpr ⟨s,y,mem_ball_self (half_pos hr),cs_fact ha,cs_fact hb⟩
  choose S hS using fun β : P1P1Chart =>
    (isCompact_closedBall (0 : ℂ × ℂ) 1).elim_finite_subcover (U β)
      (fun _ => cs_open _ _ _ isOpen_ball) (fun w _ => hcov β w)
  let tags := Finset.univ.biUnion S
  let e := (Fintype.equivFin ↥tags).symm
  refine ⟨_,fun l => (e l).val.val.1, fun l => (e l).val.val.2.1,
    fun l => (e l).val.val.2.2,fun l => (e l).val.property,?_⟩
  intro β w
  obtain ⟨a,u,hu,ua⟩ := cs_ball β.1 w.1
  obtain ⟨b,v,hv,va⟩ := cs_ball β.2 w.2
  have hy : (u,v) ∈ closedBall (0 : ℂ × ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le ua va
  obtain ⟨s,hs,y,hy',hy₁,hy₂⟩ := mem_iUnion₂.mp (hS (a,b) hy)
  have st : s ∈ tags := Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ (a,b),hs⟩
  obtain ⟨l,hl⟩ := e.surjective ⟨s,st⟩
  refine ⟨l,y,?_,?_⟩
  · dsimp only; rw [hl]; exact hy'
  · dsimp only; rw [hl]; exact ⟨cs_comp hu hy₁,cs_comp hv hy₂⟩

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

private lemma cs_pair (β γ : P1P1Chart) (z : ℂ × ℂ) (r : ℝ) :
    IsCompact {u : H3ModQ | u ∈ closedBall 0 2 ∧ ∃ y ∈ closedBall z r,
      P1P1Same β.1 β.2 (u 0,u 1) γ.1 γ.2 y} := by
  let T := {p : H3ModQ × (ℂ × ℂ) | P1P1Same β.1 β.2 (p.1 0,p.1 1) γ.1 γ.2 p.2}
  have ht : IsClosed T :=
    (cs_closed β.1 γ.1 ((continuous_apply 0).comp continuous_fst) continuous_snd.fst).inter
      (cs_closed β.2 γ.2 ((continuous_apply 1).comp continuous_fst) continuous_snd.snd)
  have h := (((isCompact_closedBall (0 : H3ModQ) 2).prod
    (isCompact_closedBall z r)).inter_right ht).image continuous_fst
  convert h using 1
  ext u
  exact ⟨fun ⟨hu,y,hy,e⟩ => ⟨(u,y),⟨⟨hu,hy⟩,e⟩,rfl⟩,
    by rintro ⟨⟨v,y⟩,⟨⟨hv,hy⟩,e⟩,rfl⟩; exact ⟨hv,y,hy,e⟩⟩

private lemma cs_symm {a b : Bool} {x y : ℂ} (h : P1Same a x b y) : P1Same b y a x := by
  rcases h with ⟨rfl,rfl⟩|⟨e,hx,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨Ne.symm e,inv_ne_zero hx,by simp⟩

set_option maxHeartbeats 1500000 in
theorem S_h_3_original_closed_stars_v5_v1
    (compact : T_h_3_compact_actual_edges_v4) :
    T_h_3_original_closed_stars_v5 := by
  classical
  intro ι O hQ hM hT x
  obtain ⟨n,j,z,r,hC,hcov⟩ := cs_cover O hM
  refine ⟨n,j,z,r,?_⟩
  intro same K
  have hk (β : P1P1Chart) (a : Fin 3 → Fin n) : IsCompact (K β a) := by
    let D := fun b => {u : H3ModQ | u ∈ closedBall 0 2 ∧
      ∃ y ∈ closedBall (z (a b)) (r (a b)), same β (u 0,u 1) (a b) y}
    have hc (b) : IsCompact (D b) := cs_pair β _ _ _
    have eq : K β a = closedBall 0 2 ∩ ⋂ b, D b := by
      ext u
      exact ⟨fun h => ⟨h.1,mem_iInter.mpr (fun b => ⟨h.1,h.2 b⟩)⟩,
        fun h => ⟨h.1,fun b => (mem_iInter.mp h.2 b).2⟩⟩
    rw [eq]
    exact (isCompact_closedBall _ _).inter_right (isClosed_iInter fun b => (hc b).isClosed)
  refine ⟨hC,hcov,hk,?_,?_⟩
  · intro a β w hw
    obtain ⟨s,u,hu,hfu⟩ := cs_ball β.1 w.1
    obtain ⟨t,v,hv,hfv⟩ := cs_ball β.2 w.2
    let p : H3ModQ := ![u,v]
    have hp : p ∈ closedBall (0 : H3ModQ) 2 := by
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      intro l
      refine le_trans ?_ (one_le_two : (1:ℝ) ≤ 2)
      refine Fin.cases hfu (fun l => ?_) l
      exact Fin.cases hfv (fun l => Fin.elim0 l) l
    refine ⟨(s,t),p,⟨hp,?_⟩,hu,hv⟩
    intro b
    obtain ⟨y,hy,h1,h2⟩ := hw b
    exact ⟨y,hy,cs_comp (cs_symm hu) h1,cs_comp (cs_symm hv) h2⟩
  intro Rcal R hR patch
  let J := P1P1Chart × (Fin 3 → Fin n)
  have res := (compact O hQ hM hT).2 Rcal R hR (J := J) Prod.fst
    (fun a => K a.1 a.2) (fun a _ => j ∘ a.2) (fun a => hk a.1 a.2)
  have lemma_site (β : P1P1Chart) (a : Fin 3 → Fin n) (u : H3ModQ) (hu : u ∈ K β a)
      (b : Fin 3) :
      let i := j (a b)
      let p := (u 0, u 1)
      AtlasInChart O.OY (O.Q 0 β.1 β.2 p) i ∧
      ((β.1 ≠ (O.modPatch i).1 → u 0 ≠ 0) ∧ (β.2 ≠ (O.modPatch i).2 → u 1 ≠ 0)) ∧
      (p1p1Coord β (O.modPatch i) p,(1 : ℂ)) ∈ O.modDom 0 i := by
    intro i p
    obtain ⟨y,hy,h⟩ := hu.2 b
    have hy' : (y,(1 : ℂ)) ∈ O.modDom 0 i := (hC (a b)).2 _ hy
    have hm := ((hM.2.1 i y 1).mp hy').2
    have eq : p1p1Coord β (O.modPatch i) p = y := Prod.ext (cs_eq h.1).2 (cs_eq h.2).2
    have he := hQ.2.2.2.self_of_nhds.1 β.1 β.2 p
      (O.modPatch i).1 (O.modPatch i).2 y h
    refine ⟨(hQ.1.2.2.2.2.2.2.1 _ _ i _ he.1 (by rw [he.2];exact hm)).1,
      ⟨(cs_eq h.1).1,(cs_eq h.2).1⟩,?_⟩
    rwa [eq]
  obtain ⟨δ,hp,hs,hd,tiles⟩ := res (fun a u hu =>
    ⟨fun b => (lemma_site a.1 a.2 u hu b).1, fun b => (lemma_site a.1 a.2 u hu b).2.1,
      fun b => (lemma_site a.1 a.2 u hu b).2.2⟩)
  exact ⟨δ,hp,hs,hd,fun β a => tiles (β,a)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
